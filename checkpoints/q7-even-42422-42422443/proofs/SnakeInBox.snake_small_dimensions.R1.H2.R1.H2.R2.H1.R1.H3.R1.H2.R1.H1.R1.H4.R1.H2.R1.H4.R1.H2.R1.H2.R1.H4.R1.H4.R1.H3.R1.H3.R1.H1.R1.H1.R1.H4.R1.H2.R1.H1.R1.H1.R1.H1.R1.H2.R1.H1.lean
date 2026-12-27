import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27852 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8926265398) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 94563100704812) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 103365904982064) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 140750106165284) (lf 3416479) (lf 3416479))) (node (node (lf 909820592747806859) (lf 86866519113756) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 837768498751226002) (lf 9297996778346138517550) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 68725718491165) (lf 104463134310414) (lf 68725718491165) (lf 68725718491165)) (node (lf 3473723) (lf 140751448539216) (lf 3473723) (lf 3473723))) (node (node (lf 47832447000599) (lf 138546787221532) (lf 47832447000599) (lf 47832447000599)) (node (lf 2621488) (lf 963872580610506806) (lf 2621488) (lf 2621488)) (node (lf 15638241449) (lf 1153042460818767892) (lf 15638241449) (lf 15638241449)) (lf 3457393)) (node (node (lf 8338730055520019054755) (lf 86867861487646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 9371981919621785370682) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 882795697656070180) (lf 958515) (lf 958515)) (lf 86870479077406))) (node (node (node (lf 1597587) (lf 1035930177802911802) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 94564443062316) (lf 130304812884109) (lf 130304812884109)) (node (lf 990910679573217428) (lf 720658413146783756) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211535) (lf 104466222546992) (lf 3211535) (lf 3211535))) (node (node (lf 113811198697611) (lf 94564442800156) (lf 113811198697611) (lf 113811198697611)) (node (lf 846777897163571364) (lf 8412670156396781273134) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332690051153) (lf 1153030365788028942) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260743) (lf 1153035867104346182) (lf 3260743) (lf 3260743))) (node (node (lf 3825410069) (lf 1035945568885194780) (lf 3825410069) (lf 3825410069)) (node (lf 954873085387358340) (lf 1144027563506122806) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1958115) (lf 140748227002390) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 56628540203047) (lf 963857187447865374) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1144031961552699468) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 990888685782925360) (lf 7852433461) (lf 7852433461)) (lf 963864887183458348))) (node (node (node (lf 1171591) (lf 113258758144078) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 9371909854331165917228) (lf 131403519221927) (lf 131403519221927)) (node (lf 118761685926086) (lf 140748226920460) (lf 118761685926086) (lf 118761685926086)) (node (lf 3277083) (lf 8117504237917893689392) (lf 3277083) (lf 3277083))) (node (node (lf 11879456911) (lf 837768490630152220) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 837768491838160948) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 972865490375082004) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 51129237069837) (lf 774706002426953758) (lf 51129237069837) (lf 51129237069837)) (node (lf 8486466154191170060422) (lf 927843783054819386) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 96767761055770) (lf 8389500973) (lf 8389500973)) (lf 95666437472284)) (node (node (lf 7046766631) (lf 963857188119035934) (lf 7046766631) (lf 7046766631)) (node (lf 8781587041621250719886) (lf 1035941170838765646) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1024123) (lf 118760007794776) (lf 1024123) (lf 1024123)) (lf 963865986695086126))) (node (node (node (lf 1253521) (lf 1144031962157006934) (lf 1253521) (lf 1253521)) (node (lf 797232803100295312) (lf 95662612332590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832787659) (lf 882782499087351820) (lf 14832787659) (lf 14832787659)) (node (lf 3522861) (lf 8560172056890246201400) (lf 3522861) (lf 3522861))) (node (node (lf 12013723795) (lf 138546787041308) (lf 12013723795) (lf 12013723795)) (node (lf 103916332548268) (lf 9298086853637220974644) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407277777095) (lf 8117396136133673811988) (lf 131407277777095) (lf 131407277777095)) (lf 3539297)) (node (node (lf 104464343359638) (lf 810734797969588254) (lf 104464343359638) (lf 104464343359638)) (node (lf 14564270279) (lf 8412670162993851039802) (lf 14564270279) (lf 14564270279)) (node (lf 7449731119) (lf 114361826410522) (lf 7449731119) (lf 7449731119)) (lf 117656670355484)) (node (node (lf 1400875) (lf 7822203208151649861676) (lf 1400875) (lf 1400875)) (node (lf 14027440272) (lf 1035945568885276758) (lf 14027440272) (lf 14027440272)) (node (lf 140754468700348) (lf 140751448309840) (lf 140754468700348) (lf 140754468700348)) (lf 98964972765236)))) (node (node (node (node (lf 548875) (lf 138547391594550) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 94564442882092) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 114361826566224) (lf 51132995510293) (lf 51132995510293)) (node (lf 3383707) (lf 7674638259462424887334) (lf 3383707) (lf 3383707))) (node (node (lf 81000833945388945089052676) (lf 86867861291036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 963865983540887598) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701911) (lf 104464343220238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375425) (lf 17181409374) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546404981246148614) (lf 113256140750876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 1135009369000722486) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 747685509140365334) (lf 1007725) (lf 1007725)) (lf 3359091)) (node (node (lf 88253503491431971867082756) (lf 1144001175226859550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1135020364117164108) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 140748495519780) (lf 811059) (lf 811059)) (lf 1144001175226662919))) (node (node (node (lf 172037) (lf 1144016568994218042) (lf 172037) (lf 172037)) (node (lf 8707709976289488486540) (lf 1144008871808434220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775721043) (lf 738678309214519308) (lf 52232775721043) (lf 52232775721043)) (node (lf 3178773) (lf 103365904941104) (lf 3178773) (lf 3178773))) (node (node (lf 7600842263877932630150) (lf 1144008871808172060) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846777897163456660) (lf 963865984212058158) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1585320401457348696) (lf 140747018584078) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440973) (lf 8117540284307098763344) (lf 3440973) (lf 3440973))) (node (node (lf 12416393367) (lf 126450683084828) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 1026938369496236086) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 7674638250666331865110) (lf 1859755) (lf 1859755)) (lf 3539325)) (node (node (lf 127004935774371) (lf 7822347315643144585246) (lf 127004935774371) (lf 127004935774371)) (node (lf 100949364644900102929465414) (lf 139646433230924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798679) (lf 936849888300892216) (lf 7986798679) (lf 7986798679)) (lf 1026915282100977708))) (node (node (node (lf 204817) (lf 1144027563976278094) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 1144008871808598060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 8117360102938608271372) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 8117540266714912718896) (lf 3178789) (lf 3178789))) (node (node (lf 14026940557) (lf 963869282075574300) (lf 14026940557) (lf 14026940557)) (node (lf 1414197357163462682) (lf 8486340042399976734772) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 107598678076771388835266596) (lf 140748226986004) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473751)) (node (node (lf 1302559) (lf 774706003769131038) (lf 1302559) (lf 1302559)) (node (lf 4899528773) (lf 1026922976333365306) (lf 4899528773) (lf 4899528773)) (node (lf 16980484269) (lf 107762877497370) (lf 16980484269) (lf 16980484269)) (lf 8925921308)) (node (node (lf 7046832169) (lf 1134993975838244894) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 9298194954321929224270) (lf 1712209) (lf 1712209)) (node (lf 14020088513050675347548) (lf 936856485370658884) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1035923580733145134))) (node (node (node (lf 1646745) (lf 139647037456480) (lf 1646745) (lf 1646745)) (node (lf 97318457376912) (lf 95663954509870) (lf 97318457376912) (lf 97318457376912)) (node (lf 14765670602) (lf 936825694615896076) (lf 14765670602) (lf 14765670602)) (node (lf 3375413) (lf 8560280143281303289912) (lf 3375413) (lf 3375413))) (node (node (lf 29139004465171) (lf 954865381221548060) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911243935) (lf 963869282746941492) (lf 105015911243935) (lf 105015911243935)) (node (lf 1071984270166999238) (lf 140750106034196) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3506533)) (node (node (lf 88521290481808) (lf 7822230222052832739358) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012101) (lf 963872581281824826) (lf 15638012101) (lf 15638012101)) (node (lf 17114718415) (lf 12751454234) (lf 17114718415) (lf 17114718415)) (lf 125353251864604)) (node (node (lf 3959775267) (lf 8486285994806401679404) (lf 3959775267) (lf 3959775267)) (node (lf 5839167571) (lf 9372081014206750490710) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884832141422) (lf 120957017243740) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1144013270325116980)))) (node (node (node (node (lf 1335429) (lf 927843786880041018) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 837764093791649836) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510599237843) (lf 140753059471464) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260681) (lf 140750106181670) (lf 3260681) (lf 3260681))) (node (node (lf 94567664820356) (lf 1144001175226662940) (lf 94567664820356) (lf 94567664820356)) (node (lf 101716973740197) (lf 1144009971320061998) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825498701855) (lf 87970460450830) (lf 69825498701855) (lf 69825498701855)) (node (lf 3506497) (lf 17181425758) (lf 3506497) (lf 3506497))) (node (node (lf 711652314142883974) (lf 1144027563506122780) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161600707) (lf 6443073590) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 104464343285782) (lf 909355) (lf 909355)) (lf 3506547)) (node (node (lf 99517413531813) (lf 7896044219945569435678) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 1026937269984591948) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859763) (lf 91270203293734) (lf 1859763) (lf 1859763)) (lf 837764097616855084))) (node (node (node (lf 1220741) (lf 117656804573260) (lf 1220741) (lf 1220741)) (node (lf 26941189349391) (lf 8412643133699505373228) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106488855) (lf 103364831576076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 891817191635730480) (lf 3162391) (lf 3162391))) (node (node (lf 1140973581) (lf 95662612267036) (lf 1140973581) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 1026916379263762478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 827491) (lf 140747420680212) (lf 827491) (lf 827491)) (node (lf 3408207) (lf 1153042464845299792) (lf 3408207) (lf 3408207))) (node (node (lf 14563877013) (lf 1144039658134208540) (lf 14563877013) (lf 14563877013)) (node (lf 98531217785703672605851654) (lf 125351037239350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893029) (lf 936853186164686870) (lf 893029) (lf 893029)) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 8486430102297896402974) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644899552838074382) (lf 954876377143345230) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17248886969) (lf 12752224416) (lf 17248886969) (lf 17248886969)) (lf 810743599364210734))) (node (node (node (lf 1187975) (lf 116557293027412) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 810743595539005486) (lf 3288719405) (lf 3288719405)) (node (lf 12691760790363645214744) (lf 7674674273965792755724) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 1153042462697816112) (lf 3162407) (lf 3162407))) (node (node (lf 7674638256168252850316) (lf 1144013269854748700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637234) (lf 954862082686812212) (lf 104466222637234) (lf 104466222637234)) (node (lf 1062977070778040484) (lf 846773496901402644) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3277151)) (node (node (lf 52228882882575) (lf 6641611579735509680158) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416069) (lf 7822347331036307374138) (lf 5436416069) (lf 5436416069)) (node (lf 1040495) (lf 10738188314) (lf 1040495) (lf 1040495)) (lf 8926101532)) (node (node (lf 12416524455) (lf 9298194927933650157598) (lf 12416524455) (lf 12416524455)) (node (lf 6510223437) (lf 1026937269984690260) (lf 6510223437) (lf 6510223437)) (node (lf 14020088513050675347548) (lf 140750643003460) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 98964972421172))) (node (node (node (lf 1812045835) (lf 1135033558861054054) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 1144009971319881774) (lf 3959857203) (lf 3959857203)) (node (lf 68725987057749) (lf 140746884366348) (lf 68725987057749) (lf 68725987057749)) (node (lf 3408183) (lf 936856487249707076) (lf 3408183) (lf 3408183))) (node (node (lf 83417800140907063963435012) (lf 1135009369000722460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015844126878) (lf 1135006070466150452) (lf 105015844126878) (lf 105015844126878)) (node (lf 1908841) (lf 8117450179329202356244) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 10805772432) (lf 8486313008707584557086) (lf 10805772432) (lf 10805772432)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 1657385143260479568) (lf 140751447654426) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 139646903238684)) (node (node (lf 12550774955) (lf 6862999537914772619308) (lf 12550774955) (lf 12550774955)) (node (lf 1761491) (lf 1135033558256894048) (lf 1761491) (lf 1761491)) (node (lf 141304358887615) (lf 17181179998) (lf 141304358887615) (lf 141304358887615)) (lf 8926101558)))) (node (node (node (node (lf 1204363) (lf 963872583899070522) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 8486340038001930223660) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237829) (lf 846758103201513484) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 855785096081768496) (lf 3195149) (lf 3195149))) (node (node (lf 81605370651179753903570950) (lf 94563100622876) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 8486430111093989425198) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364353055) (lf 1153018271159943182) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227973) (lf 1153042464039993412) (lf 3227973) (lf 3227973))) (node (node (lf 963857191810515078) (lf 1135023662652096540) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55530505183301) (lf 963883575726948406) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958125) (lf 972865490509299734) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 9297996769550045495326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 117654187327564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389566549) (lf 103365905481776) (lf 8389566549) (lf 8389566549)) (lf 94567060308012))) (node (node (node (lf 122887) (lf 954876379626373198) (lf 122887) (lf 122887)) (node (lf 11142328842871013457934) (lf 8412670155297269645356) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311441748167) (lf 972865489838211084) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293463) (lf 7674728336952530599984) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 95663954444316) (lf 5435957261) (lf 5435957261)) (node (lf 3825655833) (lf 9298185929530488422446) (lf 3825655833) (lf 3825655833)) (node (lf 1892579) (lf 103364831641620) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 32437673631771) (lf 6420241643651337650206) (lf 32437673631771) (lf 32437673631771)) (node (lf 127007486173379) (lf 1135032458745249846) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 936831192174034966) (lf 8389501029) (lf 8389501029)) (lf 86870344319004)) (node (node (lf 1384489) (lf 8412670147600688250910) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 8412679181188222074958) (lf 114912858267791) (lf 114912858267791)) (node (lf 17181769912) (lf 120958896832604) (lf 17181769912) (lf 17181769912)) (lf 837765192095219719))) (node (node (node (lf 1187973) (lf 117656670437462) (lf 1187973) (lf 1187973)) (node (lf 401449) (lf 8486313017503677579310) (lf 401449) (lf 401449)) (node (lf 14564384921) (lf 140750105968652) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 936853188446388280) (lf 3391789) (lf 3391789))) (node (node (lf 1812127763) (lf 117653515976732) (lf 1812127763) (lf 1812127763)) (node (lf 103916399665325) (lf 1135006070465986612) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 1153018271562596372) (lf 57731273252903) (lf 57731273252903)) (lf 3440993)) (node (node (lf 105014166282383) (lf 7822203200455068467230) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047094345) (lf 9298086856935755857978) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 103365904564250) (lf 7449927759) (lf 7449927759)) (lf 113254932381703)) (node (node (lf 15637749925) (lf 783720896786710572) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 9371972926716181774420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141304224522429) (lf 972891879459455056) (lf 141304224522429) (lf 141304224522429)) (lf 98961147199495))) (node (node (node (lf 11476770955) (lf 783713199668314140) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 7896044228741662457902) (lf 12148170915) (lf 12148170915)) (node (lf 68725987057693) (lf 720658413281001486) (lf 68725987057693) (lf 68725987057693)) (node (lf 3309881) (lf 972891881338503248) (lf 3309881) (lf 3309881))) (node (node (lf 954846693886673028) (lf 117653516156956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650795946142) (lf 9372080995515052818484) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257893) (lf 8117504222524730900500) (lf 15638257893) (lf 15638257893)) (lf 3285391)) (node (node (lf 12013838499) (lf 86866519310366) (lf 12013838499) (lf 12013838499)) (node (lf 1695947) (lf 1144016568389992506) (lf 1695947) (lf 1695947)) (node (lf 1657384043480219696) (lf 140753058463770) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 927828393717252126)) (node (node (lf 11745452171) (lf 810742497369554988) (lf 11745452171) (lf 11745452171)) (node (lf 1728659) (lf 792710508485935116) (lf 1728659) (lf 1728659)) (node (lf 140754603065534) (lf 7231916400593078714404) (lf 140754603065534) (lf 140754603065534)) (lf 113258757996598))))) (node (node (node (node (node (lf 548871) (lf 125353251864630) (lf 548871) (lf 548871)) (node (lf 26941055082509) (lf 927836086473244716) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076869) (lf 96763667791920) (lf 51133264076869) (lf 51133264076869)) (node (lf 3449251) (lf 1153042461892509732) (lf 3449251) (lf 3449251))) (node (node (lf 1155085) (lf 927828389891653660) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371783754641110941742) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 990869989521309710) (lf 16980353237) (lf 16980353237)) (node (lf 3506491) (lf 140751985410136) (lf 3506491) (lf 3506491))) (node (node (lf 47832447049751) (lf 139646433067036) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 102261024309302) (lf 1597507) (lf 1597507)) (node (lf 1049465172316979368) (lf 1153049057888632852) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023)) (node (node (lf 1351717) (lf 1026907583170396190) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 954876376337989708) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 936838893184614436) (lf 974947) (lf 974947)) (lf 1035914784774340638))) (node (node (node (lf 1597603) (lf 1135009369605242938) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 1026915279751970860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972894631594852500) (lf 87970325676044) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244303) (lf 882808892869345328) (lf 3244303) (lf 3244303))) (node (node (lf 113811198828687) (lf 1026915279751708700) (lf 113811198828687) (lf 113811198828687)) (node (lf 846777897163571348) (lf 8486457132691753697326) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332690018385) (lf 8117504219226196017166) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 972886377472131142) (lf 3342663) (lf 3342663))) (node (node (lf 5973155865) (lf 1135024762163740700) (lf 5973155865) (lf 5973155865)) (node (lf 1026930679425286276) (lf 116554675683382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 7305658333195195957270) (lf 1958091) (lf 1958091)) (lf 3441021)) (node (node (lf 88858040197222780681601030) (lf 86867861667870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232238784527) (lf 125351037239372) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523800679) (lf 96767761432624) (lf 8523800679) (lf 8523800679)) (lf 963864887317676076))) (node (node (node (lf 1237127) (lf 1035941173053407310) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 1026915279752134700) (lf 105015240155279) (lf 105015240155279)) (node (lf 118761685926038) (lf 846766899294666764) (lf 118761685926038) (lf 118761685926038)) (node (lf 3490077) (lf 936845485825196080) (lf 3490077) (lf 3490077))) (node (node (lf 14026940559) (lf 98961147199516) (lf 14026940559) (lf 14026940559)) (node (lf 101716906541208) (lf 7600896326860307644468) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 990879888884596756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490133)) (node (node (lf 51129237020685) (lf 7600833264370896437278) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093574) (lf 954865381221695546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315497005) (lf 101165807632410) (lf 7315497005) (lf 7315497005)) (lf 95666571690012)) (node (node (lf 3825541157) (lf 9298122870339612098590) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416656526) (lf 1135020364117311566) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1040507) (lf 120959031050332) (lf 1040507) (lf 1040507)) (lf 963865986829303854))) (node (node (node (lf 1384593) (lf 126452763508832) (lf 1384593) (lf 1384593)) (node (lf 97318457409704) (lf 927837185984872494) (lf 97318457409704) (lf 97318457409704)) (node (lf 14765670602) (lf 1153029266142167052) (lf 14765670602) (lf 14765670602)) (node (lf 3359023) (lf 8117504242315940200504) (lf 3359023) (lf 3359023))) (node (node (lf 14161207443) (lf 139646432886812) (lf 14161207443) (lf 14161207443)) (node (lf 138551150198964) (lf 9371873829932193398836) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407277777063) (lf 8560117993903508357140) (lf 131407277777063) (lf 131407277777063)) (lf 3391845)) (node (node (lf 104464343359630) (lf 6862999530218191224862) (lf 104464343359630) (lf 104464343359630)) (node (lf 15638012103) (lf 8486457139288823463994) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 12617236506) (lf 17114718439) (lf 17114718439)) (lf 117653515763719)) (node (node (lf 3154485291) (lf 7895990184446622285868) (lf 3154485291) (lf 3154485291)) (node (lf 114912791167120) (lf 1135024762163822678) (lf 114912791167120) (lf 114912791167120)) (node (lf 139104060407996) (lf 990910676015480920) (lf 139104060407996) (lf 139104060407996)) (lf 1026919680013271092)))) (node (node (node (node (lf 286739) (lf 139646903238710) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 1026915279751790636) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 124808529936464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3178761) (lf 8560081975002093977638) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017446539126980612) (lf 1026907583170199580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716797751741530148) (lf 95663954690094) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332690001951) (lf 882793497424855054) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408193) (lf 140753059151976) (lf 3408193) (lf 3408193))) (node (node (lf 118207768879251) (lf 1026933971449659420) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 113254932774966) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 792721505414152214) (lf 893003) (lf 893003)) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 837756397210255390) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 1144027563506122828) (lf 51132727140365) (lf 51132727140365)) (node (lf 679987) (lf 828753601639153702) (lf 679987) (lf 679987)) (lf 783720902088310828))) (node (node (node (lf 303109) (lf 113258757996620) (lf 303109) (lf 303109)) (node (lf 8707709974640019669132) (lf 7822347323339725979692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 747685508469276684) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 1044938479454978096) (lf 3195157) (lf 3195157))) (node (node (lf 7600842271574581174406) (lf 810743593928343580) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339772698647) (lf 8412679163596036030510) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401457348688) (lf 720658413683654676) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457357) (lf 972891875030270032) (lf 3457357) (lf 3457357))) (node (node (lf 14563877015) (lf 138546787385372) (lf 14563877015) (lf 14563877015)) (node (lf 47834058006599) (lf 1035945568885194806) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663147) (lf 1153018271696814102) (lf 1663147) (lf 1663147)) (lf 3359103)) (node (node (lf 127005338443943) (lf 7896134291938117009438) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364581849158054887438) (lf 1135032458745249868) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986798647) (lf 990893083829436472) (lf 7986798647) (lf 7986798647)) (lf 1035922481221517356))) (node (node (node (lf 598057) (lf 1144027564110495822) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 9298185928430976794668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53332287348821) (lf 1153018271025725452) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 972874282844225584) (lf 3195173) (lf 3195173))) (node (node (lf 11879587985) (lf 98962489376796) (lf 11879587985) (lf 11879587985)) (node (lf 1414197357163397146) (lf 9297996781644673400884) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 130307766132933) (lf 6493992585651732906004) (lf 130307766132933) (lf 130307766132933)) (lf 3178841)) (node (node (lf 17044242358287) (lf 8412490003615593103390) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416071) (lf 1035930175722324026) (lf 5436416071) (lf 5436416071)) (node (lf 138554371768492) (lf 114359947362330) (lf 138554371768492) (lf 138554371768492)) (lf 9060139036)) (node (node (lf 7046897705) (lf 1144001175227203614) (lf 7046897705) (lf 7046897705)) (node (lf 53331750412365) (lf 9372081009808703979598) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436586065756268) (lf 990899680899203140) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1135002772535476270))) (node (node (node (lf 1646761) (lf 1135032459349426276) (lf 1646761) (lf 1646761)) (node (lf 97318323159184) (lf 1026916379263418414) (lf 97318323159184) (lf 97318323159184)) (node (lf 1720522) (lf 1153035863212032012) (lf 1720522) (lf 1720522)) (node (lf 3424565) (lf 1153042463234687032) (lf 3424565) (lf 3424565))) (node (node (lf 29139004497941) (lf 963872580610506780) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866543) (lf 9298122882434240004148) (lf 140200551866543) (lf 140200551866543)) (node (lf 1071984270166999206) (lf 990896381559013396) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359079)) (node (node (lf 10805821592) (lf 7896017198347805163550) (lf 10805821592) (lf 10805821592)) (node (lf 14564335817) (lf 8412679170193105797178) (lf 14564335817) (lf 14564335817)) (node (lf 17114718383) (lf 17181425690) (lf 17114718383) (lf 17114718383)) (lf 125353386082332)) (node (node (lf 3959775243) (lf 9297942734051098345516) (lf 3959775243) (lf 3959775243)) (node (lf 14430150867) (lf 1035953265466703968) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884832141406) (lf 1044956070567280732) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 1144013270459334708)))) (node (node (node (node (lf 1597573) (lf 954865384510095418) (lf 1597573) (lf 1597573)) (node (lf 103915728511141) (lf 7822257251347178405932) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 720654015100207116) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 936853187238428710) (lf 3293449) (lf 3293449))) (node (node (lf 1171471) (lf 783720896249823260) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 7822347324439237607470) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364418639) (lf 140748226936846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522881) (lf 936856480941473860) (lf 3522881) (lf 3522881))) (node (node (lf 7895918115861830975622) (lf 963886874261880860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 125351037075510) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 882793497961725974) (lf 811051) (lf 811051)) (lf 3539315)) (node (node (lf 125906229502117) (lf 837756398552432670) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827885064449117683724) (lf 1035944469373550668) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1728691) (lf 1044926383753330726) (lf 1728691) (lf 1728691)) (lf 94563100622853))) (node (node (node (lf 1351813) (lf 9060483148) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9371873825534146887724) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 104464343203852) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 972881984928546864) (lf 3211543) (lf 3211543))) (node (node (lf 3288473615) (lf 927837185984806940) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 1035923578652721198) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 738678309751390228) (lf 843875) (lf 843875)) (node (lf 3440975) (lf 140751447769168) (lf 3440975) (lf 3440975))) (node (node (lf 12416458905) (lf 1135033558256893980) (lf 12416458905) (lf 12416458905)) (node (lf 98531217821735768226848774) (lf 126450683084854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1024109) (lf 104463671738390) (lf 1024109) (lf 1024109)) (lf 3473791)) (node (node (lf 1035920284480454790) (lf 9298086841542593069086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 9298113889528636407886) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248755897) (lf 107764757299268) (lf 17248755897) (lf 17248755897)) (lf 95666437537838))) (node (node (node (lf 1253511) (lf 1026937272199315540) (lf 1253511) (lf 1253511)) (node (lf 3288719405) (lf 7822230230848925761582) (lf 3288719405) (lf 3288719405)) (node (lf 12691792317210438467608) (lf 882808890453426188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227943) (lf 140749300285488) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 102258474139676) (lf 1204243) (lf 1204243)) (node (lf 104466222637226) (lf 963869282075770932) (lf 104466222637226) (lf 104466222637226)) (node (lf 1044961022799544484) (lf 855780696156143636) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163)) (node (node (lf 1288081172555022350) (lf 783713200205316126) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 5973286981) (lf 7896134307331279798330) (lf 5973286981) (lf 5973286981)) (node (lf 909391) (lf 127554087092250) (lf 909391) (lf 909391)) (lf 9060319260)) (node (node (lf 15637749927) (lf 9371981904228622581790) (lf 15637749927) (lf 15637749927)) (node (lf 5436448785) (lf 1035944469373648980) (lf 5436448785) (lf 5436448785)) (node (lf 1711436585663037532) (lf 936857584882286662) (lf 1711436585663037532) (lf 1711436585663037532)) (lf 837768495663366196))) (node (node (node (lf 1812062219) (lf 1144040758115811430) (lf 1812062219) (lf 1812062219)) (node (lf 3959873587) (lf 837765193303277614) (lf 3959873587) (lf 3959873587)) (node (lf 53332555767837) (lf 1153049057351761932) (lf 53332555767837) (lf 53332555767837)) (node (lf 3424567) (lf 140750643232836) (lf 3424567) (lf 3424567))) (node (node (lf 83418980732527781374738436) (lf 1144016568389681180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 139650796044462) (lf 1144013269855109172) (lf 139650796044462) (lf 139650796044462)) (node (lf 7047274597) (lf 8560172037099036901396) (lf 7047274597) (lf 7047274597)) (lf 3359083)) (node (node (lf 2617548835) (lf 9297969747952281223198) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 1026922976333529146) (lf 5302231115) (lf 5302231115)) (node (lf 1657385143260479536) (lf 120952588042266) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 139647037456412)) (node (node (lf 11611234443) (lf 810742496027377708) (lf 11611234443) (lf 11611234443)) (node (lf 14430134467) (lf 1144040757645852768) (lf 14430134467) (lf 14430134467)) (node (lf 17181958382) (lf 140753058922600) (lf 17181958382) (lf 17181958382)) (lf 5100716039)))) (node (node (node (node (lf 1335435) (lf 102263507648570) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 927836086473424940) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510599237781) (lf 7231790286609372577804) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 7674674293757002055728) (lf 3244301) (lf 3244301))) (node (node (lf 81605370723237347941498886) (lf 927836086473162780) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 9298086850338686091310) (lf 103916265447589) (lf 103916265447589)) (node (lf 12913153249393488019486) (lf 936852086116188174) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342661) (lf 1153049061109858372) (lf 3342661) (lf 3342661))) (node (node (lf 1677910037) (lf 1144030862041055260) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 113256140750902) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 990879889018814486) (lf 1941731) (lf 1941731)) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 9371783745845017919518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1026938369496236108) (lf 1695823) (lf 1695823)) (node (lf 8389566517) (lf 104465417109552) (lf 8389566517) (lf 8389566517)) (lf 927836090164428844))) (node (node (node (lf 188423) (lf 963883578881130574) (lf 188423) (lf 188423)) (node (lf 11142328842871013425166) (lf 9371900847131911159852) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 119311441748119) (lf 990879888347725836) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326231) (lf 1153029268558086192) (lf 3326231) (lf 3326231))) (node (node (lf 5436219409) (lf 1026916379263352860) (lf 5436219409) (lf 5436219409)) (node (lf 3825639449) (lf 9298194936729743179822) (lf 3825639449) (lf 3825639449)) (node (lf 1859779) (lf 104464343269396) (lf 1859779) (lf 1859779)) (lf 3375445)) (node (node (lf 10404098780955983101962) (lf 6641602572536254922782) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 127008023109831) (lf 1144039658134208566) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693645) (lf 1153035863883120662) (lf 7315693645) (lf 7315693645)) (lf 86870478536732)) (node (node (lf 2751782949) (lf 8486457123895660675102) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 9298122896727891165262) (lf 131405666967695) (lf 131405666967695)) (node (lf 17181638840) (lf 12617777246) (lf 17181638840) (lf 17181638840)) (lf 95666437718062))) (node (node (node (lf 1253509) (lf 1035945571099918422) (lf 1253509) (lf 1253509)) (node (lf 401425) (lf 9297969756748374245422) (lf 401425) (lf 401425)) (node (lf 14564368585) (lf 990896381022142476) (lf 14564368585) (lf 14564368585)) (node (lf 3440941) (lf 7674728341350577111096) (lf 3440941) (lf 3440941))) (node (node (lf 10134659219) (lf 6442893340) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 1144013269854945332) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 846777894947979284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473761)) (node (node (lf 105014031999119) (lf 783713203023888414) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047159881) (lf 9371873833230728282170) (lf 7047159881) (lf 7047159881)) (node (lf 7449927727) (lf 990888681219162138) (lf 7449927727) (lf 7449927727)) (lf 116557158711324)) (node (node (lf 12416589993) (lf 6862972516317008347180) (lf 12416589993) (lf 12416589993)) (node (lf 14027440328) (lf 9371981933915436531796) (lf 14027440328) (lf 14027440328)) (node (lf 139104127525053) (lf 990906277968969808) (lf 139104127525053) (lf 139104127525053)) (lf 927840488210939956))) (node (node (node (lf 13624254603) (lf 810734797835190300) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 837765194645454894) (lf 12148170899) (lf 12148170899)) (node (lf 68725718556749) (lf 855766402102116366) (lf 68725718556749) (lf 68725718556749)) (node (lf 3359035) (lf 990906279848018000) (lf 3359035) (lf 3359035))) (node (node (lf 954862087049461892) (lf 6443073564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475295280) (lf 102259682132022) (lf 21475295280) (lf 21475295280)) (node (lf 15638257865) (lf 1153035863748902932) (lf 15638257865) (lf 15638257865)) (lf 3375473)) (node (node (lf 11476983971) (lf 927828389891850270) (lf 11476983971) (lf 11476983971)) (node (lf 13893197963) (lf 8486529196882861523002) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 792723705108496420) (lf 974965) (lf 974965)) (lf 954849991347306526)) (node (node (lf 12550758563) (lf 8412526040109193527340) (lf 12550758563) (lf 12550758563)) (node (lf 1744981) (lf 103364025933844) (lf 1744981) (lf 1744981)) (node (lf 17114710206) (lf 8117360116132747804708) (lf 17114710206) (lf 17114710206)) (lf 116557158711350))))) (node (node (node (node (node (lf 155659) (lf 126452763508790) (lf 155659) (lf 155659)) (node (lf 11068532859376786292772) (lf 954857684640120876) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076821) (lf 140752723509296) (lf 51133264076821) (lf 51133264076821)) (node (lf 3514795) (lf 6789194543922755797030) (lf 3514795) (lf 3514795))) (node (node (lf 42334217805837) (lf 954849988058529820) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 927837185985052718) (lf 31339638579237) (lf 31339638579237)) (node (lf 16913244372) (lf 792721504877281294) (lf 16913244372) (lf 16913244372)) (node (lf 3522875) (lf 140752253845596) (lf 3522875) (lf 3522875))) (node (node (lf 84022336846697872777953286) (lf 954876376337989660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1026922976333217846) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 87970996764694) (lf 909421) (lf 909421)) (lf 3506545)) (node (node (lf 55528894308389) (lf 1035914782559354910) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688525) (lf 963883575726948428) (lf 51132458688525) (lf 51132458688525)) (node (lf 974931) (lf 990882088713158692) (lf 974931) (lf 974931)) (lf 1134993976442454046))) (node (node (node (lf 7158066364012550996100) (lf 1135009369739460666) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 1035922479140929580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990909030104334484) (lf 76972122390540) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260687) (lf 936852088397889584) (lf 3260687) (lf 3260687))) (node (node (lf 6420178585566483398790) (lf 1035922479140667420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 828761849185206420) (lf 9298113871936450363438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555800657) (lf 1153035863346249742) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375437) (lf 1153040265150922822) (lf 3375437) (lf 3375437))) (node (node (lf 10268893333) (lf 1144031961552699420) (lf 10268893333) (lf 10268893333)) (node (lf 1026937276495052932) (lf 1144030862041055286) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958059) (lf 855780696290361366) (lf 1958059) (lf 1958059)) (lf 3473789)) (node (node (lf 88859811084653856798556166) (lf 1134993975838081054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232104534031) (lf 126450683084876) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523800663) (lf 140749300826160) (lf 8523800663) (lf 8523800663)) (lf 94566926254124))) (node (node (node (lf 1368199) (lf 1135020364721520718) (lf 1368199) (lf 1368199)) (node (lf 131404458762415) (lf 1035922479141093420) (lf 131404458762415) (lf 131404458762415)) (node (lf 118761685827734) (lf 846773496364531724) (lf 118761685827734) (lf 118761685827734)) (node (lf 3522845) (lf 8560226095687728234544) (lf 3522845) (lf 3522845))) (node (node (lf 10805715085) (lf 927840484519739420) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 87970863104020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539285)) (node (node (lf 1279072873654468628) (lf 7822194193255813709854) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8486466157489704943750) (lf 963872580610654266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 12617777178) (lf 16980484325) (lf 16980484325)) (lf 98964972404764)) (node (node (lf 7046766629) (lf 9371909846634584522782) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416623758) (lf 1144027563506270286) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1007675) (lf 12751994974) (lf 1007675) (lf 1007675)) (lf 95666572099630))) (node (node (node (lf 1646737) (lf 138547391594592) (lf 1646737) (lf 1646737)) (node (lf 797232803100295312) (lf 954858784151748654) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1802450) (lf 7969930265536739541004) (lf 1802450) (lf 1802450)) (node (lf 3440943) (lf 936849883871707192) (lf 3440943) (lf 3440943))) (node (node (lf 945853788350218387) (lf 102259682131996) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 138551150198956) (lf 954862083492184116) (lf 138551150198956) (lf 138551150198956)) (node (lf 128108608413863) (lf 936852086518841364) (lf 128108608413863) (lf 128108608413863)) (lf 3424613)) (node (node (lf 104464276177038) (lf 810734799445983262) (lf 104464276177038) (lf 104464276177038)) (node (lf 14027399365) (lf 9298113878533520130106) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 17181409306) (lf 16040911055) (lf 16040911055)) (lf 8926265372)) (node (node (lf 3959791659) (lf 783720899605282860) (lf 3959791659) (lf 3959791659)) (node (lf 14027391120) (lf 1144031961552781398) (lf 14027391120) (lf 14027391120)) (node (lf 2089087) (lf 118757993988184) (lf 2089087) (lf 2089087)) (lf 1035926879268028468)))) (node (node (node (node (lf 1138821) (lf 102263507484730) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 1135001672419295276) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 140752723771472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 1153018272770555942) (lf 3211529) (lf 3211529))) (node (node (lf 79174300680324) (lf 1035914782559158300) (lf 79174300680324) (lf 79174300680324)) (node (lf 11363716797751741530132) (lf 1035923578652557358) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 69825498701903) (lf 936836692953399310) (lf 69825498701903) (lf 69825498701903)) (node (lf 3440961) (lf 114361960742992) (lf 3440961) (lf 3440961))) (node (node (lf 118208171548823) (lf 1035941170838618140) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161584323) (lf 116553870311478) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 828750302433181718) (lf 892971) (lf 892971)) (lf 3424627)) (node (node (lf 99517413499043) (lf 7600896314765679738910) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132458639373) (lf 963886874261880908) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395718072385586) (lf 891803996422455334) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 810742499852582956))) (node (node (node (lf 565253) (lf 116557158711372) (lf 565253) (lf 565253)) (node (lf 8707709976289488437388) (lf 7896134299634698403884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 65427317923927) (lf 792721504743063564) (lf 65427317923927) (lf 65427317923927)) (node (lf 3227925) (lf 140750106263600) (lf 3227925) (lf 3227925))) (node (node (lf 7600842271574514024582) (lf 95661135872028) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11437512781245968695334) (lf 9298122879135705120814) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1585320401457315920) (lf 87970862546964) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490125) (lf 1153040265822011472) (lf 3490125) (lf 3490125))) (node (node (lf 10805780629) (lf 139646433230876) (lf 10805780629) (lf 10805780629)) (node (lf 56630687948871) (lf 1135024762163740726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071986468854513834) (lf 936852086653059094) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3383707)) (node (node (lf 127005338427555) (lf 927828391100006430) (lf 127005338427555) (lf 127005338427555)) (node (lf 100949364644900102929465358) (lf 1144052852273938508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 1044936279357980728) (lf 7986667575) (lf 7986667575)) (lf 1135001673023848492))) (node (node (node (lf 79791760605869320014184452) (lf 963886877416013908) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 9371972904725949218860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348809) (lf 846777894411108364) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260709) (lf 1153040263674527792) (lf 3260709) (lf 3260709))) (node (node (lf 14027071633) (lf 1035926877187244060) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559987) (lf 9371783757939645825076) (lf 105016045559987) (lf 105016045559987)) (node (lf 128108474179749) (lf 846766899831537684) (lf 128108474179749) (lf 128108474179749)) (lf 3277145)) (node (node (lf 52228882915351) (lf 9297933719155262193694) (lf 52228882915351) (lf 52228882915351)) (node (lf 5973286983) (lf 1135009369000869946) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 118757993938970) (lf 1957999) (lf 1957999)) (lf 102263507337244)) (node (node (lf 11342766245) (lf 9298185920734395400222) (lf 11342766245) (lf 11342766245)) (node (lf 5436465229) (lf 963886874932985940) (lf 5436465229) (lf 5436465229)) (node (lf 1711436586065756252) (lf 107762877710404) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 1135002772669693998))) (node (node (node (lf 7379454317793767374980) (lf 1144039658604183652) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 1035923578652377134) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 990868890144440332) (lf 1810525) (lf 1810525)) (node (lf 3473717) (lf 107764891746372) (lf 3473717) (lf 3473717))) (node (node (lf 46732801155093) (lf 102261024309276) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866527) (lf 9371909858729212428340) (lf 140200551866527) (lf 140200551866527)) (node (lf 1044962122311188646) (lf 140750240251924) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3408231)) (node (node (lf 10805821584) (lf 810734800788160542) (lf 10805821584) (lf 10805821584)) (node (lf 15638077641) (lf 8486466146488078221370) (lf 15638077641) (lf 15638077641)) (node (lf 16040714415) (lf 972891874627551258) (lf 16040714415) (lf 16040714415)) (lf 126452763508764)) (node (node (lf 11745468587) (lf 9371729710346070769708) (lf 11745468587) (lf 11745468587)) (node (lf 1745107) (lf 1135032458745249888) (lf 1745107) (lf 1745107)) (node (lf 1720444884832075870) (lf 140752253616220) (lf 1720444884832075870) (lf 1720444884832075870)) (lf 102263507337270)))) (node (node (node (node (lf 1138823) (lf 963872580610506757) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 8117206980551277395980) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 8117504232420335550502) (lf 3326217) (lf 3326217))) (node (node (lf 43433863667727) (lf 810742494416699420) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996995749) (lf 7896134300734210031662) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641437727) (lf 7305658328797149446158) (lf 52232641437727) (lf 52232641437727)) (node (lf 3547567) (lf 1153035866970128452) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 116554675683356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8338874188302428700867) (lf 138546787221558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 891800697216483350) (lf 614443) (lf 614443)) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 8412553054010376405022) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827939109294114947084) (lf 1135023662652096588) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15168323762) (lf 140748629737510) (lf 15168323762) (lf 15168323762)) (lf 94566926090284))) (node (node (node (lf 1613957) (lf 138547391594572) (lf 1613957) (lf 1613957)) (node (lf 11142049619144025096206) (lf 7896161321232462676012) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 103367511432038939215151126) (lf 882793497290637324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 104465416568880) (lf 3227927) (lf 3227927))) (node (node (lf 5435957263) (lf 954858784151683100) (lf 5435957263) (lf 5435957263)) (node (lf 3825655861) (lf 1135002771931267118) (lf 3825655861) (lf 3825655861)) (node (lf 811043) (lf 792721505279934484) (lf 811043) (lf 811043)) (node (lf 3457359) (lf 990910671586295896) (lf 3457359) (lf 3457359))) (node (node (lf 14563942553) (lf 1144040757645852700) (lf 14563942553) (lf 14563942553)) (node (lf 127007486189767) (lf 138546787385398) (lf 127007486189767) (lf 127007486189767)) (node (lf 893005) (lf 891795195900248086) (lf 893005) (lf 893005)) (lf 3506559)) (node (node (lf 1035923583082487942) (lf 9371873817837565493278) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858300559) (lf 9371900865823608832078) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638143161) (lf 114361827065936) (lf 15638143161) (lf 15638143161)) (lf 837765192095219717))) (node (node (node (lf 1384583) (lf 1135023663256404052) (lf 1384583) (lf 1384583)) (node (lf 401455) (lf 7896017207143898185774) (lf 401455) (lf 401455)) (node (lf 14564384981) (lf 936852085981970444) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 936852088934760504) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 5100716060) (lf 1543675923) (lf 1543675923)) (node (lf 103366643826858) (lf 98962489573428) (lf 103366643826858) (lf 103366643826858)) (node (lf 1062975421309026468) (lf 7674638249566820237332) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375457)) (node (node (lf 88521357582479) (lf 6862972508620426952734) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028805) (lf 927843784262795322) (lf 7047028805) (lf 7047028805)) (node (lf 909359) (lf 17181179930) (lf 909359) (lf 909359)) (lf 113254932381701)) (node (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 6510223433) (lf 1135023662652194900) (lf 6510223433) (lf 6510223433)) (node (lf 141304224653533) (lf 990900780410830918) (lf 141304224653533) (lf 141304224653533)) (lf 98961147199493))) (node (node (node (lf 2885804043) (lf 1144052852743716988) (lf 2885804043) (lf 2885804043)) (node (lf 3691405347) (lf 7600896323561772761134) (lf 3691405347) (lf 3691405347)) (node (lf 68725987057741) (lf 720657313769357326) (lf 68725987057741) (lf 68725987057741)) (node (lf 3473719) (lf 936857586761334854) (lf 3473719) (lf 3473719))) (node (node (lf 83418980840614172431630340) (lf 113254932774940) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139650796044446) (lf 9371972909123995729972) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047274569) (lf 1153029266679037972) (lf 7047274569) (lf 7047274569)) (lf 3391851)) (node (node (lf 11208532131) (lf 9371756724247253647390) (lf 11208532131) (lf 11208532131)) (node (lf 5302214667) (lf 1035930175722487866) (lf 5302214667) (lf 5302214667)) (node (lf 13577299093589848621104) (lf 140752253059098) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 810734803271188510)) (node (node (lf 11745452195) (lf 7600869300864496861228) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 1144052852273938528) (lf 14430134419) (lf 14430134419)) (node (lf 140754603065534) (lf 846773497975144484) (lf 140754603065534) (lf 140754603065534)) (lf 9060319286)))) (node (node (node (node (lf 1597579) (lf 102263641866298) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 954857684640301100) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 666609716973174796) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 8560118009296671146032) (lf 3260685) (lf 3260685))) (node (node (lf 113810124972175) (lf 954857684640038940) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916265447573) (lf 7896161322331974303790) (lf 103916265447573) (lf 103916265447573)) (node (lf 12913288357932668928030) (lf 140750105985038) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162439) (lf 8117504250012521594950) (lf 3162439) (lf 3162439))) (node (node (lf 3825410071) (lf 117654187327516) (lf 3825410071) (lf 3825410071)) (node (lf 97926090784102505085681668) (lf 1026933971449659446) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 87970997321750) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 8412526040113757855876) (lf 927828389892030494) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535523139599) (lf 1035945568885194828) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852564565) (lf 936845490254381104) (lf 7852564565) (lf 7852564565)) (lf 927836090298646572))) (node (node (node (lf 319495) (lf 963883579015348302) (lf 319495) (lf 319495)) (node (lf 11142328842320922066958) (lf 963864884700430380) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311441649815) (lf 87970326233100) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 1153030368069730352) (lf 3162395) (lf 3162395))) (node (node (lf 9731956877) (lf 1135002771930857500) (lf 9731956877) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 98962489393204) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 882793497827508244) (lf 1859747) (lf 1859747)) (lf 3391829)) (node (node (lf 15944730714125) (lf 774706000950558750) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 1135033558256894006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693613) (lf 1153040261929697302) (lf 7315693613) (lf 7315693613)) (lf 94560953008133)) (node (node (lf 3288670247) (lf 9298113863140357341214) (lf 3288670247) (lf 3288670247)) (node (lf 1071971074416656582) (lf 9371909873022863589454) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15571026104) (lf 17181409440) (lf 15571026104) (lf 15571026104)) (lf 927837189810274350))) (node (node (node (lf 1384581) (lf 1135024762768031830) (lf 1384581) (lf 1384581)) (node (lf 97318524526761) (lf 9371756733043346669614) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564368537) (lf 140750240186380) (lf 14564368537) (lf 14564368537)) (node (lf 3457325) (lf 7969876246530466807864) (lf 3457325) (lf 3457325))) (node (node (lf 12013707411) (lf 125351036895260) (lf 12013707411) (lf 12013707411)) (node (lf 139100906021037) (lf 7896134304032744914996) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 7231952420594004721684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 855771900802154638) (lf 9297942726354516951070) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 7896161328929044070458) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 140749299908634) (lf 8523735119) (lf 8523735119)) (lf 116557292929052)) (node (node (lf 15637815465) (lf 783720898263105580) (lf 15637815465) (lf 15637815465)) (node (lf 114912791167120) (lf 9372081013107238862932) (lf 114912791167120) (lf 114912791167120)) (node (lf 140754468831452) (lf 114359947477072) (lf 140754468831452) (lf 140754468831452)) (lf 954862085975212084))) (node (node (node (lf 11476787339) (lf 86865042718748) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 51132995575837) (lf 675618015739559950) (lf 51132995575837) (lf 51132995575837)) (node (lf 3391803) (lf 114361826525264) (lf 3391803) (lf 3391803))) (node (node (lf 954862087250813060) (lf 125351037075484) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 21475295280) (lf 927843783054671926) (lf 21475295280) (lf 21475295280)) (node (lf 15638257833) (lf 990873288190951444) (lf 15638257833) (lf 15638257833)) (lf 3408241)) (node (node (lf 12013854883) (lf 954849988058726430) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 958563) (lf 828752502127525924) (lf 958563) (lf 958563)) (lf 963857190736281630)) (node (node (lf 12550758539) (lf 9371756731943835041836) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 15235252384) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249067261) (lf 1153018272636338212) (lf 17249067261) (lf 17249067261)) (lf 117656670355510))))) (node (node (node (node (node (lf 286731) (lf 126452897726518) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 963864884029079596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48933972254741) (lf 12752224355) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 846773498109362214) (lf 3547567) (lf 3547567))) (node (node (lf 80999653353768227677749252) (lf 963857187447488540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 954858784151928878) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690001999) (lf 103364831592462) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 127555966140510) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 963883575726948380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570601027) (lf 1035930175722176566) (lf 5570601027) (lf 5570601027)) (node (lf 893027) (lf 104463671181334) (lf 893027) (lf 893027)) (lf 3539313)) (node (node (lf 55528894341157) (lf 1134993975837900830) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 1026933971449659468) (lf 51132727140421) (lf 51132727140421)) (node (lf 974899) (lf 1044925284241702948) (lf 974899) (lf 974899)) (lf 1144001175697211422))) (node (node (node (lf 106501) (lf 1144016568860000314) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 1135001672419475500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 140746883809292) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 972880885416919088) (lf 3326223) (lf 3326223))) (node (node (lf 7600770206283894702214) (lf 1135001672419213340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 846776247694688404) (lf 9371900848231422787630) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12986944728738600517712) (lf 972855591146553358) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391821) (lf 140750776680518) (lf 3391821) (lf 3391821))) (node (node (lf 10805780631) (lf 125351037239324) (lf 10805780631) (lf 10805780631)) (node (lf 1026937276696404100) (lf 117654187327542) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859787) (lf 7231916392896497319958) (lf 1859787) (lf 1859787)) (lf 3506557)) (node (node (lf 88859811120682653817520134) (lf 1144001175227039774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232104501263) (lf 138546787385420) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800631) (lf 103366442352696) (lf 8523800631) (lf 8523800631)) (lf 1026915281966759980))) (node (node (node (lf 1630343) (lf 1135020364855738446) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 1135001672419639340) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211594469526) (lf 7674638245168773726220) (lf 118211594469526) (lf 118211594469526)) (node (lf 3440927) (lf 1153035865627951152) (lf 3440927) (lf 3440927))) (node (node (lf 11879456909) (lf 954862082686615580) (lf 11879456909) (lf 11879456909)) (node (lf 1414197357163462698) (lf 837768493180338228) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 107598382910851810972958756) (lf 1044923084413141012) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424599)) (node (node (lf 1279072873654419468) (lf 7895981169550786134046) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 102261024456762) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 12751994906) (lf 15906676909) (lf 15906676909)) (lf 98965106622492)) (node (node (lf 3825606697) (lf 1026907583170740254) (lf 3825606697) (lf 3825606697)) (node (lf 1071970524325265550) (lf 9371972923417646891086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072701) (lf 17181425824) (lf 2072701) (lf 2072701)) (lf 1026916381478387758))) (node (node (node (lf 1384601) (lf 139646903238752) (lf 1384601) (lf 1384601)) (node (lf 97318457409680) (lf 963865983540707374) (lf 97318457409680) (lf 97318457409680)) (node (lf 1802442) (lf 8117504218126684389388) (lf 1802442) (lf 1802442)) (node (lf 3457327) (lf 8117540271112959230008) (lf 3457327) (lf 3457327))) (node (node (lf 1220629) (lf 927843783054671900) (lf 1220629) (lf 1220629)) (node (lf 138551150149804) (lf 9371900851529957670964) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407143297191) (lf 103364025892884) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 88521290481808) (lf 7600869293167915466782) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 9371900854828492554298) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 120959030493210) (lf 16040911023) (lf 16040911023)) (lf 9060483100)) (node (node (lf 3959808043) (lf 8412499018511429255212) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 9371972927815693402198) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 140751985180760) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1135006071070359604)))) (node (node (node (node (lf 1204357) (lf 102263641702458) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 1144008871808253996) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726246480931749908) (lf 1044956066809143388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227913) (lf 8560118003799113007142) (lf 3227913) (lf 3227913))) (node (node (lf 94567463469188) (lf 1134993975837704220) (lf 94567463469188) (lf 94567463469188)) (node (lf 103916265447603) (lf 1135002771931103278) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332689936415) (lf 990879888481943566) (lf 53332689936415) (lf 53332689936415)) (node (lf 3473729) (lf 118760007254104) (lf 3473729) (lf 3473729))) (node (node (lf 118208171532435) (lf 1135020364117164060) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 117653516156982) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 103364831658006) (lf 909411) (lf 909411)) (lf 3473779)) (node (node (lf 125906229436579) (lf 7822257243650597011486) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947140) (lf 116554675683404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859795) (lf 936839992696242214) (lf 1859795) (lf 1859795)) (lf 94566925910060))) (node (node (node (lf 1155205) (lf 117656670355532) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 927836087681400876) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 828750301762093068) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 882809992380973104) (lf 3277077) (lf 3277077))) (node (node (lf 1187857) (lf 837765192095219740) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 9371909855430677545006) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585320401323098192) (lf 81370168901652) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359055) (lf 990906273539784784) (lf 3359055) (lf 3359055))) (node (node (lf 12416393365) (lf 1135032458745249820) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 1144031961552699446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 140750106050582) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 783718705347707014) (lf 8412643126002923978782) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644900102929432590) (lf 7896161339924160348238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248887001) (lf 140749837697080) (lf 17248887001) (lf 17248887001)) (lf 1144008872278605868))) (node (node (node (lf 1106053) (lf 116557158809684) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 810743594062610478) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 7231952416195958210572) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309861) (lf 990888681353740336) (lf 3309861) (lf 3309861))) (node (node (lf 14027202705) (lf 1135006070465789980) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221098) (lf 927840484519936052) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1062977070778040516) (lf 8560027921910960783380) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342681)) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 7047028807) (lf 1144016568389828666) (lf 7047028807) (lf 7047028807)) (node (lf 909415) (lf 120957017227290) (lf 909415) (lf 909415)) (lf 102263641554972)) (node (node (lf 11879653543) (lf 9371972897029367824414) (lf 11879653543) (lf 11879653543)) (node (lf 6510223439) (lf 9371909876321398472788) (lf 6510223439) (lf 6510223439)) (node (lf 1711436586065690716) (lf 1044942876427747396) (lf 1711436586065690716) (lf 1711436586065690716)) (lf 1144009971790233646))) (node (node (node (lf 1006739467) (lf 1144039658738401380) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1135002771930923054) (lf 3691421747) (lf 3691421747)) (node (lf 53332555767885) (lf 1153042460281896972) (lf 53332555767885) (lf 53332555767885)) (node (lf 3522869) (lf 17181425852) (lf 3522869) (lf 3522869))) (node (node (lf 46732801187861) (lf 1035930175722176540) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551768223) (lf 1035926877187604532) (lf 140200551768223) (lf 140200551768223)) (node (lf 1071983720075411622) (lf 7674728321559367811092) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424615)) (node (node (lf 88521290481808) (lf 8412526032412612132894) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638143177) (lf 9298122885732774887482) (lf 15638143177) (lf 15638143177)) (node (lf 7047094321) (lf 990906273405468698) (lf 7047094321) (lf 7047094321)) (lf 138547391594524)) (node (node (lf 11611234467) (lf 810742494550982700) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 1144039658134208608) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 127554087092318) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 5100716037)))) (node (node (node (node (lf 1204359) (lf 963872580610506759) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 837764095133827116) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330785941) (lf 720657313635139596) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178765) (lf 936839988267057190) (lf 3178765) (lf 3178765))) (node (node (lf 81604190059559036492267526) (lf 94561624227868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996995733) (lf 927837187193028654) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418591) (lf 7674638246268285353998) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195205) (lf 990899676470018116) (lf 3195205) (lf 3195205))) (node (node (lf 963857191877664902) (lf 1035944469373550620) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1613893) (lf 139646433067062) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 936836693490270230) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 8486340030305348829214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939107644646129676) (lf 1144030862041055308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566565) (lf 828759099197292592) (lf 8389566565) (lf 8389566565)) (lf 94563100622855))) (node (node (node (lf 1105927) (lf 139646903238732) (lf 1105927) (lf 1105927)) (node (lf 11142328842871013457958) (lf 954857685445673004) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 103367511432038389123694614) (lf 936836692819181580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3277079) (lf 140750240481328) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 963865983540641820) (lf 3288473613) (lf 3288473613)) (node (lf 3825655849) (lf 1144009971320225838) (lf 3825655849) (lf 3825655849)) (node (lf 1876195) (lf 828750302298963988) (lf 1876195) (lf 1876195)) (node (lf 3490127) (lf 140751984640088) (lf 3490127) (lf 3490127))) (node (node (lf 14564139161) (lf 1144052852273938460) (lf 14564139161) (lf 14564139161)) (node (lf 118211393151171) (lf 139646433230902) (lf 118211393151171) (lf 118211393151171)) (node (lf 892973) (lf 8117504223624242528278) (lf 892973) (lf 892973)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 954849988864278558) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967751) (lf 963883576398102606) (lf 131405666967751) (lf 131405666967751)) (node (lf 17181769944) (lf 118759873577048) (lf 17181769944) (lf 17181769944)) (lf 837765197128482862))) (node (node (node (lf 1646727) (lf 1144030862511161428) (lf 1646727) (lf 1646727)) (node (lf 401453) (lf 810743596881182766) (lf 401453) (lf 401453)) (node (lf 14564384969) (lf 103363489021964) (lf 14564384969) (lf 14564384969)) (node (lf 3375405) (lf 140750106329144) (lf 3375405) (lf 3375405))) (node (node (lf 1812111379) (lf 113254932594716) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454634) (lf 1035926877187440692) (lf 104466155454634) (lf 104466155454634)) (node (lf 1892455) (lf 8117360107336654782484) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 105014166282391) (lf 7600842271570151194654) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973352521) (lf 8486430117691059191866) (lf 5973352521) (lf 5973352521)) (node (lf 8523735143) (lf 103365099159578) (lf 8523735143) (lf 8523735143)) (lf 113258623778844)) (node (node (lf 12416524453) (lf 6641611587432091074604) (lf 12416524453) (lf 12416524453)) (node (lf 6510223377) (lf 1144030862041153620) (lf 6510223377) (lf 6510223377)) (node (lf 141304224653501) (lf 108862389338182) (lf 141304224653501) (lf 141304224653501)) (lf 98964972601396))) (node (node (node (lf 9597722763) (lf 774706000279355420) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 7822257252446690033710) (lf 12550840499) (lf 12550840499)) (node (lf 53332555702301) (lf 8117234003248553295886) (lf 53332555702301) (lf 53332555702301)) (node (lf 3277113) (lf 140750777450566) (lf 3277113) (lf 3277113))) (node (node (lf 810731505810817156) (lf 116553870311452) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1144019321196232862) (lf 9371981916323250487348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7047258185) (lf 7969930269934786052116) (lf 7047258185) (lf 7047258185)) (lf 3457387)) (node (node (lf 11476967587) (lf 837756396002263070) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 1135009369001033786) (lf 13893198019) (lf 13893198019)) (node (lf 1657385143260282928) (lf 17180639258) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 86870344695838)) (node (node (lf 12550791339) (lf 7896017206044386557996) (lf 12550791339) (lf 12550791339)) (node (lf 1728707) (lf 792710506875322380) (lf 1728707) (lf 1728707)) (node (lf 17181958334) (lf 855780697229885476) (lf 17181958334) (lf 17181958334)) (lf 113258623778870)))) (node (node (node (node (lf 1335443) (lf 1026922978548154426) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 963864884029259820) (lf 130304812884133) (lf 130304812884133)) (node (lf 990910679573217476) (lf 1153002877862707212) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162383) (lf 1153022671488221232) (lf 3162383) (lf 3162383))) (node (node (lf 113810124955787) (lf 963864884028997660) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996881045) (lf 954858784957300782) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332690051161) (lf 104463134867470) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211591) (lf 936857580453101638) (lf 3211591) (lf 3211591))) (node (node (lf 5972893719) (lf 1026938369496236060) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 1135020364117164086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941675) (lf 1044923084547358742) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 1368103) (lf 954849988058906654) (lf 1368103) (lf 1368103)) (node (lf 52232238784583) (lf 1135024762163740748) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852564533) (lf 972874287273410608) (lf 7852564533) (lf 7852564533)) (lf 954857687928700972))) (node (node (node (lf 581639) (lf 113258623926350) (lf 581639) (lf 581639)) (node (lf 105015240155303) (lf 8412679162496524402732) (lf 105015240155303) (lf 105015240155303)) (node (lf 118211661586583) (lf 1044923083876270092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244315) (lf 7969930285327948841008) (lf 3244315) (lf 3244315))) (node (node (lf 10805715087) (lf 1144009971319816220) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 1135006070465806388) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 936836693356052500) (lf 1876069) (lf 1876069)) (lf 3424597)) (node (node (lf 51129237069845) (lf 6862963501421172195358) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486430125394151096454) (lf 1144052852273938486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 140747555454998) (lf 8389501005) (lf 8389501005)) (lf 94566925828124)) (node (node (lf 3825541159) (lf 9371900839435329765406) (lf 3825541159) (lf 3825541159)) (node (lf 936862535504150670) (lf 1026933971449806926) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140753059381432) (lf 114361961283664) (lf 140753059381432) (lf 140753059381432)) (lf 954858787440328750))) (node (node (node (lf 1646725) (lf 1144031962022789206) (lf 1646725) (lf 1646725)) (node (lf 97318524526737) (lf 837765192095285294) (lf 97318524526737) (lf 97318524526737)) (node (lf 977398781112287384) (lf 8117450174931155845132) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3506477) (lf 8117450199120411656248) (lf 3506477) (lf 3506477))) (node (node (lf 14161191059) (lf 126450682740764) (lf 14161191059) (lf 14161191059)) (node (lf 139100905971885) (lf 927840485727911988) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563297027211302) (lf 7969822183543728963604) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3514795)) (node (node (lf 87971601760398) (lf 9371729702649489375262) (lf 87971601760398) (lf 87971601760398)) (node (lf 14027399367) (lf 954865382027067450) (lf 14027399367) (lf 14027399367)) (node (lf 8523735087) (lf 103366441500698) (lf 8523735087) (lf 8523735087)) (lf 117653515763717)) (node (node (lf 15637881001) (lf 7600842279266732589100) (lf 15637881001) (lf 15637881001)) (node (lf 114912791167120) (lf 1026938369496318038) (lf 114912791167120) (lf 114912791167120)) (node (lf 140754468831420) (lf 1044949473497514064) (lf 140754468831420) (lf 140754468831420)) (lf 963869285229969460))) (node (node (node (lf 13624270987) (lf 837756396002066460) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 8486340039101441851438) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 87970459893774) (lf 68725718556701) (lf 68725718556701)) (node (lf 3440955) (lf 1044949475376562256) (lf 3440955) (lf 3440955))) (node (node (lf 1237015) (lf 126450682920988) (lf 1237015) (lf 1237015)) (node (lf 2621496) (lf 954865381221548086) (lf 2621496) (lf 2621496)) (node (lf 15638241481) (lf 8560280123490093989908) (lf 15638241481) (lf 15638241481)) (lf 3441009)) (node (node (lf 12013887651) (lf 963857187447685150) (lf 12013887651) (lf 12013887651)) (node (lf 1663115) (lf 9298194943326812946490) (lf 1663115) (lf 1663115)) (node (lf 958547) (lf 103365100175396) (lf 958547) (lf 958547)) (lf 86870344859678)) (node (node (lf 1417261) (lf 837764092583657516) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 17181728928) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249059068) (lf 7231952429390097743908) (lf 17249059068) (lf 17249059068)) (lf 117656804573238))))))
set_option maxRecDepth 524288 in
private def p27852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x408e6198cbb0286370a810cc7f182604f463a4c8b9916344c0a58d48a03f353c68d814b191d3e5e2e08f96a03b12cc2ad85ab20393ebe3a4847f0ff51c7e7d7871ea03b068426e472b8b821caa33dc80d08f6204a304c6090cf5406e2cb85390b9717042e550198e3e1c8434582fea02f19b432ec7030cb940567008ce90512395a809c2b305fd404601880331df1403e6a08cb5027a30b2767cecf05fd40360f38f3e8b9b17042e64ed983ce3b62805c20d0a593ce66648c41027a3552395c5cb1e721caa35ac7030d694026618813d1a89401e018802f006a32f461a813d1a913e5e7cb867aa00b1ca4801c60705f9400621c85949fff067c1244ffd80b63fee02c81709ff30a042ca4ff784ee09b44118ff58b8a079c1634fb99f723fc217dcfed05f53fce0f28f3e9fe309bc15a82ac9fdf199c34046638e5a198a7eecfdd00993fb678686889fd711bc77a4fe9806200d42118425089211b425346ef890a3ba2359c6ef0e2e1aca7f3c45508811b9e38186e69fcb155c26d460f8e2a183c0264fd1809a3f440c44fe38dca1c5c3914fe1825201b2365c6cb0c631c643184fd582663f52385c7210e1616327efc431107918ae38d862a9fbb18643064fdb81aa041a7ecc12b02212afe1388273157d19ce38b86728e1b1c5c386858c8c3f1c6430f46198e3618627ebc1351fab032c0364fd3809a062c7e8c64b0c193f3e33e867090df21b4437806c9f9b3b3c17e4fcb826e01b27e4c3f106220cf27e3c5690bf53f1629185fa9f8711e42554fc1819a05bc03483e29f7f15042e745f58ad617d27d3c5ad1f4d3ef624185dc9f77032c0b746c78e2e1b1a342c6950d093ee633a86f18e061bc27dbc25104711cae395867b0bd3170c2f48587058d3ed6786871c9e7f171479f4fb3819e0f94035826a9f6314dc7a64faf8e421b5a357c72d0d5d3d0e2598f429f5b168c2ab85e69f57149c2c784689f53093c1804fa782060ac27d2c32d09b53e8e27985729e0f11dc2a180851e0d3e861b4806c9edb3afc16a8ec704fa3db231ec7190c791846308804c9d7f14ac0fd81fd1d7d19e636986788c13182432b46f78aa2179a28bc6f70a2d3e7e0818d3e82a7040c04a81528bd717042d285ea9f3b164c7cdc27d04fe3dae7b5846a8c03180438f4f99879a15da7cbc6090e3a172a7cac0a307853dde7bb86c69f030bac7c04f939bd217646f84f9186fe3c147c745ed8b8617b27c7c1fd05a93e36032806902d13e2e35386010dae12aa7c4c55d0bd93e1e0b58df09f0b17042a082510b9e3e0e1808f098e3e1c8434546dd9e121aba302c6050db93e062b585fa9eff164c2324f1b8aa23c6a7bec44b0869099e17685fa84c7099c03182629ef7157c7bcc5c30b4e17a27bbc7170e613dd61bd8377004917262e185c91e923dce2e185a30aae17a226fc4b309bd3dc625c8565067613ba2e9c5990ba517d617585f49edf074c0e684d08de7182437985169edb09fc7b5c37f06fa00927b4c2dd0a9208927b3c2570ae53d9627984dc9ec73d1c3984f618b4a124c2f34f5f8e4a1aae38186aa9ebb14dc1e68373010a0e527adc5731eb31c7c39086fc9eaf3b3437d4f558a6e3d142b986630e5a1bea7a9c3c907853d462a88f4f8b8617a27a6c2570aed3d2e25b854509a13d2679c872a8ccb19947a3c7170ddd3d160f18253046d1bd637a85169e870cb426f4f41818e09a279fc273058d3cf628685150aee08c41d64ebd87da3af22f3c5c30bcd3cee0f38255046d3ce6396871c8ccf1c0c3334f378cce1c0c39946118df21842271c309067d090602284e3048206c279ac033039a05d40cc4f33819605c2798c3f108c9037e06f80dd0b293cbe13b82ce9e5b164c2204f2589ca0d8c79244e78972139c2964f2b82ea065a6e7cf2b1b9e0d446ef4f2b86b20d546e44f25808a3c92794c2f10ad60bd2793c06500c60144792c1b300460d02791cdf30ade3782790c4b90b29192e38d864a9e3f04cc0b7469d8e321a72301c1870c053c762a285de9e37170c2d385ee9e33141c2e886a98e3a196e304867b0e120b1c289858c8a0f141c286858d058e1c3438b867e8c0711f418d859d010a12c426486e50c06196c35482090a2a0e5a78bc06108bd3c5622584a89e2715b41e34f1187e23b542358f0f86fa0cfa786c72d0cf53c2e77784a69e131cb436a43e19d5e0f6e1ed806507c13c1e1e5837307293c162c9846a9e0707ec0fe816d82da11aa780c3cb09553bfe12883008413150c1044efd856a0bfa77dc09302c53be613b82a69def0584121815e9deb112c25344cf896e133a779c6350e2a188a778c7370d270c04303c6070d253bbe76686d49ddb05ac6dd4eeb8b9e14341634ee987e23b9e1bc84629dcb0de42354ee38b3615042e54ee187da11a2165c2c90b020b2a76ec4910b8604e423c8edd0c121c742e6857b0b0217ac1648edf8e5e19f6390867c9dbb170c33d872b0592161c2f54209810a082276dc44908da12a276cc271058d3b5e1e584a685970b2c28685ca8d73187c38c86b89dab0de4769c3f108d51bd639086f49da309442af82fd0bd23b3e3448ecd8e5a1caa765c6050e693b260428c309d8f11a4762c59305a93b0e1f884629d8311bc2054ebf88d205b61fb83f9004905ae0b5806102d93af624184629d77121c1b9832d07513ae6030806704d5) (q (ReplayFast.packedGroup 6 0xfa42065123818a0242890c0bf0155447e3158632a23b1594296511b817a024288cc55f0bcd445e0a58c88a22b19ac14651138cd644462d0910f856a09bc886c0ef0519442e7848efc899314ec26451098c3a18ba883c06104d144160fb82d6a20318448805103820616b487d51018d9a114287fc6d9095143f62a482dd0bbd43ee15a826f055d43e62f686f70a0a15ec2e850f78a92177a87ac183062e1352879c06101f143c62b2833b09d143be0c3859f098943b62af85eca1d716642e650e983da08a2873c1ed0a5943960c3828aa1c70bac2fd44c986361322822c277208a3cba870c5d11e921bda86fc6bd0e5d4376137859b21a5436e0928110a1b3064c26850d7834208da86acf632039434e25985ab0e193c662b08f1883fb07f416950d189e213aa867c19309a943362cd85cca197185438e50c98c1e188a7bec1030b5a0fa47be50c78a5608a2862c2730591430e0958116a18307440da50bf80c6019c0b450bd87d6108285dc06107c942e609c82c8a16f09dc15150b589323e22859c3c9095542c610f852ca15f049c08850ad832642ae2a384d4a15315b429650a78b4a112c852c6f71dde12a2851c2770b2942862cc844b0b9a1c7c254509f83ee0be284ec72f0c02174284dc5390b2e174203ec07d01594266099806ca12f0ca42204fbd9d7a14747de5095861a0c82849c5630be542462a085caa11f16843864f779eee10d2846c16b1b8d422e2789089865213a2843c4f920f713a427685190ace3dbe7b7907b035d42161f6841ea1073d242e550818ace13a283fc179032941f6077840f0ba21b0c393507b82ea134283cc30906793f5623a903907963f5439350778b963ed416450758ac60d841b784e8a0e70fac20f507183a606ba837c12f058541b62258eaa8d0f0c74343804ca0d71ad438a50698a8a1772833c545099d41962dc836f0b75418e0948110a0c3077c281505f83b60b0a82ec12f01ed416e13882c8a0b3037c07b4f558a763d52760c31b08960fa42ce8ec0a0af14742ee505586f23af2829c53f0b9d41362b585f2a07311d47f2c53f0ba11c561e587149fb703340b44fd58c0a129a77ac4711de93efe0ea819c9f4b07742814f558636130a79ec0c101553c660f18516877f148c1df4f1186120d02775c5690be53b662b08f3c9da3170478c4ecb8b823baa75dc04120991cb625b90388a13094c7aa45078a12141a165c5c105951c862e18ed08e3716a47d2471988f236e238bc0471e211c562ac8eba8e2712cc76547118b8a3b62381c03b1fb51c062598fe48df3076c7ea46eb8b823efa372c12905851b8e2aa8f44898712c426140f1805203c226dc4b309b5062e015818a831300ac0c4431d805a0c7218fc02d063d022e013808a810f009c0434089804e0222084c03b0211041e01d8106820b00ec08240f5805203d204bc039012d026e01c809a813300e404c41a5807a06920d3c03d034d068e01e81a281e700a40794331807e0cc2197c03f065d0cce01f833289bb12cc26e46598e421962353c7210d4d1af639086bc8dbf1c8437146158e5a1852350c72d0dd5195637c86548c9b1be4326461d8df21872312c6f90c491a6637c86a08d2b1c5434c46538e2a194a31ac7150c6918b638a862c8cdf1a5433746618d2a1982322c6950c891b0e36f86c28d5b1b7c35646438dbe190a28bc7030a2d1b4e38187008cd71c5c33546bf8e2e1afa34dc7170dc91a1e343869a8d9f1a1c36746a38d0e1a8a327c6d30c9d1a5e38d86968ca31c64328458d8e261632387c7110b191c26387858c8c2b1c242c6404d8c2a0132309c61300991836306804c8c17182c0265051863614ec2ce8397010608ac0c184c89ecb153c2598f649f13170c7c442c78b8a0b1a164c5c5059117462e085d08b9f17042e744c589621312263c4b1098d132625884c88c07150c3014f0f808e3c3a1d9c047076540fe020903e9fb3010c7ec4fc9808e3f22120c1cf04813dbe25b8f6e89c7011c2714f6983e23da27b0c55d1ec13cae0e68f2a9e4b074c79241af808a06ba0d8c045036106ce02281b2836f01140db4341808e0d021a2c04706890cfe023833e867b011c19e4343808e0d0a0dac0450369065e0198196811f00bc047408d805e02320c0c4bd03010c5625d831481f700c407d40f9806203e207bc03101ed02a602080a8815b010405644ef897213ba089c0430225045602181148233010c08c41178086045a055c0410155029602080a4814f01040534091805e0242088c043022103f601880fc89a312dc26844d3896e134a276c4b909d913ae25c84ea89d312e42744195806606520cec033033906660198198833700cc0cd4323806a0c8a190c03506410c9601a8324864f00d41934ee38b823b8a26ac4b709a941060209040a09f14642f9504d814a01f4825c07f0a59412612a825713d5411e6108cab027a3412822c52903fa07ec2ca904387e60fd40124ecb8aae13722f7c5c30aba0eb42f786b79d961ada820c0c3076a40fa1d9c3b31e1d40fe03f80a6a07b12dc26885b903ae40a281dc53d030e081281cc4bd0a520664113503786e60f2c1d65035a06a12342448bbaa06b2f0c2498be2a06711542dd50319b9613046c2502f86f6027c040502d826a05c2815c12b025216ea814c5b70b7204dc161502788b21112812c3ed0b29) (ReplayFast.packedGroup 6 0x7140c551fd8a4611aa8fdc48b020634728fcc129022d3e6e7cd91f788d647d62938594a3e71c943698570a3e305ac6ee4f9b8e821d0c7cd51a7a34e22e28f7d0831e9d47b61b983a8a3d713c42b851e99da614ac16b51ada106179a8d3d1ad0aa2470c2f3872f0c02469c45e87350c0a1ccc36991e911620f4429a857704ae224c2a485e308da12aa8f4c2dd1126095c29b857707a222c28f3c4830bc5479634287371e9d478e279854f1ecd47867a78511058d081612b82049ecf14dc7b34385870a081a8efc4c3071e477635686e8a3b707640ce51d986d20c9a867d0cf11710fbe1f785b706d20c8a8ebc4f90b7946fe1968f6109261ccc35a83a8a19f46fc45e85990b2e166c45a88ab0a6622ec25b902504ee22b445788b108ea0f442e787250e3a1aac7868ff31e7e224c28a8547219e475618b838ea37f46fc45f91d38bfa022a8e5c5fd1dd5472615984490b751c163568704a38b095c17e51bfa38a22f445891c911760f448e585510b3e22ac2ce88b50a761ccc39786d30cfa15dc24191bf0a92095c44951c9a39222ac2d088b5238a22f48e8c483239f0fb423251c9a38a22f42a288b123961ccc8e486d31126064c26884f1239b154429a83d10ae1472e2bd8f50a3931ccc36988b10a86095c2a883d10aed471e0f282c6a38b47143978601234d47162bd86f72387122424688b71daa22ca8dfc5e3237e0b6c16f88af03ca224a8e0c4f1049e15ca8dfc5810bc60b6c16388aea37b0df419151a5849e46928ddc2571de23d3a8dcd1a7236e120454551b78a66173a8dac1930a8e089236fc6df0df946ce1b683e2a3633b347a751a7a34e14cc23a85ce8cc3198438351af89e6130a8d3c533234d46b62d388aca34f469c2e751ab88f2173a8d4cf570bcd469e23c88b0a34b060c11251a386f23b828d0c3f10b2943662a390d8a3373d5c2b845d388e2174a8cbc3db07ca030c1e3516d8282052c310410b803e0064085913aa2d3037c324510782523ade08a80e381c603842ca4ea580ee02f40464e0d865e189e35186269aef106c3244651880e03d606a80f48c9709e41614649825a03e227bc54709a10f1609980bf1f410efe1b683e4868b0efc1e241a58ac617ea045c3450115062e01e802b02e6192c0d286510c92182c27b818a9a7f033c1f24d3b81920f8a638c067220d002e082800b03450d167e99093232e3bac82685f30bee14841a28065015e032c06280bf068634ec1e783d11aee31c42508d3f152a122c4ab4c719952394c638825504ae01bc8b44d779fa6465c775904d0bee0d1406580bf212601941a18d3b07a20f3c06280af029238346bb8e5318e2095c654807322da450a706c5f71fa6465c775904d068a032c05f909300ca0d0c69d83cf018a17cc29084a1150a34fe12a8e0d233534ee7598ca51c8e3a8412a83a7152a122c219895702ae34ea1a2d02d209a0d1413481db03ba16fa1a2d1970be6148c7758fd3233609540b5834508d534f60998170868b467484983f70bee0d140ac81571a7e34f47568d3b1d42329421783a7152934f61e784a3152a34f47524d3f9d663adc7538d3f079e10c454a519f80ca05c28cec56b05de17e28cdce531c9a128c72351979dd6459a69ec4331a79459e06683e300d205c27e9c5f30a463b4a6f9cf0d1b2b1a2417f464b805613d42798fd28117192c0458255209a3bac6f08a85879e0f44542464b9dd60f6a30bc3f10881022e77583db209a465c04583d70c2d022e82691970c9617cc2a6808b07a214d42bb86938d261c1a325c3cf0c2f46646f0408ba09a465c0459199034f37c46f084a11bd9022e8cc8df11bc2466413181ff07aa128c6f381a704d2031c0608c41192601bc04586170c3e02640a78d54834f019c0dc81db03ba07540e78daf1be636246ca802b02e600f48b3860d0c16192c328818b031213cc15a81a6a2cf048408e8cc91a42036c8b35199819609a40338170a32f424c775904d0be614847298e471b4a0f3c25184a11c9a38348cac0c52059383609a8e51189638346ae813d19b2464e20d919181be03e2706c135121a05c44598063036a235c0d08e0ca2a714cc8a9518f80d609a28c6cefd1e12462e29991898b36172a8c3c5490bc546162098594a303046c06a815101e6460404c44cb89960c8a8c1c41b082a118a8c0c62d0c4545fe2668322a2fb0ee41f1517b81aa03ca8bcc179033145de0e681aea2eb018c2815173884e117a8b8cdb10bb2371a884d10901e545be06183dea2d345a48b6c619011545ae31286d08c4301bc04c80890c331864310516980de026a8b3c41b01f1459606c813b020e18d431f463d80e2021c09d863d0c2d458e03b80bd014d17a67668f0d0bd1458634586890cfa3b342f4515f8b8a457428b86810e6617a28aec5830b12456e7a791599dbe0b1a8abc0c9011945560ea8198a2a73d6c2e851519eea44728a7c26f229b0ad4145514b8b3211c42e64fa1806a3e828a4c2f301460bd28a3cfe30985161e2c382c6a28b02cc6ce514380e602628a0c0b5190944fe1f88442a27b15042cc85caa277410c221507d8b3641f289cc5a31ee63d8c380513783ce08e2788c35d1e2144d60b98188a26717b477784aaa26309dc84fc2d5213e0b42897c13101f944b60f882d2a2573d242e74147810a051a894c27f05a9449e22580ef224b))) (q (q (ReplayFast.packedGroup 6 0x4c5e0fb82e905ad4c567b386f30df54c4e0f3827303424c461568237261f199c33a530d89e215ca985c1f71e5d4c2604e8344a60f036c0895305a3f2045c09282a2a607169c7668f0d1e9e144479f53018a72165c2624f6b8b2609ec7b551bf8aaa46fa97fc46508ce0fe497ec37f00494bee012804725cd4be60c68180a5ef163c29652f58aa2095c936503b84a2078c81d52f383ce406c7da8f3ea5e3061c0f28204a5df172c38e8f0d0b4e3cfc28891eea5b31c7428892d8a5db0d8c19e4fa384aa3e8a975c55f04aa3bc42f652e9803607bc91c52c189e6407285cc271217149f613891c6a2a312e48a8509d8a664272841c5332105104e1a4927c87df104c1f750a188e24282853c489214d054e24a8152a3cb169c8f252bd8a664b028dfc53325791276039849ca2db02d48b6410b80b6042a86dc0db21b545762ae91be8a1f143c8ae45098aaa1422973c56320e14b962a88f78a4f302d493c52e388f24aaa958c37d256118860588620878b077c1e24651823e19420ccc1d90331132e1b684ca876f0d8c1db529b83a64a6a93fc36724fd44d60dd91348e37156438d5145816a45128a0c0bb22811c4e2d187128e07046c38147018b461c02457cf9b115d490605e9240a0f30d7483c43b386be0eca271c35d09c53cae0198f2aa3cb479479f52e184aa4b72802c255200a462a84ed09d1ef14b2e13d92caa107420c7bc52df8a6a2e3a96ec2fb0e214b6e34287290b994b6678682c6a5af0b7c2ef52d58a0a14348ad4fcb83b63f2a35cc12f23211a5606480908137002404d431d8a3a0f0a0ccc4cd0331000e01686950c1e000c18e43d98d720f62969c5250a560f1a968c0cd02e14b3e28c852504494b36066902c89c303341f243b789c20edc19f52cb84f20092964c023032d45de0ba91769ffb09c43888ffd05194b1e13c827b1ee94b160608ebaa5870dcc1c752c184ae424495fcf590aed4af612a8572a57704b40b352b98aaa08e295bc5450bc54ad6397867d218946be29891aea5671bdc77784aca5630fdc23452af83e60202956d2ab122a11ec47d52ab890211fc5c74ea3a06a2fd2653cca71d560e8475152a98daa3b347b0525381aa494a944c351060a0e7c944517b823645ea953c38b028601bc953523180ce48c2953c0b10111126e250849aa54b00b41a88610a5470d84036527980e649e28b6c38b22d9005e05f8016a5430dac1ee5293829604ea7eec13d00e202e47ee9292a53f0da4190422d86de4a72111c2230a3e08b28bfc36922fd4a7609a9272a53713940d95291827a4a4294cc36306814a5e0ca922703314a56062808ca2d70c241ae8320893b02d41d184a1013245ac24e529381720e24044529180e20222947c1df00d9498605f816ea4a7046c9299260a51b01bc0588098a5170d8419e528988660cba779cef324e917e62b485f8802f003c00b806ca50f05e4140429185221652942c06100c60a3c161528386d64a0606683dca4ff1064190527d807e0c14343527b9d7207b4638521d8aca13aa03cc07900f614b20e6c1cd243949e61d08098a4ef08cc04b52758296450a92ec02924b949ce01780c500d90ed61da83bb0a5949c61b583e48d3f0d24182832f063a1a5c34f526f85de06ba2f4c1e50bd149b62d382b51f9a3d3a935c2df230d49a618683249e2f019478b526787d611542115253a23e03ca928c073012d48e6112822b018e02327fdc91d125224241968ffaa27348e44934ffb925a249c494923922711cb62a4872d0a5216449338ffb24a2494c1514ffb8a52496c7fd52678e5a2ff2932c41b24b1498e08d926181aa041292fc36b1a7d4976308862f01e5496e019802f0455455625b84bd22a9467e034919ea4b3049406d80f8a4a7494c0968f330451495e0968170a4ab0bbc2fd5253825a03140b8417382e63f42928c13302e2032c0628228a49f03041218268802b0054028808ca48301dc05446838c6e041a321c12d01f9051616481450c861a0a912c12524493ff678686689f570064046472d9f56176416f85491ffa01643968bfe9ffb152416f8fab0bb22ffc7fe9240a49b09cc80e81e70dda19f41634fb98b5640740d08fb88e8f1d143a3806c8e831d043a1806ca49704bc07e524986ca490a922c72f0cfa0b227fdcffb0e5a49140b89247a46616f2922c72d205948e627989289ff748e40998ffaa48703241f25241a47240b42dd523f892626b291ec499176d48ee0eb8198a4731cb469e52378a4e163c235523583be0b0a919c4b7097201a403385028e5b018c06580c50e5948c60318170a45f0db406783e2a45b3fcc915cfed06011b3622886990d9948a60be8280a44f151c267522581b603da911c379078510fe21f8594a443036c0928114a43f13942db521d82ea065290dc1991e6a076427542cf84fa07ec167507189de41c42744d5789aa07642674ccd9aae310c09e8ccca433010c0208164a42b3e7490a52179e060b5290ac2d71e0714ac7815213819640b28efc31b23bd48460eb819ca41f1894320520d85b6177a905c3eb0b29469e81c88b08e3712cc38d4f9ba34e22fc90582ed10f23e6c1f888b7115a040c1fc8119241a05ac68e520d891622e2905cf9b0b26469c45f92098bf6149416b52078ad2099a902c6d31ecd480e300918aa40342447ac8f66a3ff09bc2d686148317) (ReplayFast.packedGroup 6 0x3cfc28685ca8b1b16642c6449d829e1272085c053021513262ce84c8a7a716649e94f558b3a3d525d5c53317550f1602083c4a8971ac41d454498a7650da9f4c27327d24032a23c47b1da151162789434a63b45dc98e4f0f9d863ba478754438a8a4dfaa20c085146550de18d9436a87f1c943559436a87b182416343dd80c20f72a1dc08f06fe3b4aa1cc0a31e2550de1e592c2a86b154c1e78570a867153c2b84f2d8b2a111c796812b2863038c088542f862e13c4833542d8cfa3fd27ccc5351f3150ae75e851d0bc550a67f185d0a84f0de49ff542583de06ba191c3090645508e86c8beca8434d44772941f87da1212a0ec3cf0aed506e1e885350aed50662a885709e03123478051ed879647b2a0bcb831dd22e329b0c03d00760ac28e0c57126c20e4a8dad0d9238246d2a0ac32308494ba62e2855f03ce145a87ac18d25d1082687a8208a82711dc255541187a20e3a5c3c3cf07a22e1aa07c3d1159d50361798162a8170d9c212540986f60f0aa03c2b305594b5e2a492d6a80b15b4051824a9daf123476b5403891a0f3c25346c383ca1b0a82bd05708cd4eae13993aa99eb0ffc1fe8cf4a7f307b412546c38aa2479210bcea50495082e10582170a591856258831b0d8512d615993f884eb12d413a8614a8034b548f753ff8ada439a9fec4b923414fee18b92c281c3038408c4fb5858e3ed42e853f9833e0ab29fbc47b21394fd62a89082a7e712c4865909aa7e30cdc18a53ef88da11a29f6c20318dd445688a8722a0f7133c8b5907aa7d707948f253e9834219fc33982aca76b4ed4524508b86e615c484583a88d93038c08c44df89be1b229f3cf491ec14f962428f30a7c711fc84e53e188fe3b4284ec551213944f60f2913d1f6a0b1a797c2db1e5e147c90651e99f3a47a29efc55d0bcd411616d9044a2b7157c0f3915aa7bb04e49228f4ea7b714dc29a8a208de715841b986f2a7b3149411452fda5624bf423151e19d9a3c348f053d78a62145a9eacba7079a2f0a9e3d3c715a94f4e23d8fe4a7a305e42ca4e558bb239529e7d32724d211aa9e6c31b1b954f2e295837d06fe496c01253c98bb23cc29e3c3cd15bd4f16047807b08d14f0e2fb8f290be54f062f48656a77f0c6c49353bd806a00c420153bb852a16529dcc3650779435e0f1825121ad356e6ad8ed2a76f2e9c23e892aa76b2ea45f7892d0c062bca9bdc3f126f63b4a9d9c69524454ec60198031054d4c1e0929306a75f0cec2b29070a75b031469e450f8b86143a9d5d2d525dd4e762e2867d273948fe2af8f4ea47b48f424b923ea47b48f44e053a98a6647ba9d3d1b10e39163623f85cc8a2719fc289450f8a1e163438686850a271cc48f0450f8a26143a96dd2db0e214e967418e73080e33a29d1d24102bd4e8613b9208a31f01948c7539f9d1232740a88d2ea6f34de416b520985da48229cec5890e154e6e1f48506a7330d94193539786362dca9cac25704aa27929c9c1391a894e461778fc68cbf4cd425786050cbd4e3e36c84aea71b04d40b7538b8ac613a2873c5490e5a439a992c255264939e673c85d91d514e261b38326a70f0f241a253858da61b6a9c1c4af0602181c370538184aa15542bb537f806a00cc26a52558ad649529bec1e304a24cd2354c079011d141e2e082730b5a141c35485caa6f73dac8fa4ed184e61664768537983e20b9a7b5c2791ed54dde9658594a6eb04e486246658b3217041f486648b13144c2c482c69da30fa4768537389e24db29b8c42d0e190b4e16b82d304ee0b9a9b7c44926db0acc2de536b827a30ea9b4c3cd26cf0c6c961536581de1fa29b1c56d0785443e887880aa6c313c418b84cea6bf07dc17482d2a6bb3ed48484ed18b5a3b429adc2b505194d66022804709dd195629582268347068c32a8636a6af095418046e383421b8a8e2d0911e124712332c4b30cc94d560308faaa6a7037c07d535186f2119a7fcc02100463fe29a7c3cd25854d361bc8f948e1f101c6f146c388161b0c387534b9d4a057a9a3c553268d4d262b683790a5919863308576a68f0f342b8534583264a7c00e92388ccb16a438644dd846e199426e50d18cce1b4c11b8573033e434217dc1e704aa0bec16352f984f24be2670c56309d510161b38320880710142018ce0a5f307bc97c53438a3a14ac115430d861a4a7a9a0c1ed26554cfe12b922ca65712dc2a390ad26564a7a99ec25706014cee6f990c4a67300cc0178222a66f0f0c1b8851687030e042bb529fa15a4a7c86c4bab8a6a14c45d55335810a150c1034c33997604f46194d419b4635040a68d0a9cbb076c1304cdf828636e2202cce1080a102472e4cdd84aa29ba201ccdd0806337a999cc3d18260544610533183e209dc16c82d49f33154c7cc4f039e064cc26adc52b05a9335e66b8d5b027a3122882c2eb22094cc67ce82d49f7731c47dd532f80f20232996c40919c54cae185852ca653031c048532786160c928fed1fd1b414c962aa8572a64713e4275532186160c82985c2e926154c7e27c9087263b45ac26951fd996a04fc6a049ed84ae27b28f1c59321df47f42fd46df8a6213cc8f186df21dd4bde35086fa9ccf4bdc2314ce19cce33842038e5e819f033c13549ed84aa27b298dc537040d355e060826a832b13546ab819489bf1bc426f5319892e17aa7cac56d1f29)) (q (ReplayFast.packedGroup 6 0xdac1de54959f2a5254a1c4def9bde13646eb52ffa5624bfa349c2550d264e0235ec5410d793ede0f18fb6a957169c7f854a98086011c22354a787e247daa52c3ed1dc908ae171822aa94717f42f94e559caa398a7b7d3230a8e13e47b7531d89f24c72a50c4550909527e7ce91f6a93b05ac6d85209894636fa8f1d1e324114a8e02392a2a89306842ac86ed261f19f48064fc588de5122198c59d08de185211ecfa7261e08f211dcfc51da5026e026860f0d46188c04d8330846b08ec2888234846f156c11b549b8abe1caa9c7c569078d4cd635f938e8cc314d42aa82530cc24cd2a4ccf731ec61c4aa4bc57b1e9d52561af8340a927169424b85e6a92316042e545598b5215629bbc52706fe4ddaa47c3e90b4a143a9f4c5ab27d152361bd809f078d4f5e25893d6a91714dc98a543d8a6e50f410243bf8e3a173a1ccc0c9077d0e461cc850b07214bbe388935d26493f8e9e98fe3099145662cb92ee8e571caca45858122b1522e7a7857b0e55522629985caa36313bc275830f25d908de80681a11fde08da7a1d177035e074415042d783b2065a0fdc27d03f60b5a784c08518813bfe2af8eff1e121a242bd91b08ab315647a15129a25203eaa00c0ef19713e5e2c5857f0a2214147cb82c6a5b34b54a0092d90b95521e01980310549521615086b9054d24e612b8938a90714d49c0531d8ac64e2c98e84eaa9031b4c9924173807a05caa3fc139122937ce6f98ff29e1342447848efe8deb14ec7aa846f0de951f628c83bca8ef51dc7aa471f8e3e12aaa3dc3c9095d51e608684428e3f1c7c84d54779fc64f4aa3ac46d213550de38e8ecd1e354816239846f1201477619b83bca24b481439946f5a3ba50da36bc44b22491af60f186f48b0f17b437b85110b0d19de35e86d688170fa4205464d8e6643b2205c44b0815137e3268676886f137c21b4f5f8a6211ec18d8f5f27a551ce2a885eca8cf13cc38d4ef5879e174c38f8ef4a8bb0f3c25551bba3763f927afcf5f269d4eae2799432a14b09545c0cf8320352dfe2d393aa96eb0cdc2234b638de2136a5abc47f203217325a5c49121492c1e7ab8f4e87630ec45ba465387a23c2a1d8cb4b16ae2e041d88b070ca62d8c23783b116db1cd430283d109552d5e5b6945c932f0f6c6f043b196da2dfc5ab83b10bfa2e021d8c3b1132e12445ba4b5796ea0ec44cb848f0922519c5ab54638ad20ef25b6cb6d16952c1e78d8b06a1430d841a04f1589163c525b6c65316c611ec2e383b1132e2db45ab8b75090a05ac2478de89f3309547cc4b6d96ea171c3298b630762265c2428ee916da23be24590a08ca70fb43298ee516ad194e5ba83b1132e123c5a58b750796518c5bf853f11de3f0c32986d6a8db518436b54639696120c1d88b7511de11dc1e891a307b6517e0b58ddaa8973e34270519b8aa2466c37b528f819609aa8ddcf59270142ce2a891ba883f14fc20f50978b2e42427f5c36d251d1ade307862328b10ec61d88b7487c30de4a1c43b187c22d5c35b83b116da425c36a8ecd14fe3faa84bcb4b07a20f845ab86b707622db482a8b63089611bc25384891fd7472c5c04eb584ae3e625bdc3cb090e3faa1f0cb4b07960ec45b6848707361adc1f0846d09062d8c22584a70daa3b347b08b810bfa0f6c75943e196960f2c1d88b6d090e0e6c477847707c12b261e5848707360fec225846f1d6a3abc78b92a094ff12242d286f68d6f2dfc5a5853f16fe517c5ba86b717020ec45b684890b9e1c743938a7f0c0a42ca53fcb750d6e2e041d88b6d0b4a12247668f610bce2d5c2af934d14fd28661e78533094e1c7c2e846b796fe517c5ba85330d6e0bbc53f91b70e4a1b4c9c083d116951ade29985fb1f8e15ac5ab8a7f079e4e0437e8b4b0d4e180423a8ac92585107e24085ce87632dd450c83b116f62e04246841f16c61adc2248b4b08de3b5ca2586d48d6f0fc450c8b7b170212341d8844116962c1c19483730796169c1d486b70bcd107e50c909716fe0e6c22a83eb09061104271841ea12f425c5a5544b9d9a179c2d38b06a12f425c5bd8b80a12f28641f8848d07960dcc29f83b128962d8c2e985990e4a3f5435a8449212e0ea2a25ca1907e212341e583730a7e0ec422a88ef0882194c194944a9433518c5ab83791d7a2c1c5ab83b106f251b45a58b7516f62e042d38f4f0e661b4c1e88535270215dc53f825727fe2862a38c365232d51be0fa9348a8db1bbc5ab546b84de16843855463a8c62dfaa34c25503c64c6aa31c53328c5519e7758b80a8cb13c47aa546396fe517c5bd8b81160e44ac97254618c02173aa2fcb4b090223ba783c6fd2701194e23a86a70c024b0c78390cd21360c5c329545d96fe474c5ba545b87d611542214b7b96f62dd2564c3171591401615a900496f72d2c045925514fe09541d8853507a215dc37e86a70c023b4c798837108da0e3c18b8ac90bfa2dfa564c6eb2136462c329ca1916f642b456443b18aa215545c0925514fd06ee35a83b082e706ec0b9400b8c6a194c005545980de025aa2bce4d19b2101c71d545585ba461a07bc08f01224ca4891801900c203dc8fe5453818e09aa7c7cf8f011d42a60fb90a8a6034c047f1909aa8a311dc548544f890649aa10bc21704514d763698680a4bb035492e4f4ba6ba3fca0e6cf4b039a13aaa26c67d0c02) (ReplayFast.packedGroup 6 0x213e0b48031006a14cc972872f0c02213c2e74c1182d22866972885f8e6e2136303933c907f00ec6084787884a05a401980350ff6214c26984d509e2151c3cf85511ece3d5c972475b89021d6a212c85f006200d43c3883f084a11b484d877b10111096212883b08da426c3bd8864907700d4018883e884b05a401a803124ce20ec42687350c0a00c401a8424909f11b441f484d82d200d40189267109a20ee244883b07da1dec773947510b920e62cb90388f0f05a43fd8787107221323c3c7fb10be1cc4397866b0cfa1e1c3cf8a19109e204a3c3c787212e21523c3cff30f0e061c137859f229928668b9901b10a9213e0b4802f00663fcc3cf81ed0aa214c48ac88550d46152416f82270fba093c936484d9e3605a241cc84f091a122441c8ed51099217e50c885e884b0fb42128edb0845286601a803124ce1c74766816914321ff462fca7f100128660b485a70e3a3b347a8485f8e3a3b340b492e50ff51e1e3ee88130f0e4042424c71d1d9a4b9440147878fba0b6c409477f8bb2317a3bbc3ed08451bd61e891f282d31bd43bb803500620fb42128837090621d429f846d08461124433816924ce217c02d80590066017402f83e507a24d3442484871432154c7f485970db621bc36991eb09a505a602d805902d21bd43bb80350062499c42f878710ce003c02d811323f6202a3bdc031006a0fb424184248eef1dec018803507da495421184250efe112423684830f0a1ddc29f85cf0e4e18141e884ae9983330461c813d1a993bd60a7814b1a3931e6648814d18f1322e0188035290e164c212483f87da10923bdcf81209a17f401a803124ce0fb4212842308da11242d9877a905f351c88b8d108ef70034007814900b601640b78113006200bc0088033006a11ac8fb851d0a560de414080a705520b94113824f0ef64e0c6459333071220bc8fd87f08ef7016c02c814902de003c0898031005e1d944008ef510b11bd641f92550dea016c02c875b0ef6059c018802f001e41342fe93e5109a044c3fd8ef58206411a40dc5331de91c3e01880350e1d1d5e661936b1a9d1bd62b5805b00be1bd422f85f30bfa4f9237ac81b0eca401c2fe94431dd61da42db87510eae13c437a50078eca495439c805b00b205a49f287610896122c6f2481b80b6017c6f793e508be37bc92a8f8110351c3e6e5870f1985206e02d805902d200c4017881b08e6401ca2c94a3090a330aa51c13d080e30e240dc03110361dfc09c9459200d37be2b594a2907f215c6f7883ea21f05c4784c473198520fe3b8883f10ae21d423f87e921d61c8c33585a1221d20fe42b883f0bfe37be02d8059288621b40b88dee9b6700d46e585d91b6537be4338059006a017c41b83e506360f446e4483f9016215c7848def10ea166441f886d0a7253143d78873104e09cc83b94d5006200bc6808c6f027a1dc2a62c59910163d2c4138277298937be02c805d25ae1ebc41b877104d611f46f74f09a9ae21d496b8f090f5d536616d90109e13016c02c802f0ee220dc0b88f08a9af11b440588570b3220fc43694c504ee209c768885f1daa21247af8836a98b0a0ca6282b30b322d5c3b854d588fe1dc2a2ccd4d080e32b277ac4871de9496e40f9443104545f64019443101145ce16e86a290e70b64808461980de02c430c9458907f00cc01a9443263e21d4439937f09a6153c2a384f124021eba41dd1731076122441f5173891a124c42c4b6396c61c927d0c5330b911a8e0f6854924b5104e7d090ad04d50136182804d08261a8c1fd9173065d0d76061917c86470d7419154d384fe4c5a8bec35f22f9534620a8594a99f169c46951df8a76477a0d1c305065d04160d18104a99b0d3c308538d9226245c1968904a4bb148429383c29823046c92e440f87d2103a606c0c5271930166088c051819532e0298170a70f165c29c93868c33186404354c9a41e04eaa63c12d25a149860aa9260a4a33bc47b950c9a1924942a62d4870fd1530e2c891f6a9834d747f953138b56156c98954bf80d201ac16154bd89e62fbaa5dc1330586018c69e54b98bfe16da40cc1331e6504be0978818a96f52dc48d893708e224b2a5bd4b717ae11fc5fa54b788f211cc5ee54b58bb217faa14c1591e3d4fb602e805904c11a7634e832ea70f50a4261428b84e20a2a9bcc4b7097245d60329174a26b0f4452444df857a137c89a4c058ade30129b2c5ff0b714aa69b28770a22b35540a08c409d433a846644e5d81963972753cd891882080c6d24ea182863102701d37905a10c7628c831c9bdf00bc0198e0327da39426c8c54709f21342654c5d90b6d32966e185d91b61174688a85d0905311542db48259bde364240cc29d05851ace38a86b30e350f061e0881c901f32941d38ea08ca73acc75383a119510f061e0865310510f061e0882500a6015c9c7881908be12247de880f00a2011c022804100ae16bc1f284ed07a20d141d88e9f065a204276bd3870ae10f06023804307820fc422343c18ca620a422488190b4a122440784751dae20441bc83c09daf4aa476b465380a2011c0208057295e0ec4329881107c60f3c9c78819090e0cb474f538f87e252a2329c379271d0f0640e8051008e010402b880f08ea194c1f283c08ca7153432985e6a9670dcc8ae54b198d635c409e8cfaa95f158c9ac54ad86c2)))) (q (q (q (ReplayFast.packedGroup 6 0x1edc0f091e50f65100e2078403084a21cc13b9487056610e42cc87fb08021e7a21cc551210647143c744258872100c212847b0eb5109621c84250b36100c29980330b9a172484e871d100a1fec766931f1ea2200c2c2831b20fa1d2221cc403105a1fc42cc93e30ea1103e201804f08721eec3df93d30e3a3b342074439880610e4409867b0fda166484e44398a660912212c4030fa21f742cc93f6881f4b943d94403881e20ec236841314fe013c018803524ce100a209c5332255103e41d846d0a6600c401a9267225621642d28f5088071f047bd87fc87ff11b42e743df8b4a12248d6424583ce526a0b4c1a1295503b67a485cc809f10940b485c3006a03b402790ad10e609141ef880910d6208c2d392e50962167413987330e5e1c2c35583e910ba00d4856886b0a623b544228f31106a11b49b443df809e03b42998169006a42b421283fb050e1c9438e86ab1d9a4b947a888030b4a1ff47d78ed50fe24da43fb42878b325222122c04f01da0b7c351404f848a03b42128169009e16742cc917d050e496c13b9487051b0acc200428782d21b0c8be404f8806091402780ed04ee0a1c02c8031006600d402e826b04ae213c146917d07be38b41548e230b621304715428d87fe510c076842502d200c401993eb0802207c15982a9051a1d32201c55102d10ffe143816910121b0c411404f82d2091414380ed27620f7c212804f0ede53643a693eb04e6155ca47876d27fa1d82027c24501da521c14383ff009d100612b8fcd25c9013e12280ed00b60164027802f006600d402e88350f0e021443584d30826095c2d88c4a87ff05a421280ed290e0acc9d8828707be0ffca2194d9103e0a36146880c87ff4c0c6ca43df884a45f440487490fe20a3601780350636021423e877f18c50a1e07690910e52181c143828d2026521a146c0ed084a09b413b913d0fd90a1e9fa8168850b146c2948527090a399a122c0ed02d21e3c12287ad084a16645bf879104ee521c1598b570e7d09160b480ed0f1e169c21285c300b200c401a805f288653643d387910962167413982450a624b9439987310d561c341f487a11dd21e543cd83df06360f349a783ff19dd0916a2187a7084a016c02c803508da1e540b8831b1b663742076c4250a962124076878d00b6016401880350f2a1cfc0b8831b01de32f2076c1ed050e0a1442484250a96167402d802f0066017416182450e661cc439787370dce19ac339860701da20242a4818b9f52089a076c4250b3a05a4007801101da1f9c8b987d3050209cca4794a70fbd03b60b485a70a621544212859d0962170c117802f006600d413782b5295651ac146840101da37fc2618c4f031602dc936424583da10940b48031005e003c008803325ca20243e8872d0a9245cc3518749044e0a043f685d901de09c46768f73291e091411f88050ffa13bc2ca84390b750a1e142846d084a152c2ce816921361c7476692e50fa20a1c7d08804850f1fc484d87230d7e10942ce84b102d2170c18d8fe328ee3d7c27887f721e21ff42d283e9081e0a1c3864285850a100c212828527a61c747668031006a152c18d847b19e23f8c0b4805b00ba4b9416187d10512397a201c1690fae462c38e8ecd25ca1fc21fec5510ae50a16424854b084a016c02c8033006a017402f82850f1a1f9c2a487470bba1f840b88473206237ac2d7870e850b0a142a583fd1012159c21281690b4e3d4439987310dce19cca55819f09d6519441a43fd884a016c02c8031006a0ff425f85490bba16bc2d8817108060ad43a4880101de3c2225fc3fd109210942a5859d096205a42e1805b006200d402e82c30f1e169c13782b51ea24ef439885af0e1a33d473543fd850a159c25c88490a9610941fd805b00b2003c008803500ba017c27482c30b7a117c21c90f10b2a0f8c14091730f1e1e543d282b506360f4472d42858a9612fc212805b00b200c402e805f0a060a143f2876d01de443c4314285909205a40178033050a1e343f381ed0a92089c1279250850b317c0b485a3084a152c2ce84b100b6017416184f3084a05a42e18031006600d47308cff199e33cc67183fd056a0a1438685130fd93986212803501de398415a87489cc339a42048e6098bf21242a5842500b600c401a805d05863b6c8b98c5f0f1d3b6e01880351012317e27982b51cd24cb473048499092152c0c3884e98a73b34334484f83fe10940b485e500b200c4019803500ba095c1358dfd1bf237d46658409296a37ea424c1ff0a96016402e826b04ae1f5c2128059006a017c18d87e107ca0f4471c454b884a05a401980350a961f8ca2184d3109e1f9c278878d0b321544900454b82d200bc019854b18a61e9c0f68551109221ac2a48227049e49b4401484982d221248c54c53884a16840b48033006a510c26984f9109e1e543d587ad08f63e822a5c1690a96314ca2192f51011152e01980351dc61c943698c530a961352629c16925ea200a2a5c5c703fe05a401980350a96134c2788c118aa23d9a427c033006a42aa3c3c425106a0c6c3d68059005e00d43b78603010a1f9c62982e504ee4c5ca438f1f18691096212878718221dec4274c11806a00c493381690066200c8be87fd09a613c43f885330aa2317c39986d30ae20f44400484f8f0e109401980351822213c43590ab0f59) (ReplayFast.packedGroup 6 0x95400981e7087214cc02f85cf2036172c23685810b323fd43408f0d0da61a2417e82b31916214c2aa85c8801f003c0068013087200d43c890ad04aa2e0440f400f8062013c009800f001a004402e805b103e165c0d78555240213c4670874480bf10e438e87291e1a181c16382fd04da0acca43405b83c6004c2a0843900b647142e582b30e3a521c786826d058d016e01880130a8210e42c085990b2e3fd417d88530d0a0acc39483ff191500c60188033006a134c27881e304a2004c2a0800d0b8220342aa85c924021bf42be86010cb21af41c285ce806300cc01a84d309e2094402d8012801f00340098383009e00cc01a87cf104e00c43d78251001e21b426984f100b715542e492010dfa1604a164031870610e402d8059006a017402f90ad10de003e009800d0706209c02787cf25e6202a006c013087200c40198ef905b20e0c00687af0a821dc402787cf106e12049be865d0e4a173a006c439006200cc77c82d9001a013c00782570f15003e12a800d80b6003c20181110872016401880331df2059c006804f014a0b649f68013005e017402f86f30e721cfc3b28c2d196a3214685806f01621d047c284711b4602548c046f38872016402d803100663be40b3804f05b24fb43854403a74210e2009c43908060e0c0278031005e00cc43a87cb106a1d340098ef905b21eb43b7854303c60944042937d17ee2fe432b86f3108a481c20188350872004c01880331df20b643d6876f010a013c3e582510e9a016c02c802f02ce30b2009c7510806208c404805d009e00440d787cb070621d411b887119c213e400947518806013c12a87ca8e9b10e43a68035215a004a3a6c04f27d9004e201804f0f960954027805900ba09a4201838310ea21ac298804f0022017402f874d0a06158c83884f10806013c3e5838310ea004c99286fd0cfa1d442d88eea8ea3100c02787cb08723fdca434013880601640188013006a017c422833d24ce21541f18865079e38e466a8e47080e16bc71f474d8806202402e804f002206bc3e5838310ea338443884f30342382a3a2c82109e6207a21cc7450706100c43a804f0f9e10e48c587250da614cc9c0886707060f4441b4745809e1d1421c84030f96462c39486071dfa1eca3a2c2550e891d2617691e28e8b10e4201804f00b6016402e82690e8a1f2c3a482c310120ad470c82ed25c2208a3a4c7450806013c3c2800d00b2029402e82690872016c018803302de32d46428da31af605441448d0b0dca365a3a2c4391f06462a21cc04f0f6210e41c187e90e8a1f4402e8011035e15a412a84030fce481c3e990a5046e1f8c99187e48e8b013c3d8825500b2017413484030fce14cc018803500be1f6c3f083e3079e4e0437e860122961f7493387df090e390a21cc775001a013c02c80a50f62095402e826900b6003c0b78c851b4605440888d0a8807013c02c805d04d21d1412b8403087238b23a2c439005e00cc111804f0f16100c12a8e2c880717f42014439880610e42fe87448873016c02c843902e2013c16f93ed05b600bc3db87910e9a0944616808510191d1620190930e8a510c02e805f0a051d1621c82df08061d1402793ed0e8e1d2402d805902e200bc0198ea68e93013c3c5878f046e1eaa3a3c04f04ae09543c54745809e004402e81af19c11c3e2ee854905c108de0f38236887310e420185fd2886017402f850320511c2e018802f201d152e2cf90e48873100c212c5fd2125100e1c1840300b60164018802f00661dc40b8854b087232cc6148143084a35fa2a5c3830ee2016c02c81710806013c3e78031005e1ebc9f68251196a30b46cc81430bb2368221cc3830a9610e43f4454b8706016c02c8171009e1f3c018803300ba09a412a8f69196a209c14492e088070e0c201877b10ad100e1c1944310da0fec201854b00b60164018803502e24aa465e454b8706013c3e7803525ae53643d793ed05e6094471744bf8b2a103e147902888070e0c41b831b10ad0e0e207855f04aa0e0c0f3916106010e0e2078255009e016402e82690a96157c20185e5006600d41c194d90872496c3c882f30fda37dc7178f7b098244921c1c40f04aa013c02c805d04d2152c2af803307064ce47b484bf0e890e0e1c1840f04aa157c3c6926d0f1d0e0e29b840f03c60954027805900ba09a42af85c3005e00cc01a870b1bea31147118c010e1e061c260931507061f5a387c54b2886100c3f192f522f91c2e2078255009e016402e82690a96510c018802f0e8a1c2c38787688e8b103c12a804f00b20174134854b006200bc3a2870f8e1e19ee66c867b18951c3e02d8059006217640b891fc8e17103c12a903b0cba1a3c18046a38a62157c7d18f571ee5152e20782550a9600bc027805900ba09a4625803119b2100c3b7867b827a35722e4c033006a4dfc269852f261916161448c4c8a9717942ff44c384e2456a25fd26d0fd9103e207804f08061f2c2a884390f16130c16d84be8987013c20187cb081e10e43c58551006200cc77c84bf8f664fac3db4439809e016402e82df04d24ce2212c5d91b09103e02784030f96103c3bd87be881f013c3d884030f96510c3e38059006200cc01a805d04d2103c3c5818704ae37f46fc8df5199617642048dfa881f013c02c805d04d2100c3e58551005e00cc2a48f69044e)) (q (ReplayFast.packedGroup 6 0x5d60ba824106d2133479591bd04152fe609a845e8eb709c42cd875a97ef45742b7878c97b3159c99146d788e629fc86f86d69703112c53f84891e152d5e85c8edf29252cae1bc83e11dca0c44a4a41b382fa06ca564ca09020628f2526cdc9071a30da525cc8d1b1e08cc6ce466183c60f443304a438b4e168c2d28b2a90e30f444384a3f818201b251cca3918da307409f8c24947328e46b98143195d28e609e814119f928c62798ba49447158c0e641d3808a074c0364a0b86464ee419349fb82f2066a4f3d2670646167a4a5c3cd152d228e47d83cd121121d62ce84c490e709e416b85b890e30f34517403180622d1c1e78b4090df1234759486d9aba35c42b78d7880bb2b9c51d805d16cd0ab62d382ac832b4d240fa916b0329073627c81cc8b7f13c42df486b891e122c5de4867a47a1244246848913552196035806708bd218e58281a114f921162d284970ded20ee39a86051e0120d62488b6d10b9016e41a8a4d00b628e452188a308e6429c51f883b108a288c39987350e6e14d436986050c0e506425782ff09e24dba42ec49128e5211641a8a4d108a1234432483786fa0dfc01247a98d163bf202dc7a9106e120c4318a3f1d86016c29391a0906f292c41a8a4d106e11b45118a430a7e21742e78a3f0e4e181478088659daa28c241bc835149a292c51188371e62290c42e8a3e906b20d45214863a0aa28c42418a43079e121c51183db1d5e11dc451485d90c61cbc300885d0b9d218e244884490bb14fc51148598da61ad41e7943504b20eb41d4834f2191215e13882c6801b0df4006484988ea0efa41ac08b0bfa292c299883513ce49544a58849147e122c51183d110ab11d4429d46d095520d641a87e4909f16643c248499bde292c50587a9231a1eec4fd48459e36282a41dc3d1144520de24088a2906b11e4451482da56a4b92413d3a70b19208e03082c285a309fc1684821925a0f44481481fa26a28a22bcc53507a215e2409c1af03a2074c2dc480d83c619823fbc6bf21fd0e062a881e504ae17a43fb915f0df60e021dfc5a704e64c0c96a83be90171684138948e8e570794395480980d242ea402c53507a250ca2a1c5431e9903b60768a7e9007502c21046cb83da509231ec1410c790326064932e88a714d436983810a2d047e08f84530d9600d2400cecf1e351f9e2a983cf0fcd041628e852300f24a52005c0d92525001e25b8594800b06f40058623012e001400381048ffb0bb42fb47fb82c245240af46bb89f216e2206c6bb0cd2168407783ef239210323fbc1e50aa2095c9e0931a8fe3079c2aa82550a66434434087250fdb3fd42c094888fd30c047f6871084130214355865d04120e423f3c4a7270a15c23f2c53304aa3e0c2e747e3811e024400c90f28fc314cc8958a7e8fbf3d3c397867d0c0217342c08eca8fbb0f343c247db8bd2195c00747d78b3a46ba3e9c027005a0dcc29a83cd07251e363c6871a8b7f0acc2df41298252055ca18400d801a4dda3e8c00d25451f3e006949e8f97003497f47c9801a3c0a3e3c00d25f91f0600691e88f7f003482247bb801a4dea3dbc00d24291ece0068f6a8f63003497d47af801a485a3d6c00d258d1eae00692ca8f4f00347ce47a5801a45423d0c00d22751e7e00690428f3700347eb46f9801a1be23cac00d1d7d1e460068f6c869300347ba416d801a05b2012c00d004901b6006806c80570d24015478f98b2080c700478d9ec63d823c5c1b52182074c2df47878aba169424385e71dde2dea3c2c53f237505ce0989190805700ac0b9453b8a764d9a3bfc42715911dbe2cb876e8ed314c43b4453d8a7a4bc23a8c4730ea101be1e6806e8ef714e48ac428b8b360a2a3bac0bf28511dc629191b08ecb11c490243ef8b421d921bdc3ef24d1000e08d800283470d240d1403386f600ca1f9c3f327e118562ce86148edf17049f9476d8a8e4d123b4c54f1f451d96138910c840b166c96d40898a3a4f2a007c5370409002629a934e8007035407840018712000c30d808900020024007468382a2046c06a8433065e1a0a3b0c6010cfa09c48c4850d058d1d6e2d292d88ea31684893474d87d6115421047479876376c1c48dca82df05bc39f47458862329a3a0cd35074234e20b7c05300a205ba39fc0470082377464883a11bad1ce62528ddc8e17452c7a48a7e8de704c48c946bd9326262c23a89988cb300347f545c9826253448c8432f8c4a1a6404c8009065d0c7e298853316710c161828349063d167e1f58fe6887300342db85bb03be4262201c00d0ada0cec2779439291a06b47ba9043021e111a1ffc48d27bd0e160148027182d0e0e0988415232102962a986d30d6a0f34845406f86e6154c1d4405f80be2fd423b893680bf11d4240892c80bb2f640c3805d0cd23c3493e405d97b2167c8a78b2480b700342c992ff08c609e413e851d05c2178a02cc00d0b2652a49f88024809f04a4a184035823e041a019c1f901420202018c3d1079a2d52017c00d00da3f2c0ee85b8802700340218fe0801f00b41c483510d0d00360068439009e00cc01a800f0f6e1ecc00987c709a642b43a3878b1fe613e434087c90da6153c2e44013801a013c00787b70f66004c02c802f006601742cb826929123d2c38e878b1e1a3cfc0f082270a3a3b4c3e0846b00230f9c283400f801e) (ReplayFast.packedGroup 6 0x2c7a32ac51d0ca91fa652587e8869f08c445d429b99ca39d473f8d2d1cfa326c62a834f0535292e12a88ba8fd330b401887e9117520fe12a87e8846309547104121a70a15da04dc4f317e100e601c83d31bbe292c6d48dd3191a306c41f8d8f005204841a784d90135080610082310c31306e6ee8c8d074e374a01ec53323e6462a01cc03f007a00e464a476b8426098a016c029005a009c60d41c5a52e45e43b5400187f6134c0008c7f1b5233c40e246838d0632ac08e8cb699e731e44d14cb590e22802616d3c7079e503a31ecd49186a3734689863d1b95290e01e803b1a1128c661680bb016e30da410cce124523c8225dce591a620aac70941bd838e06f46c540bd89763fe203bc0bd00ee20848b1493984aa24e24fdc56907860d141bb8340817300ec05c43d387a632fa41fc83f148521ce1668594907f02ec43947a593f6066c3b5c4bd0b290f4e65a856f198d0c3e187833c838b373c41f8d16817300fc01e8d22800300046788dad038a35f2000c3c91b9e000402483d3017100061e48dcf0ed631fc34187a5107e00021ebca31174500060008d12817330a46c080b900010f4e05c83d707a630fc61a84c1174533c60e181cb1b0d33be8aa81d527a24a5a66ac045039e01b2304c1b919421822661cd27071234a2415c3d1079e20aa5c4c8bb07a20f3c5c390a5171132f663c87808d07048408d8d0c8c131a0c304435599aa391471c8e1b06aa34a251fc041147d30ae0578c2b008201b2650c04500d90d560e5835498ff32fc6e78cb71956305c6638cbd023a31fa34dcdaf1ba21a6c6aa8de102421b2a64bcfc70bfd324e15582bc98ff072c0004c6383aa076c1544c2d985a02e46ce434986923c4a615cc63185531e61e883cf1339318e05c80b5182530ae61b80b119192c1e6aa8c930296348224eccbf18ea330c662849d1959290e8a29141192d0da62a8941914862c1a19fc36906120c8c27c833e9843406c2cb914693bf095c12a89de929709544ee49178ace4d6245dca8512962a2a439c0b31919208692a80a88fb700fca6647a5984230d41aac355107d1e3e0618cae8eeb04ac08a47738b7a117422a81148c7b03640a6863c8ed7331c41f8d1e8ebb152494a82268ea71c0c88f917a8d0f00b4343473d817e05c2365c3511fb91ab614b85c88c4f0e8493c862703451a7e0ad90da85330a642ca469b807e00f46c641c18d3607040e481bd1c1d070634d8e050382387234dc1bf0396071c70546838382072c6c546099b2606fc6d6457f82561f420fec1fd00490e46041839089bf15949ac87a48467402465c400584660012266c08b111112fe25f8ef518f112fe63f8d0502a23542144cc2b182e30846178c2902360aac0df828909bd10d678b902c88132f045aa8a9727d22c6a1e2c15922410b5e204838d028623da14dc3a70d0506460c8829b18de0e1c631429b87120e2c74c40818bfa020421a41919d2a31ac1c68eb081030b5c09985fd010217cc28c85230a42158c2ef819102e245d403280630b6e065c20884be810305ac16b829b05ae04cc0b880510bfa17cc29180c50b6e0f142928081233a424c3c5836920c2133428c85df250a06040b644c78ca60e8c1cf8ca0853717f4775919d02660d9c20c8bf90bee40b42f990930eea055c0318051018a1464292852309c60b0c86085df0102111c147829b03021e7a16bc5fd05ae10d682785dc87ab1e3c71642d78bfa16ec83285f30a46120c0cbced317f10646267813309aa0a6c91a41018ad24772026c3290c2d003e0c8860903061d3c34d86ad0e6a181439886c70ce61ccc36986f10dce18242a881910b22164c14881830e9e09e413685a726c21b2c16b8f2b032e16f4035806703721124007873d00b6228429881011136487402688a4820312341e784ac809b13cc26d9419239a131426388750d3e0f5c1ea857f009a122408084348d971ab4304873303220a543a78593256e11b42a886cb113222841e88c2506e61d2e772889a8d97060c00746ad832218240c1874f25ca1a6e2a8889703ca1f6a0c8c1910e961eca0c8c609032649ac23685910b260a4413c827b25ca1ccc39a86e70da618140c889270ed623f429a91cd07a213c49c085bd11761124a01890b06924ffa0c8c1830c1249ac23681910a9216442c9829104f209ec34d875311f61ab427884f30b7a23fc224940311ea1e942b286cb09d51ab63a98531098a4c94a1a90cf0d5a23d234dc60903060a542a4827904f613248f38531122a1d748e683d1011213cc9c089170ac222d2304c60911c61a6c374c5fd25ad1ab63d693fe8d3718240c1874f04da225c0f2943c8c1316442c98291052a060c3a786090d3617f478e88728d37003c4544609852a060c13c827b24d64b5c0c9846d0bfa1dcc49885311206208424180891236132418d86e90d361ab437f8009270224449ff88be801f07947f98609001d1d3e13b874f0f65338e0b58ccf85ea371a665c2571f0506ee0d08495065a06ea657c36507c932466f6813f1991322e0f2854129220b1a642c3731849216612d885898bf095c4f04c4f943a112c50f4c258a6a1b4c355838f285e15c232cc133019a196260ec1ed180312dc2a3852c8ac3159c873423da1aa3dea0ddc0950ac23e9c11e86750a2a06ea341c0b10d05090606c8357023d082e26692c922fd))) (q (q (ReplayFast.packedGroup 6 0x14cc29a8900869f131c4ef40b9802a0a6c4fd80ab00021ecc8fb83f707f210149e180151e2e40b40008eeb07b617dc1a7815b017206d62da8130817300048498eeb0686413400a8865036a02e40168f17205a0f6c34d81bd837a326a4fdc0ab05b6005424282128eeb0d9c84a80bd08091a0e8c78c7108bd06f634181bd199113366ba8d01027a31ba055c0011dd60f6c00a8f17209a084c24280810eea430c0558b07050a326c266477580023bac1ed801504261214040904d0bee0bb43ba869a8fd33fbc89b477587b61fa4a5842138002084c2f94015800217cc2918015239d1b2e1c5838718691ade3d582a68d3732ac6f0463d80c60b0a304c13f1a8915be2b78e94837b37446208da51aaa06f436545918d363102294cc911aa912f609e8c58800b390400280b3194512ee12a849d856a4b7222dd229050205fc125424384863cf216bc2d71bb500160028e4083af075c83f4435989631cc2b78c6a882b3364681856f19f50b5e16b8cbe88230864994440f8b2a103c2dc42d384aa4ae2106c3db2186376c65f8d4b05a604fc10640c1850a32ac1e99163097d00be060802e87a73a846f642d39a2e32340a58d4a852b33e4633813d1add04c67918da481370a5483f4001813617f424293510001026ea52800181360a6c000813105a5001669b8e631c2a328c08e800485a7464407c826b897a149c054c01902d900e62fe8d2305c9000604d85fd090a0b4c000809b1e2e219413585fd0b6616bc950902d012212ec1e982e51f020bb405480ab068606d401c42d38002026c2fe85fb0a4a3c5c950902d01220b4c17283d3890a34121aac2771f1d0d3e3ba815e83fb074c12380d0838313bc973817d1e4106c616782d103f9026e000809b011e01ec8c185af0002026c047801d25164e2c00c801b0122018c994912322360f6c2fe845d0b6604540af84bf050a36d41728f81036200e60e080388137026c20a841b08c905961ed8db481370d3c1ed85fd0b5e05948e78411083211ac1be91f70a3a14ac293928b196e133c64a809b046633fa04dc3db205a02fc0b5805124aa0bb43d9809a82cb17ec2918015000217ec2b58263069e0f6c2d78165097636d20b2c5fb0a42117481680bf02d63adc0b2434f8bfa16cc2d7800105ca0b9c7c0827704c60d3c17690c302d60d5420891f686ab0f6c51883fb246e12ec61f918506aa09547cd434f8bfa000417382e504ee17ec290902485af04fc6a5422b8f560a8a01bc21d18010006000803704563c5c93882d7069e3c5c2f88ea51a250d3e000803704563c5c938843500ee0d3c5fe8db5192a12fc142434f82be2ff464a42d790ca17ec7e3856b1e8210d41a78dbe8537015c029845e845708ac0008289a46e05ca142cc7919e60f344d6422b80023c5c938822a800b0aac002422b800200dc2fe8f17205a121466f935119fd087e2b5826919e100de01b872d00021484142421d86ce4c82109c52308cd02a683a8b87271500de0008f17006e40b4109856b0be2158c2b4924102c605cc8619241000221940da80011e2e40b40b1882f0b5e16cc10c92a1043a13dc2fe84850151084e0008f17198e00da054c3d3041900de64a80370be2000478b856b0ad217f48168161015620bc1068173015108364418885110e222440d888e81531214811403780023c5c938800110ca17f42d98f1702e600dc24280a9043608341348f8104563dfc15240a9890a195423340378bf600dc10f8213041e0de40008f17205a28c40b985fd090a32542d781ff0bca02a425d903f093a18f46ed82d7186d071610d900a806f00042d7836727120c8427b830b041d0056208846a8003473c0008411083216bc9138037002a11ac8fb851d0a5601ec3d99239011a018c0e24037a39e000420885fd002a349c3d991f68003473c20880011e4241d42d7845d19c205f401b8cd5039e097c0d74037806e473c20880011e4216bc670817d0832489c2b194af04461ecc90d4037a39e00042088f210bfa52bc3d98d268003473c20d8001051216bc2d982a304f61dcc01b845d08b6318c51f921324be27ec15187b302be12fc39d8cbd19350a268e78001082210642d7803719de4d0c235409b853622ec5c48bab185a14a401892ef214a026a01bd1cf0002104467a846a8003473c0ff8d290426176422e85b30836104469382a50b223adc20d85b3054a33f492f845d08b616bc90984190f660154020803700a209a4615822f0d0600b46e786090002408414484bf0d6d34a68e784112986473c6948411277619542354d29a39e17642088d2785c6348ea61887321dd347e2e4829709cd07760ee8a3e9a27502404648b191620f4445c4c3fa3fa30fc2b78c9a9a1b465ca314d0991020f444444d0599be33fe6558db4897732ac8fe856f187d0f4e8fe83d319fe15bc25d4cff930a13cc4c14cfd839e06ca5d1c3ed25625052356c6ad20b12e1e670833d004606ba294cb87177e2e1c1e68ba28a37146c294822899eb14748634cf18a324f6266fcc3119be32e2663c221265d0f4e1e98d53027e37aa65bd075061d32ae45183d1079e23d261fccc7187e04f46a94c9b993632fa1a1c3610685083e10790b09937352c09e8c36992b04ac75b44e782624162054c5f102be0bbc05481f320950c3e670938b061e139a4ebc25704aa275a63fcb35079e) (ReplayFast.packedGroup 6 0x124c4844c7990ce2f944e58495178921c64388a2098ef30c40a08d4497fb4ab45fe4c7387da4f12637c5a518db169c46c4c6986f20f6a631c56d1839318623c8473154931761f6842098b72b9c2258aec86d313cc1b44c418a3e092a61fc5a50b4e2c9a3f1c7910fc5308e46592f511b51f8e5d58c23256e50ac8c385e30a3a11a41fc92690e720a043f180f910123ae430e8d9904ae288239cc8ed125a23ec1c088a087bb0f7439c4c3d84e24e7261bc293204930d61e8846f170130ae4c789950636262a33bc677094d308e2ff8dbc8e5714cc2a8872a984311dc5cf4a43948637b2609c5410e5530162408b4697fb4edc5ea4bc980be2ea2407c67d0c02322a39ccde31bd2128c6ed43dd901e1ce2034c06907b92eae3d48db8971307bc0124b87839218423d4c7a91b75290e6f384a51bc11ce639c8de4901f127c2508dd890030634a4247c198e2417a3d4c49f1b6d1dd65ac83cb16991dae17487c08ebb446c9d9470f99d6359c09e8c5a8de72ea40428a488d97331461e813d1aa11aee5fa853917dd02de6d080b718751ab63b087a88d37149c76946418082011c1a245918bfa17d2280c2e904c5135615993e888b711e486644598a7e11d41e58852888f169c4c0443b877e2602208c59b15c90f4e7f98b36870b4e5c5a341d3856a20020cbcedf223100b691b802c805f1214761402d88aa0e140e9802d242600bc22c86ad08224f2432083d2805f00b41c285d9005e16e40ed8c12805f115c1c285d90bb600b48d0802f209a424c2fb876b04c63e9416682df0eea1352017c38523424e3c016845908ae1764909802f0f66371c166819705c100be8d0938f0f664e3c016845908ae0e142ec802f2426058c8d082cd08760b82017c041005d0f4e0c881a707a623ea21dc25d05e50e1622a93e486df21cc171409b8136203c1e78b8a843b08dc5e441fd8a663d6c8db41d3a4be00b20dec533257e46da0cbc25d05ed05f62a8854f13a504c60a78c88805b3cc45c3802d026230149668bfe826300b4919937902e22ffa016c1310b5e1154016409b87a2203a016c02d02d605f4098802d026a3cc41b784850bb605c48ba819707e21c5c8d0821d088e1354087809a82fb04c401681350b6a0dbc35d84fd27ca05c4028819707e24ff4295800d06fe1f3c8bc86ca81a333b462e813d1ad500b609880d10eba00b4087843b008616bc2ca8ea502c63b4c7e987b30a46116a068c75d005a04c42d780d102b6371a068cf31005a49941c2875d021e10f421d8043026216d42d7845908aa0dbc0b1817d07b603440e9806d037214048ec8591199105f6775817d0b29026e0ec81bd21fa026a0ded3bb250d00b63ae934b0d363cc422a81310de61d742da85af08b20dbc8078bfd19363b5452581610e1e07f40168a4303791a6e3ae81310b5e2ff476a869a8ebb1164a1881310b5e2eac76a82130eb921b609e886c826304c45c4845907e205c4031840e982f05240b54c15811a01ec7694131971204c4938806318270fc42074bfda4e2030c0af4bab9daa0f6a5c4cf31170f1764a504b0784aa08da0dbd0c1036d14e629c8c2090d7124443543818a6a0e02526c533286903d608d80f480070314001410186ee0402105c1d904150c861b28320947f4e3c3dd43f386ee0fca518c535238120de2aa90d08ba3166c2e8480f978a0f345d447ad91d223b423888f08ebb0a146f04655868a19541e180470f591d5e12a8e4082fb0b340be940c88b70b3422d940c8e8f292c66b470fa12a45ac2234343852a0e8c1a146cb8eba0b8232ac34524ba4002329cc13028631d22b7ce9b0ade38ea005c073001518b6316865528f919068349388870f0e1c7578c6d07123a5a31fcf511eae0ff2316c655044e14941de461d8c3a1d1a1c6cea50c110e1e1c68c61070e31a21c6c38b071a3a4a30ec6cb149918266f48d51028230f212fc25504ae278a12ec25f04ba01b20bec56d25a60d240be824a850332e43048db8844b37a46a8813f1989003e154800f054506de8bb81b704f20a820bfd287050205fc11244d1906e3b82263c757098e308c0a18cac898f050409f8c16869f46a42bb434398ee305409e8c82843f353c68d814d1bd1084e6aa8d21029a37c2055c0ab1bd9030688a8dec815731041c68dd0815346749d140039f561922000c003000217cc29086f30425000e001812b008600042f981150a46007c0544003800217cc29185190006030405584110bbe0836242813b87da11aa055c0011dd60f6c0008eeb000601dc09d9093068641340558b07041a255c12a8da4841b131c6f040c1800217cc28c85dd0a463bac0018077027602ac77080c1041904ee00180c5026a02ac0b340f1898e203c32940b9816a02ec64c40ab8002000c775807702be46540014037806e489a024c74905c5005638782e2800702ac00085f30172000c9e1852504ee0b52001c0011dd60f6c0008a310b6a413410f8263026200042f985190a4200540558a3109a2413410f8263029216d405c85f7192a0a0c8498eeb06864a0c1e28435082a21b406b813d00e2098c09d863f0c8218b430e800301e201249488cc3069e34b2268c5b506ce42549c4829109a1087e00085f3015602e451882bf002a3c5c10f4a31800202e42f980ab0546148c7824683a6ba15d205cc0150002413434180b893f7)) (q (ReplayFast.packedGroup 6 0xa6e9728c53222108c61188be516560f5403d829a87a72134383429b975214d414d8a490de6079412b82070cae3c341e9429b97ae2ea423e83e9246e152414d82df166e16b41f781ed122e4d243b68bc501362fbc43683730b3a477a1f7cb3704e6171455b82f31fea095417d8c070cfe08dc159870d17e616748eb8bee853715245eb8ba908fa0fa491b8af30b4203bc20385bb0b6e103415984f10d420fbc7fe866d156e1b9c0f68f5526922fbc5e284f90535101e5798549175214d491b935306d22adc0f6934907b6026c67285d919f10da6970937325dd08c659583d50462101c5cc8535070228f4396854903da4d245db83cd08560b7c48b876d17c20da45ef442b979a2ba41388c3f164e444c289440784622cac1ea8407157a0fa42d285511ea21ccc39787370cfa181c99e8a09144209cc79f847d0a1e078428a859d00b612dc2a28c25269221c2203c5a504622cac1ea872d0a9207b49a48551085649ac16f876d08da3d3c39983d7922e1bc435585a5080e0fa455883d7079a52cc29d8bea87af0f5c38d8ba4922f49ac2b0891708c20032558cb1b177e09cc2ce850e880f2e3c5d884070926196e2b380a48857152439681ed269215442d28f4f08561ccc398872f0ace15843398771033e196c56a8adf0926029232dc4051fe22c8a052c535014910ae2a885a51e9e1cbc2158405080d10ae5778ad5278e52cc56f4407971e2ec45e983cd296510161f48404846315441188aa903ce479459342318b4a15442e28b2b07aa08c454f8a8b14d20fa41c082730cb647944f2948f14ae07842ce82df0eda2ac2118c2f3165601ec1188263272a38cc55e8e35085610bc7188d2522d64884717840719a52af65c78381146d08c6179855107aa2af416f85a50aa23d3c399866704aa08c489b91991df52af60f385a50986479455e4c3389e24202602c00d08c52cae8e883d48f1b159c81280df245213ba32dc2730b42444432d86688d772a7c9268b228ccb2af452b93e915dd0f5603d83d517ca1aec5bc8bf5166e46345798bf304e619945e491b70e4a1ca43788607294a4cf45e28a490e3613c486c886c8d772fd45bc92370bfe2cdc13985ad231a2bcc61e85bb0b6e2fbc27884b10b2e1aec39c8507062e2f5c1f38c3708450f561ea8b6916ee15442d28f4f0e5e180460291b687ab0f545f185a51ea21cbc33e8c3319122fc45f185a51ea21cdc303872f0cfa2cd499e8f3f148e14543c68b2b17851e362a8878d17ee320c9368af098670f545f185a51ea21cbc33e873319122cd479f850d28423a8c6194c89956a403459a43d587aa1cbc3008841236d320e27884f3284530f627c94b89867159c5e180a5174d19965fa8bd7296e199439190ea908311b464447398b8216641f490cb0b1910462cc84108c2b16642cb8bd08bf31214232457f960629ec5638fb9076115be64b85f888bf2cd45f88237156910162d08c3c85371c6c5f94197832e1c42135c4c70bb208ca134cb2704aa49b2125cbc31f322e9a0dad18b236e120456a4173a48a17b209bcab515522adc54b93e7237103fe3428729236d01ee000807a81a330cc6a3408d85c60b9413c818d054901ee04680d1089201ec496891d0b4a092c78b8865122a09a41f48ef701fe15fc1f08c831eee1bda03dc08d01a201ec14d8f1710ca09a477b812b04d501ee04680d123a2473c03d85ff08363ce2046c24b1e2e03444209237011a245493888fb0a6a05cc0da81370b6a117c1b3856f20ce4efa0dac92d123a16946f88c83269a3d442dc88b90e6613c4a4041738b6616bc0b9892d123a169448a83e90b863c5c14d844924e223ec0da83f7080a419c493861526a2119c6418cb7070d185623685d90c2a003c3e488cb04e223b20dac46508d61f3c2ec8cb719ea1ce2046c24b02e62104068824b1e2e21940469271036a419422f812b02be2ffe7528f38811b48dc0b9808d098e32dc233408d8baa17642d785b302e608cc048808d196e4cbc00e801b08d64b3c202859305464a5a420c24b108217fc12580d1090a14a45ff838308c92106496891d122a24ac2a885a50a6611762cc91ee849747442ff80d11b7a52942ff80d107b6210409d852707da1174125800d06dd21060208840881f16e415f840e882b5294641407b818e01ea1eacf5125ca1694593424b87da530c75b816080f7023403d813a81a303448168f1700a21e9c0d9c3ed23ea04ea068d213000240b478b805100c6465496680d102b20bcc20a85af26f252941f6813b23a24094295852306fa0034125928b05c606cc8438cf522f20f5220ad02d1e2e4654966841488334c0c15a8d94882b529409d91cf23a21474291837d083610642ff928b099e13a420a8ffa87ab3a041ea887081a340b406894a51e2d03460008cbd205a3c5c8ca8e911906473c20d80d0997b40b478b91d10bfd210602380f1108109ae75b826b02293136241942a90db52f45f94435989a336c09e8d5e882b10544368434996f1474291932e992b35140a68d0e990f10bc2158d14988732546a34c19990e053c6a2451b9b42127c6d142998a360a64111463da97e202431e83e48b0b30642c28c429947328c6f34c9f993e35a40a58d32994737c42518de0992b0534688400b8016483c93a4c9187a2313a641cc83125932363d982a29913473c5fe4c83923a) (ReplayFast.packedGroup 6 0x2d0c50e853d17211c3667c86431bb51bce73c8eac8ddb11dc2398b8c8daf0f3c1e88b84832f2e5c0cb8a868d770f3c5c046a18892421462e9079244a3a742188d368cef11cc22586768ab31bc435a832d0ab20ea41d7837524ed06f612981bc8cef19dc3a8468398d61764633466588e611dc568465788e611dc5cb45a181de168436b461583e23b9416e8ec48c072f1c5718b8b1466180c5da45ef9b56350c0a08c2e8ba3278c53392f514a916fe91f8f371e8915fe0d0826f056a4c422bad111167d14868888b2e8a1f283c538937d162d09362b3824c8a030e0451644fd946a0e045c644fb94560e045c144b78b4a12dc7b044d58a8a13e483d44b7880a1cba22fc3cd184911769ae938088574a641a243358aca0cd427d84e8884b13f40d4921c835706ac27e84ea85a7079c1694415a64e282a206c273218a3f3c15844098aca0ec21ecd29f215a0074011830b02d90e4e18b838589e2489a118c6d30cce079c12a938125d20e7495c413783263642097c72f0c0246e207bc5990b2e2d82054c0f700f602a4097874911d904be8e588db025e24a47e382ef160e22e2097c569272204bc45c40a981ee1d2403d80a911da03dc03d8909123a24a492a88b92892236a054c07b11da03dc2b180a905de22e409790930bfa03da097c7f1125502a60d280f680f703dc3a480f7025e472c118812f01ee01ec0548b6917c22c9c2fe92550b76135455440a981ee08c4097807b0bfa49543c585b71f7a17cc2dd83db09e2148415986b9081202a41d88b0314f615fc01881a104aa4b5c1318e08815317f42f982b30a42020409b86bb0b521c6c37684050cca4b5c160939504c63adc054900e826f04dc5598b33174a403412a8535079a1a0a1b4c6ff264908c6097842501ed05761ce8574825f03dc3a480f700f604bc92a823116ee2ad40ae82550a62117c98e8bec846349541ec8385072608c41b486850e5216341f7cb0717a50f665af8a7b0b3211fc2aa82552912454c1ebc72909e2181c102439394d22aa49f08a9e870b14cc98e86150b961c74786836914d22aa49cd8a9e86d34034118cb2308fe1f92102d36d05f904be07b812f174e14d40aecb3516ee495455a825503ce403422f86810ac620da097c12f040a20740ae420581ee04bc29983ed24aa08c410286850e52173c23684811dc220cc006423184da06ca102cff50f8a05763d981b2825f01ec09780f6826f15542a78ab2825f210492a812f15e21f9452b412fa4aa04bc55a918d14d104be0978b77200a2c0a097c369040a14d45d340f7826e057409782db04ee03dc3b387ae82bb03dc097892d026e05740edcc23114105763b38268826f03dc09b88ed01ee24b448e812f0b4a3d4439b860702ba4cf4450415d8b4a3d44397867d0e661b4c2a8872d0a9249aca2782df08da23ec46d853523ca40340f088b9236a4d241eb413781ee23b44658271125a04bc48e85a500f605247a891e109864b5439786a50cfa101493e8857122a145482a8483082a242484288fb11460c5c2f78619072504be07b892b0a6624b403d8137025e09dc48e85a5262e4cc42ff88b9272a0fbc450413781ee23b4495892d123a16942a888410fbd04be07b892b119603dc46d80f70b364fd449640f7826e08c403d8ba90a6a48dc0ae838514921bcc12b812f15e603dc7de8bd708fa4ed459b8545222219b4355865d1eba4df41038bc5156e07849a4412f84ee0b6c98b835504c6311207bcb371492095c3798ba910d22bcc15a83d908da11f49a8879101ee2f5c04d83db188e314462e81db025d0f6652482570de621a41ec44079d6a1c147ae43d9864e1f24a5a850101ee31221c2c86904d30b743e4415d97522fd45e49421178a026c1ed83730bfe05745248f5d0d561c948db415d97ea14d49988af3166e414c6b882b504de1c942e886ab027a0e5209bc231026e09a40ae429b816a0f648a1426985b64c2c9989395187e3bc47a8415d82ba08c409b8ae9070a154416e935f04d22aa20aec2310b4a04dc0ae829b07ab0ba4193429b846204dc2a8807b272a3d44399865d0da64f6c14d83fd0aee4d4477284f10792164c3208ca90f5d0a6e9ed8551272a15dc9e3887111764bd49be8b1082bb16942e182dd03e23134894935f05aa09b42c98f511dca1ccc39886d302ba0fa414d8ad514ae3e6456f429b8b4203bc5fd870c82bb2a7c5c78f99176104de09b815d17c62f342cc847f07aa17320aec07b046204dc0ae93310b4a09dc98b85ff272a0a6c5238ab50a6e0fbe39085bf0c7d0a6e2a8853308ba2a7c0daceff146d057609b8c3f02ba2cd4578829b17a905762a88411275104de118815d026e06d21eac71d1d9a4b94593413784ee4c5ca5285ff04c64e541ed81371c8e4f5477f8870870b28f497a8b26836b057411894a5187e0b9c0da935f026d0c9e90c87b684973a0c697842f1d110576118807b294a4cc42ff8c3f036a04dc9af82e90b7616dc0ef812f246a40ac0998bff02b906d691f87330e5e1b4c30081b5049508c61188b7916d2169403d8327142e095c29b8b0308024dcc31f432784622de41ea8b2b16d21cb42a483ef05be2d1c19381ed122e4d241d88b55006252ca193cb7916064b9439986d3168e14d45af8a7b05e609549928e2109e2463c86c8327070a39b21f7c23116f22cac5af8ac71606))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c36b8db5095e112492a8195297616f42788a4c832b2e143c28a94828f0654242859b0b821d241ed9255028e302c60484af204a09b473e842926e1051e0a38030832b1d241ed8e7b006249540a3c7111509017602e80a9028e06545768af915b65084571848708b106560a3805d015206545f48479219a1ca43038efd165d117e1ed8e80832b0174054845f090e065423c81472842433439486071dfa2c8222fc0a9032a11e486687230d7e1d440a3845f294a4634592445f88f243343938605013612aa0cac14700ba02a40ca8487179652940a3805d01522f743a886c50cde15d20cac14700ba02a45d68477032a2f741f68ee517960f2c25586e10c0e3bf459f414788be01740549421028e12342448adc828f0174054942108be051c5758ad308b22b720a3d421028e135623c87e0828f2b640a38ae088bf0174054942108be123424484d109a9117e02e80a92842074c22f8b0f16321164596445f83a6117ca1084fd09561f8463f44fd8daa3b3453f44d5a06a2c642cd909c89a311e4610445f88f211dc58a414788ee051a02ec05d00f507ee2d581fa852b0144a6541fb8ab615fa0a3c83b1ec104861e8812080bb01740a381fb174214d41e8829505d21a4c557429590c21eda0fdc14700ba07ec569853507a20c9c174869314a907ee2a8814700ba07ec14a848d064e4744174845f04be17449368b0f0cc2281a22fc2dd0c2a1b5c30142958aa24bac2ac913283f711b423b847328aa4d445c28a1f091a4bd4975845e828f01740a381fb15b614d41e8829505d21a4c52e4295828e1fac3db41fb80ba051c0fd829509a21d4433b86c10d8a0f2404d865d0cde18549a691110a1d13465cb853507a20c9c1748693154d0a5602e814703f648dc82a848307b65154639809b1bb60a54261c12d20b107ee236847728aa4d44514809b1716095c29b85530aee2c5c38382b52005051e244855114fe1ccc39a86d30c0a07ec2618147095212ac2258c2d20aa2b42261c46d08ee51549a889f3185a3ec20fdca7f0e6a181439886bf0912074c975875108be051c25581fb079241549a68a8683f7168445d848303f5117e236847714c207eea6982e903f61fd42688b0c80bb01742618aed16e22e8441f8aaf08be0de49a683e127fe0d7c170869509fa290222fcbbd23a22bb45d08477179e117c336852088bf154c1b986ab08be3f145f344c380ba130c5628ad30aa211dc1c0853507a244cc34989f7091a29542a4872d03da4d2456e44c380ba13545a2853507a21a4c53c853d16a61234261453d86f24ffc1708379168a4d341f093ff06be1a5450a84fd89c23b2226ac05d09aa47442a8883f0ab244cc246853d0cbe190c1bc84fd01de11ac2c7935319f61914664464387b62ebc6f080ef0c8633ea32fc5d90c060de427e80ef08d6163c9a98ce51972191640492d089fb13f49ff8a9c8c070f6c5d78db501de190c672455987921b5c1e8934d151114f62a8853d091a4d441ed86d7175e03bc386453da2664d4436b44d580ba11dc3769055170a12340e98b0e8987074c5804015890600542f0419788ee051a02ec19700ba1cb42a484c315b611dc29a83d10c8a2b9c62d84af0db61b6435a86d30d7e4e047608a5d15ea07b49a484d515c61c5457b44c38e5a156429e905507b630b42614559891216940a4846d08ee19943ec87d520aa15449758a7f159e30b452887330e6e4acc3038449089a113c180908518ba096c12c90790f1a182c56b861f0ab1048609084aa84130ad499d419588e606520cbc05d032e08245a783d108ee191433b8b668413065c02e82090c8a197c1bc860327fe20fc1e88677154d197e04d883f0cbe121c5da86778ea2112c99a465f813606542558b97176a2a9c36d853506e6154c35a86d3286a0ea438a84f1065242045ed4645a0aa0f6c04d84c38906415439686a10de6376c8ca84e70529082623b865720aa026c5c584870aa62c5c2d682b505fe1a3c346868b0d221ad4339867d0c0a43ec79f84ad086214541d4419780ba12240e981970412065426181471685130e82a848307b600c4757420988ee2bea0cbc48903a6169413884c325aa478440586f70d121b54397830105fe19f415d82c720b6144428a8645095608241e885a1284e065a2d0c3d1079e1682104c4890b4a052482a8147041119162d284890dee1cbc33e905b04e20b1c28a851123c21a2417f82bb06024b5426181d3029211b423b935104131bdc39987f30fde2164585405d80ba082482a86650a7a2b3462d89fd15b60f4412b81e50cbd14f6853814715a106563a8844b0fed051e2448b6d14fd017610482e120aa13ec29e860300ba1d4422580ef0d8a1afc32286d9028e207c257405da46e415402e8b670a8a20fc553819507c1180e27d8b4f172e20fc3a8844b15221afc9a686d928f514f62448dbb2246190c62b8ce7027a358a27dc46d26a10826104853d09f62b0c57189f507022b3a29ec2e1189a199227dc4fb13fa101c56d44fb890e3d8439a8605185a12aa104c2e1189a14f439085a109f612245da860316b628cc3a8809b0a8a079410486c089f713ec5da809b0ced13ee39090a709f62d422d0cb830b422e2a390c47708e62e0a29ec4870a7a0f3c32b8677172e101c51d453d890e3d8439987310e6a197435f86050ea251742368477256e) (ReplayFast.packedGroup 6 0x11b4268926b267a287a015c8f910622134024885d143e00ac5a282d90f9100ae0158b9890bb217c9728b0e909b2e644d0884d143e217c42e484d973205ac426802b168921365cc89a1092236ec16c8b0f03a62b4a3f6cca51b8d02b60568b9f173223e42e384d10fc902b62fe80ac8d8719f430087ec815b022c5cc407f8bfa43f203ec07d00fe02b2334c71d1e1a4034544925513424dd447c402b961e00ac3618a1e8057169c13992d526061c740158b9f235623e2015d3030d1200ac9358efd15a500ae236802b09062e32015c6c3143e00ac56993030cd2444447c402b85060efc5cf83fb0b4e09cc0ff82df25ca1ccc39787370dce1bc433e8607201a2a2418082ff25aa07b448b825b05721db45ce802b173520ee45c90cf107622f4426871d234d2136457823b117e22e47668f0d2386161a41dc8ad115e08ec45f92e50e5e19f47f988931076213445b886903a622aa434c23b117e22e4a27926b116a11b44588b8090b305ac329484d87e220ec11d8f9b05e622c47468c6908d520ee11d88bf238622e23a1c297244908ee426823b116e22bc45688b9219e1d0c2fe88bd0a0e0fa445a81b32842198445883db1166121c73e423b847620ec45c8f9b109a17f47698a3f27ca31a4171845528b6055c0a3484d811622e2420d18f1a7d20ee43c88b91f360bc40b58fc71166123c6e2483386021a2c344867d1d9a161a20bc593082e0a8a414c4790dd51fae0a487eb0449208e6659090904307cc5c443a1998a31d40a78cac865f02d41d0832e903f488c1a285652141207627c854720f506f62aa81bc80ff01fc296480b84ae252a400c25518bd1fde3548f388e0b14d4382414584e203bc0a247f58e5a0be2382c0850a861c141ca47f398624ca46cc47ef84aa2a6a3f5d307097d1f7e1b986ab23a91f662dd828f294d077e18d89be802720a481981df0025180e91b86028faf48dc88347d5a46e4162207d237081d1b2691b86c88f8b48dca3747afa46e20023d0d2371a3d0dbe91b836e8f1b48dc99741c5a46e0712354d2370d511e2e91b8eb6841f48dc10744e7a46e139a3a8d23710e505d691b8174819348dc0644129a46e04a2027d237009d1cb691b90a8870748dc1c145c9a46e1722386d23728611c1e91b8f2c8de748dc96246eda46e4d2235cd2370d711b8691b90a280f348dc03c43b5a46e0ed2148d23705211b6691b9190887f48dc21f46c5a46e482a071d23701c51b0691b91688d4348dc75d40dfa46e037a296d2370a591a6e29994188cbf4b94500458ba1b6143a21bc8e7077e235a015cf6509e61f5c380802b10e90f6663785e686fb179c7d685a51241044e752865e81230f649e7401d803a008c1be816c811f162c21b40619d4a023c04884bf00320184089465f8cbe20ba07ed25901fa03ec030801907f23b9405384be8d2f0de49b146919ea2524c636468da43a248233bd2e512f519be6218dc48cdb3d649a3442b86f23b941e1831d07ee149421541319b8a04c46a34355a6620d5202cc3791f2209f402c46659e9e3dcc2d388de8cc31e9c3d982e288570b0c215465f822e4d5408c4013802640ca2dfc55f0b7d194e2488dc48c870384982460d823a183230ac5551e7516a62458f7c8357159c0d544df859e137a21bc5a9086d18360df8c928b2b01240b543058c1a1a5c18245598912123441e405780ae01441f24527a23e03d2261c4c308ee11e44d244c3934612044e444b98ca6323a063c0c71bc50b0e25c83792239099e0168000818f35340a08c388093099ca5d80488027516c414859f06c6004a024c2c3018e130c02442c38092099c06385b703be0b0c89f450fa4ce0cfc2cf44e3821a48d2133c267018e012421a851d1da5130e0168dbc886b10d42ef4267818e012481982668407080c7234435805a16ea101ce3d193238ec3138d5c82ff4894a2d810a828f36dc2718dba8197128c66040c780923cc402483f1028e031c0bf85ff090614f413580cb242651e40b8417f80923b4c2938ed507b6031c0a3817f0bfe48c42ec84c319ea529c83f94bb0ab2143c21a8c2d04060ad465a417f818e051c2ff84830a7a09aa063c049018e031460a40c79d4a01249c7869b02fe00b48d087c91da6057c28e8cb72876043c063417f80924e3c34d83f1028e110c0878ed30a3a14ac1bf943b296a48e43e492870b29031e063817e8c070844110852c8ba300943cf8b748b43111402387a08b1f0e8c8a142c3821a0b0a2c2cc771b7115fe2518d9e8aeb030c8d945599ac2339409e8c54840716141018ccc8a7b492c07e912f248e4d4a082c72d020914861e58db4828f012476a85fd028d042e07e80fb225e042a0a3c14704cd138e2518db484cf4f94024414780920faca2d859f021e489402e92670ac6099c19f882080bb499c271859e8093012402e808b015104160f8854919e233d4296404980ba17f402e8049020904ee1ed8c2d1b6904160a3942107b630b46058db51ac2130c672813f027a39ec62a8485020a04ea031c0631045143e6688c45027a35620a3c07b00ba022c02e85fd028d13f66ed85d91b69051e054805d28421d24171925509fa11e40a344fd89fa2dbc41f8aac89fb0f6c27e8e7d090e06545ac44fd8eea0f3c0cac83f1535051e02e874905c6508405483db219a166c39287230e3a1c9c3698f0d0c0a)) (q (ReplayFast.packedGroup 6 0x33648bd8caf28ad090621784a304810e2e9a8865e823b01cc695811d0292041c2198e52871348c46d240d7a48619ea05cc283009101ce093816b02e202e466c8d5d01ae394c06280cd0cf601cc723429b824e498205cc0b90e8638b205ccd5d01b6049c05c8e511aee192420e8e4d21b638ec0a481551ca60d4c64c8171298e03147238c4b07460e24251829a8173357406d8127215e48840b894c70292055421f8e53018a391c64c8e3d01e2312c250838b06960a6a039c14902aa326405c807307460266a6480988f7f072c3ed479982864424953458f8172163a3a0c74118f91e3e23990a68e2700b42de465f9f92119226ec55b03421372326cd391cca0aac70b458b8a4617ca2a5c0e31fb1149e81581168a27149c38144d388aa0a46071858b20c616f20ebc00709a6489c2de829103ad142e2fe93c2878f0c5c8b5838f06e20ef61e3878f07790ebe2fe83af11124674476823b2126236c5838928881b1fa47fa43af8bfa1ff4444424590a209145af81b517ae0ebc15789b7122a0bb402487bf00f50abe1228b5f075e0abc54f8149081a28dc128816b0a16144c16d8ae48a272c8c2068283036a2f5c1d782af153e28dc12881e304de0ad40fd841117a6288c5e8450b84c63662208d03b202e152a206c1b517ae09145af807f075d0fbe0b58d9a875f0abc5ea8a9f17fa1f920dac24516be0ebc4db80a9122a01240da8bd504ee0b6c6ad41b5875e26dc1228b5f122a01241578a9f266206d21d7c3af07de125c76a8bcc87df0abc9758a9e875f2e3c1578a9f0abe2ec424c809506e60f34169c3ad0d6a1932157c2af05922f5c5728b23056a0b2e76792e4855f09145af82af146e0b2c2c88bd714322c8a165c2c917ae09145af8bd5055e28dc13b94a7262e2f344db93190e5e18045fe86ea859309147c08b5e855f09149988b5e848b2c8c0ae8bd725ca1cbc33e8245201a2a7a122cb2302ba2f5c972872f0cfa3fcc51b87330da615441d78ae525be07b41228bd505be0abc8da856d0ace2f445d88bd309e64d1c5c74245964605741228bd6855f2c8c0ae8bd725ca1cbc33e8ff3146e07b439986d30de215441d78ae525be0b7c87391b517a20abc5e68379122e2ec4a338bd2855f0ebc572885107e200320aecb2302ba26dc13982d3179a00042d68103059216ec15982af0ce219f49ba8914859305744db947f0bfa2f540ae89b716460b4c5e681030b5a000413992df0592103483b86810cfe067c2cb86d30ce62f44157850b17b20acc2b58bd30b7a0b2c2a784f117623d9c32f8a3685971a14394901b17a21a0436983af15ca154c16584f11ece4d0451b42d3875e28fc57242cb875e2b9434086850da61ca480d8bd121b228dc75a8b8e82bb2c8c2e292df059613c42088a3703ca3fcc12b86810cce1b4c1f78bd50bfa46747758a9f0a162ec42aa82d317a205749eb4411875e2b943748bd507df495417dca9f0a1642945e842cb875e2b942088bd1059628dc3748bd50e26406a165c41117a20ebc57282cb04f22c8c7f986850e52406c5ea85fd233a204c54f8ce107dd0b2e591827305961e642de82b305f6144a3ccc4f124aa2a7c59192df264a4c3c37e42cba94e0002122c77b17a20b2c12289b68f2f00b43ec43af85060ebc5eb8915009226dc85c86850e6e1e5a1d7c84505061e641d789b68e271c7478687128f3320b43cc8bd4905b17f45eb8797105a1cba422c845058a4f0a416c67d1059211614183ae905b42e448a4799a3161ca43038efd16451e5e85a8bb11daa21145e642cba5be1e5c38e85cf08da0b2c3428737216a4c645d88ee917990b2ea3f82ca848b091438e8f0d0e262f5c3cbd30316451c4e42880a924aa2a7c38887bb15c9144e92a8a9e848b0914208d2550a15091696f85c710a22f5c12285cb0b9e2a7c2bd8581082211b428986731e8e1f2c0c7827903ea2c8c98f818117a617fc0cf8713055a13c415985b88f273cc4054465f86f2318a285ca9f16464c741f7444d8a62168c279863f234a21d21d7c04912290a2e29a93468413060c145407584ae09544ee80751452495412b844d142225041d782570a1611345088a01041228fc4f9450b84ae2504500802b020601d4514844d0a1617f4172816b0d92343a285c25704aa277403a904d1451113612b825513ba01d47c08a28875f04e444c407584ae226412b83af142201d401587990f7601244a08139105a28021d7c2571402197c39b8607075e01d41ba802a875f3bf44f9437584ee529a03ac2571442095c2448a7f0e6a181403a83af09522264239847906ea28721d7c3af00ea29fc3978601084e095c2528c91236e0dd21d7c07514fe1cd430284890b4a109c12b84ab2566313c44c847906eb4154513407594fe1cd4302848904ae286c1e784ad04ae286c1e783db0912096c12c825500ea025e0a491f080eb12342a887930f2e277453f844f089a1ccc30586b50da6187c03a83ad075e142c194832d283230cc51240758d6a15442e1809706ea01d45fb83a927ae2894194908700b520c696b82628a0b169c2cd910b0b9614147a787370c0e3bf2268c48f1f8502b62a881e522c24cf2015cb9900562e840568a8909a22b4c0458f810bfa2d1458786ad173d134647c9255134215ac2fd82eb168a2c3c9ba86851e1a1ca434484d1011617f48db8b9e89a3) (ReplayFast.packedGroup 6 0x1ca436986071076081612a91bf09e20812169c74f036507363a4846d23461eb20cad2551536065476a8aac833b14d41e8845d0e2106562e29255039a1d243e68aa5151e067400e844b0a6a29bc13985ad06622ae498e8abb0966153c0ca929f209227aca608576832b49541699255032a2d945a68a8116120f4429a85ad28d63c1a0cad255032a495418886fd04e20de42b483af0cfe101425d8b1519ba1554a0d440594de2a942d6908e875f09c493e871110ae29bc5528a8f13d607842d6844b0662300455c43118cfa1c445378aa50b5a51aa169cacb15b2296c1e8853503ce4e0455f935d058d07361f383e91dca2eca0cec3d1151d066e2a98373079a0eb204ac4990aba025416941218a6a155412a8120830f1a04399858681d30fac22140cf929e25d44488257039a273c0c3816b0dbe274c1d780cf1b3235ec79a92110f4a066c8ed819d09da0c442128713251616f2067c2631d723efc0d587d51afe32cc0678d5728a6176407780e901d6360c25c8c290f3236121d7c36b1f7e36220e6c16b04d215144a782571122269c1e88477010a203420387f312be26d4170856d0e5a07341b8817d0e090b3e33e91c6855f4ffc36981fba70220ea044c2f51b6100ce03c8032802b09b4a53400b8112002c21f891d03f623b415788cb11b616b48818671080a005412242af83f6022496b88a1001623b405488db1fe61a1439b93c325ca24b20fdc00b015207ec46582db0c860aba0fdc08903f617d449688db21fa4bd445042af801610fc48e808903f617d449684971f3e236a0fdc00b0152022445c81fb1e5e483482782f883f7022487e88a104a2078c46d88cb04de0ad40fd84111252249c27c85452079076e131836a8017076c00582af02d6022466741db81120fc4157892d21fa1b840ed42af81123f4a005c149075e24b400588b901121d9c3b583f111da23ec1c088a10a9243dc96b8435005a16dc2718442801708bc04482550016098c2a490fd25ae10d447688cb04fb0acc97040898bfa24b404480a904fa20ec47d84df11b509f615789090bfa24b413e89290b46155c2348f510e661cdc3738607267a22842a4918703da11b41678245089a249c47d88a319090b3e2348c4c855f02240d8ced50151028e05182e929a60b3c0d88337069109f62b38089015217f449684690ece1dac62688ed11f606aca538381114215240f690e7122e0dfc91c881d22f102262fe846904fa23b4044909e84fb09a42fe892d0aa209f448e94930e661b4c333872f0b4a11a447d8535070222842a491e7055e1014465858b11723e649928615121213c40cf90d9243a44e22c5c5fd125a09f448e85a504d21544a49872f08d223ec1c088a10a92479c15784051196125c39986b50da618940f6891727fe1db47fd427d88d223ec13485fd125a529c0448381114215248f382af04fa236c97287330dce137c45c81ed122e1db4494844d124d137e97287330da63e6476a890884fb02242fe892d1196106446d408988d223ec29a82690bfa24b43b388ed0e9e09fc13e88cb11b64bd42d392e511421ccc398854901121ad436986731fe2137c9ff8561121224a424c934709b201ba26fc92d11b64b9439886730e661b4c97a88a103e222e417c8f9902d2242426f892888d311a42ec879288d317642fe892d04d2162c23494730e661ad4369891d08ce18962918379121223ec4518535268e01bca5984f1065213a44944469a8e61cc433987330da61ad43b383f11dd2242460288cb08d2148c47d88db0a6a4d1c03780a50b4e3fc426c89288b17125c24c891d1dd2242223ec38d0fd50e8625f90db0741111e07190ae8877115400044018bfa162c873426984d227244c0843b080225244448447048a0fb426191b70e3a3b3497289cb1f021b844ad900512d9111e444858d0e4619ac888933112d909a6200894908761e04134443b8876197c20089490c4a272c4c98245088e11f4139898088fb3d44397867d0e6622244d1847d0a9215448f0915b0d4a256c0f686ed058e26b414285150a7630944e3465f8876091431289cb0aa222244e488270b4a4f944e0443b8c4a272c444899323a22724261843a8c4b264c4c08889278617f44e484c30c4a46344b646258f0228fc3d989c103663b44122440184ae10044c9922d1301100631289cb0a6e095c4c085a708024bd432f82b312da18fc16d86e109e242dc1c185bc8cbf272444492e50e5e180426191b68c4b18944e4865f0b22256a32fc1ff045e098c31289c904ae17f41b546259f02256c2e38889098646dc392865d26fa268a21fc0a911111076824836a871300b478b436b9b4a002c0b5420380e2459208ece0d2285002e0058da481af0a5c8fb400b8016394a039c0491075002e0058c9902b238da005cd5d01ae393409a80731a560e2408e8427086638f402383610fa24a745fc80af019a02a472384a1090e3944005841b0cf5047604980d71c9a052408e836b06ce0d84101411d80e634ac6ae80d71c9a04d41c48149023a01b494e92cd015e312c72383a3228645b43118e510c6a1c0c66c80df1aed04760398d2b1aba03640a4804700a238f41d3841d0c6e047469e8e1e883b189434c928d24f2068c6258e47249238ea06bcd5d00e634ac21781490482391c0398d2b01b200d4319862b019a11248cf94c701ae))) (q (q (ReplayFast.packedGroup 6 0x11602080450032037c13d818904550116020856310421ec41bf852c8087368c2bf8d9c808305bc02185fd008652bc0b78041008e015c1a2816700a601143bc8843009246743fe92d70ff21ef4408879d04a608da022d38f02ce014c03d8043271e011424380010619011602194af02de4e3c02b816700a6014402280550efa01248ce83cf25ae09943e183390f46094c704404382ce4e3c0218041008e015c1a28861071e4e3c020804700ae0d1441e82950e7d010e020804700ae0d14021884b02ce01040238057068a03c49c7838f032a4e3c1d741958082011c02b8345008a16bc2768295104a210a078c041008e015c1a2938f02ce014c03d838f10563aca021c057008e01040788053271e059c03d8405271e015c0b38053008e0114021807b079e0c3474f85b30b5e0cb432684ed100d05be9c7816700a601ec1e3816f0082011c02b8345271e065441e83cf052a306a0cac041008e015c1a2938f295e000420384870ff2210c3a49255102206543de4407a71e00041d7c041008e015c1a28295075d0c3602b80470082010c1e7830d0e8105be1e38041008e015c1a2816702de1de2202c041008e015c1a2938f02ce0e3c430848710950f1e020804700ae0d149c78053078e20f442584d5108d0f1e02b8047008217fc07841678292059a1dec5c905450ebe02380431bae34746f2873f1fbd0e3e029855900f701ec134434f8aa20d3a1c2c53127550da678585e686731ffc3e181a110b50c7e2f486fb182105bea57804702de1e0c9c7877d090e0cb41e78e9e82df123c0b7430d8e8a3a7a029c05300a205c418680410086057a186c0430e76010425f416780a2014c0b38041008612fa17dc55d18250b1e29f943f0ba50a4622a829128b508d62a9941c839b17f42dd41b184c627b41b541a984aa20ea01ece41007a390a0aec4a3094a393a07bc51b1b3d00f624f8e3e806f3c441de4011a396001ea528007233a0bbc64b40078ad203dc0ae800704aa0732003c369000e057407b8533006e2a8453282fb0b2e406ca2687250e461c7437e86ab0cd63c3479f81e10a221454543847507a20e3c1ca8571010613c427984c1205e2a8c8a781a92716294c54e833900220cd201bc15d01ee14cc14387250e3a1b4c786803714d20b1c79f851103522a2ca238aa8806f057407b82870e461afc0038037007a29ac5308ec11daa299a01ec471050e1c7478687250da614cc79f8ed10a22145401e81a9a1e206a419d84f1013a3b5a01ec4710e4a1aac299803c806f057423880f7050e1c7478687250d561b9c2cc80070a6600dc79f8ed10a2a3b5401ec66915560c6ca08403794d629b48d7831b14c1001e0ae80f70ad206c412a8257294a4e44775931d058e001c29989e115462a1c23a83d1236e1c9435586d3078e0e14402400784ae095401e89d914da00dc1368271000e293c104c30d215900de23885990a663ed40f08a61041216bc01b403d850e1c7478687250d561c8c238859904ae095429985c504e63cfc0f08511046a27a49958a8d14b20f441e3838500790b1e2e282fb14d22acc143859904e61c8c11ad0d307ce3b92104c475236e1c9439186d30cd6201427885bd21b213dc1598209149d073629985c50aaa079c0e685cb0afa16042068ff501261a04369851727020dc47a941cd83ce15542e287250e3a199c3698f0d25724e042c4809307924cda0d8c15d060214cc345860109f6173a0cac25505424dcc989415d81ee06c41d7856f05de057476a80f70ad2065402481cd1ede436485684ff1e220de468641cda0920b1a0cac56f05de20ea0aeced501ee17142b49255294a065459a8ab517da2f8c11a815d04e6079c12a84b10a6216b41f4859d039906562b4925501ee065459c8a6f19ba0c7c0f383010d1e1b4c41b87691679065607b83c101ee52941cd8194878340347f69356875f155412a83010d1e1a2c369867d2836403458a43358f5647da0d4d3af1ee20cec19a81a9194204348134235966a2ad45f8823517d90da602b8640858f29bc91689ea84eb0cec84341b783ca03fc16341899e8616c467040f7836215bc177874901ee06dc0c48255062209d4347935684eb09542aa86d328362d320c4c7490762012414185691502297c3dc87b50b8211e48db871d0e4e1ca43028607267a0bfc18089db05660ae415b825b1ede081453e84f10b2e14e49808a7307a251dc18c871f095e184c88084290c9e06242168274836f06c407b80490ade0bbc3a481b7150211e48db87250e521b4c30382ff05660da4278880514e50da62de8ed5000106de12a81b7062311e47c191b6836f095426b8b09034208d45be82a109e243641728263036e381a150c5ab04aa407426e8f470a1a0da207bc74901ee23c211ad2c125ee1da2102d0f1000216f20e6c8370e1103de2b782ef0e9203dc460883b200a234a07bc31101ee056e3a786c481ef0c440d881cd0a6615bc1778749107603dc47485d30e4a1ca43698607040903de12a8eeb05de00b42d785b3078243c41d881b701ee056c010801901be08aa07bc59901ee2bfc86c81a104c6381a0adceeb0b5e43c41d883c10b6600b412a85550a660bbc2b485cd22a61c9427986670da64e041e481010caa024c0ad809f046a17443d58863031e0a82188c1b10a6615bc177874900020b4c47485d30e4a) (ReplayFast.packedGroup 6 0x8245ca82dd012e2e5c12281f709121244246802b133e028c5c141f784122e5416e85490bc611b40fb945d170507de0fb86ec8823025c5cb831f0e6e181c1048b951686079c99e9419143a15240f68245079e1bb45c1431f812e0c7c5cb4209812e2e5c2a8820915a2462c38e8ecd081b3de45864209961a025c5cb82091686169c85993311439025e04b8001081a2e540e682b3010217f45c68411168610948ce899f23f22c340818d20884b2a1c12a92e106d620c456844118bfa164403f807503b51036122840d133e025c5c6848b0b8e23dc0b5848508f237a2167d33d10461a2c2c082ce881b10341569255150d025e1228097133e495454391d3172a0ab4206c7491685025e2068b8307b60f3c2478096881b109c1cd91cb090a505a203c3f1005f0034017430ba1ae2c32104c2090e5e0c7a104c67d0c021d84645901b15a228745c88209253e42b418593ef236d0fd637d8ecd063f4b9458642318aa20c7a00ac55103ce091400a8b8d11ee169424483f505be3a1a00ac24511ee00544cf8173947e012200ac551092204e400a817283cf13c40f38b930b46155c2798f5117221cdc303933d143a43641fa88f683cf101c5c881e7172a1dec58641e7880e2e4429884b109e2079c543856709d62c340cf85a725ca1cc439b86730c0e3fc499e8ad1122e28720f3c1e704aa2c349728733106e08c42b28b82880f13c42038b950a8a41ea203c72b103a2872201c2df0ed90fd6568827100924f744cf43c18bfa1782156c2550d861a2c18042178bfa46720c3c5250a3e030c350416590fa059444782231122061ca1b82fc830f088c44881871106123413441658446059444882691076085c441848d1f121ccc369855f04aa100a10bc2231122059441d855f030e17b439986d311023424a41418784d2088c4488489030d059613482231122059424684891106061e76a888682cb061c43b816510fe0f0443d8223112249f4342873728e5061e2a481ed030e09a41118891091a10320c3c2231122154410b81ed02ca0f0443d81870bda1cc4339887d05ea3ffca55418784d2088c448855102ca21fc1278407030d085e0b2854d0ace22342b688830446224413485a3091a179c397867d0e6219cc39986d30d6a0f3c1e0887b10fe09c443e885729564b5428a943509b20ea20b2c269082221dc16e816b042e15b444183cf02c9085e208887705ba21f41e0887b04de0ad4111889125ca1cc433982ad033e1ccc369855104d207dc1fa8549042d10461118891078221ec97a887c881b1bb444143c184d2088c4488551078220ec12a887d25ca1ccc203c6d30807506c44043c18446224443e92e507821cca1fac881049e506a1e0c6ab0dce0f0443b81ed24d611b416f8549289e1bb4442876d1102220c445837320a10f061348223112222042a8825728361bec76692e510f90bf6440853f0b9e11d4134422385fa09a41118877078a223c12b816b07ea098c1e0802d1b310fd61e2816b05fa09a41118877111e3e0443f82e510fa09cc89e81b7110a11b422a8baa85fb09a41118877078a223c17e858102d600041e08f8110fe0b943d481b68783095c41d826301ee11b47c242fd8002088c43b83c5111e424439286d304d2095c8e282b30b7a13c42bc88808447088c99883c5111e21ec111887d200a0f02111c87f078a223c1fa883b080621ec171859b04d214cca4487250e461c7439486ab0cd63c34303887d056a453c79f82fd0306145412782230106220468484750729100e0f6856b078a223c440826908ea46dc39186bf147e221c2018405843a06ca201c881110a4cac760888a87eb09a41e2888f0fca11d444043c784aa0daa1e2d1d304d10f067c0883a866b17f47e9404180820cd2051c04101450ebe0208c04871f0104330401d808200721a4c041191902460208090868b010432c433b80821e4219cc0410ed50c3e02087e284bb010412e430d80821ada14bc04108710a560208402801b0104006426580821eda129c0410f9d08de02087ca845b01043e4422b80821f1a10ec0410f6507be02087aa835b010493941a5808208b20cac0410f4d0626020879e82df01043cd416d80821be20b3c0410f2903c6020816c804b0104012406d808201b2046c0792396261a03cc5c72841015e0208f7121e20cec12381ad0b5e11041fa834880a33b044bc4005a4aa1d242fe800700a217f4003800500ae2a6c3f7821d163d015e02085fd000e001402480571532298c25985ab04e61ecc3dd81b3152a1ce4549405784aa0c445e08b07163500162fe8007034a0bb417780050ac6277c028805700f20c441e08a9a80f32f0c3f88a9680a301445aa405794c61fc458f405588f246da002c5fd000a1474106846680a32d6453a804784aa0c42022c1b3090900162fe800707b6069417682ef009204dc028804504ce011c9738323000a0f74029c48503660fb414b842280a32f0c5aa8a9716364bcc5df4005834a0bbc2fe800707b6011413380470ac60f14918815724de33842d8800500f62f0c54b945b255a1f92002d19907b60144a2d85a1090a1c8436080790009014602087710c064abc0b640478082069417685630092008c00d801f03de0cd429687bb07da118403d83dd233e192418785b10119011602490f5008201240d282ef003a0112002c7470009)) (q (ReplayFast.packedGroup 6 0x8d47f988ec846314dc12b83fd04621bec76692e504fa0acc85a8165056e0ce446942b79ec22362159c27d0a6e095c1fe86fb1d9a4b9437e86010c7e51cc7b9857b0b4a42441438491040a059446b829511bd0a1e005892a84fb14dc12b83fd050e1bec766883b247e14240cf86630aa2078c11c90ed0b86160ca4583a525ca09f433242878df63b3441d923f0b4a081213ecf7111ad07a60a4848b1dd907360e682c911d6248c14381e911b10736164892511d617f400085bb056607342b588d91be6100444f41cd907609540e681da8337066c11f41cd8dd22324000807f039a09f447542878e3a0a1a0f4c923124a3c3479f8ff30a2207a415b9019050f14cc8c585cf050e2324236891305730fb41d742b7924614cc48e82b70b9e11d401542b78566000448e85bd09e21c9415b86d31242201401542b78e4a1b4c37389230a6600043af876320320acc15a82b70572475c48f85970b7a13c42b985710a72131412d83511fa10c2e99882c9923a23ac164892311b2212401542c98aa2247411f86d303360b2441d42c79192081439982c71246066c41d86d30aa20b2612a941b00550b1e10292030e5d08fe3998205a5ca23620cdc02b0da615441e88fb1113e15240f6819b0ace1bb4483848d0149066e44f85490da6473427883d10a6a1ad4355822f03ce05242a889212756247c9138f1107c2241c24683730336186451841e78bca0b1c0f387330da600ac29a83d1270220ec102823e858f059424885e50bfe3e1a11fc9250aa20594248837d0e661b4c11f889f058e11b493588c903a6236211fcfb107a200aa102c205124a079c39986d302ca12442a8816b0ca608fc44f945508da0b1e41a802a847f159c7b3825709e2368c11f84ea840b249446c81e70e5e19f447582730832471c4648917113d079e0b284910aa20f620d8c47507a21b5425540e981d2489485e40e581ca00920adc5ff036101061e785a3091a466a017c02f008237bc584815b03ce2dbc1e892550d9226640818d1d289634e20f3ced507b649546f7802f0082056c76a877523e1056e6f7802f0082056c5b792551332123c76a8b5882b7122c243899900222d62050c2571b3d015e46088eb02b623a2020d04d005e17f45bb402f805e0c2c5b492550082015c5aa80310aa64af450b80a105220b22050c53f27a611ec7af872516e61aac369800907264d1a02bd04d005e0c2c5b480410ad617ec58192550b8e015c1d8854f0b56028412293d30e4a1bc41f88b03076216ac0f384570e0e121478741e78a9e1104194916b09b613c427981d716e502861f5945b08aa167c86d804f065210842de846d09e22d8c7f24041a4aa15ac2cd8599158e0b24362827b04f2516c08884d3101201040509222805f0f4418c830b24aa15ac01784750a7e0b1c40a881716020de418f903910461c943938729142a1b4c3028607183a12bc5b593ab076223ac23a831105fe096c12c82b305720814278947703ce4e1a18fc30b0b3252945ae42c786320c2c92a8ed5005f171c01882c7091e2d4c57e918d07e20a440178ac2858f11d429f8991131a154c148898f27a616641638725257a0c5c61586d3127e5114913431988ea14fc18f430b8a7e0c2c23a831f061611d482987290c0e1c9c302856b0916121c92a83d1131a0c644bb84af267a06cc1bc85ad085224fc136876f183a265218fc3d110a50c6618584750ad60c649e988390dd62d445098b6106f2307218cc7270c0a0c2c23a83d1095612bc245844b131d0c2e21385c70002495413488ed090246dc391867306160fb418c8ac722062c0a18cc16b04d2109c2e3856b0d92003458181031a1e346c68c82e500a6347460e8323190d0c2e0b58245090a4ac46dc82e505c64a7c5b98325279908261e587150dba129a097c30b00e604bc51f8a78825f29ec1858209150620ec024812f150229fc39986d3063e11b4239926b14ee276c8d18318863f08245418a7b14fe1cd4302812f1502122425584a9079e112c53a905514ed04be41d8209150629ec0978a7e8633095c29b823514e90c2e10482f71506255442c8a7a8413082453c830b0632474c540800714ea14cc24383cf10aa29ca18cc20901520c2e4aa820914f20bc47e38a7514f612541e78e8d1f823712104c2091daa29d2104ca7b041229dc1e7883b23a62a048a587270c0a13440b9895485870fc47e985fd0bf108261cd829102e620ea0fbc3db1b7d06261c6822501ce0e82080c2f71b8d01062b48189008204041bb83f3066e51c20f3c319220105a636986ab0a6a0e542bb8083049e43a204bc619206d00560518a8704aa025c5cb8015143a14dc2a88245063e1ccc33386d31e8a304411a819f09e22e0c90e830b1725005604b8b970aa2103400a8b4304122e540f88549012e2e5c0518a8704aa1ccc3698169172214c43518b93048a08d41618b8282d31cc4339801516864cc456880a3150e025c5cb8b0d02d220745c94015812e2e5c0518a8704aa08245ca855103ce0fd41188573143a14c400a8b9109f22e4c1508b0c814708245ca8097172e10440fb850d0a6214dc5c88a1d03da028c5a1801509f22e4c7b9872f0cfa215c2018ad0814710440fb8537143a025c5cb8b0d25ca1cd430280a28823025c1fa8b9683ef025c5cb831f0e6a181458685a70822028c8598a1c8147) (ReplayFast.packedGroup 6 0x13c4a5c403f81260fec03f83730aa632ac026842709263d84a5987330d6a1b4c1d4869b065213c401f843f12520254840883a807f14d424985a5069e3d8439986d30d3607241b985530d6a0eb405983a9065600fc35587d30e5e180423a8369107200242278304809b024c03f804d123a12341028ecd0361013604985c100fe0dcc2a98cab0a6a0fac074846d021a013424c859f0652236c0b486ab0d6a1b4c004839507561a6c2bb831709e208040eb93d7124d05a639992e4809b154c026410d8aa61234026c10d0d6a01341d4410d8e4a1ccc87c40e987da3b0c00680e8812732ac03f802d00ba0f6c49b85ff10de0a1a02ec10d012610ec016807f0aa632ac29a81690b7a017435886af0d4e1bec2b885432702229c11d856b033624bc279893309d206ac191877720de0a4c0d9419b8b7a489c86c8317258611b462e812181be417202ec10d012605a4143843b0b7a00b403f855319560484499871512461b1402e829302fd04862de856309d60744090945b147e1b920b4c53500fe13c49a3810d012600b42a98cab02d2143c51f817e82d31bec35786ff1e8e13c4491871b126604862b1892306e60f6c143848707da0ea48f8832924aa0702086c09302d2048408686fc82d311b48e7412181260484655807f07b606cc0b4816502d606540e684951bb905a692a8f991075048603f8093059211b414892551076043437e8f98821b14d4a30408f8376040c24a832d011d025e29a866d27a5024e0168485005a32ac049891907b60a1c3b2809704ce39ea04bc28728be49541ee883b23321d5a049c07f19560f6c049891508ea08fca2f409388f616643ee8310810f081c44e402d80fe025c04385e30bba17f42e38287021a154c65585350242081c11c87330e621ad43698673206e47b47cc91cd046a024c194883b09e2093c016819b0f0e52cc840938d114a49ac4668ee10a464fe40cf94ab11bd00b601686168243021c04b85dd0bfa171c1438f31124a01fc3bf91cf12350436243848d1e62249204bc19d07b611b404385c700fe0dcc2a98cab0a6a0a1c04b8449021a0484253883b0db61b5435586b50da63b341ca90370a8608e430c88a9029205a40b585d91bc1043604b85c7050e06741ed846d010e01fc6558487091a2494241802d0512177c2d9800f11a2395415a88e2812f06742e3828707b601fc04b8487091a123c492816507e2110c30b810d034e0a6c0ab919f1e663b4c51f82530e2e14ac46888f3049a09f20d3cca30bb2148204bc5c7050e0674236807f06e6154c65585350242069c1038239106a1ccc35586b5012e0e520d3c5c7050e11b47c5846d0a6a4b0c0f581a7126107ae23683730b8e0a1c2a98c250db612aa090c5c7050e11b409041a78636120c48d419d8b8e17f4045828683233b6441d4087810e176c2ea8cab08bd021e2a485c700fe32ac1ed82870322175c0ce85c7050e021c28e8ddb08de37742468ebd123506761ed851d00fe467c8918ec308c60cec1f69095039a121c1c3419187b615142a4851d033a448c0c8837b08c506762e3828707b6069a043c5fd01020f041338a4280ff0acc4878087122217f40f5822f04aa0dac13186e900fe2424462819d11cd07ae159890f010e24442fe904d0475021e159890f195614d42a882070472226c39987310a921b4c33993810ae220ec2788087121a159c2b084eb11ae0dc40cf94ab118a49ac16f846d02d1021e159890f040e226c65582390e661aac29a86d3270220ec2a88577049e15c427885492756242c2678317056e0b7447390d9118a13d412d82590e6e181c397867d0eb21d5442b851503d628c4043861b0c1e0aec17f42b78a92178c874846d07210ace15989110b8e32ac1ed8909056e241c24485ff1d650ade2e382b7090a242423a82b30d8a24440ca8436856f0f6c4848475056624446558eaf09123cc448342b399560acc1ed890908ea0adc16489050b321e14188c23b24aa517a164c43b0d8a167c839874d01d20cfc14985bc856f171c242823f05210ace4838cab07b6242423a82b3091608fc0b242b3a3e208fe92a87e5107508c68c5871d0c023b3411842398aa24b947a78c6f047e154497282b30bd908c697286fd047208c441d93810a6a2352118d2e504620adc19c8165216a08fa15bc55118de3d3a118c551046217b497288d70567123446d42319daa154411881cc84fb20fc41d423f9daa235a11cd2e50aa23d3c6378ed511ae0f3446a42318b4a3d3a103c20704ae09f418042078472081c11886fb1d9a0812118c239056605940548239040e248c11884f10a6e095c0cd823f046a20ec63788d90cce241c2df86e3033e1a32103c239056610fc53f87330cce197429b82570b4a12241a783c902ca081c41d934d1955081e11c82b3087e0f441e7853704ae15440f18fb70c42081a159c2390aa24cf43448ecd0d210a3617c83ee84fb154434586890c023b34a4b90908473217c2a8823109e208e4972866521e2235a11cc27d10760a340ff82630aa2170c00582390e4a1ccc972923f0af64244470423983c614dc12b86670da608e47d8839d0746300c78c428d8a6e095c24682351eae43b213ec27d02ca42d439986d304ae14dc11a823109e2236c005828d0bca4d9213ec33904fa234c1c088d484fb14dc12b85511ef21ccc39786d30cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x122c6dd40b9816e002c05a88c90bfa233c40d84712296231439380070c0a3c540b240b79dd600da05aced5006d02ce1fd86ee816300fc48040af84c6107204cc4ef25da13aa04bc26303520daa04ac3f70629024e4a38945129a24f49f0893e800b0524002408d9daa10aa03fc011011901c60b38ec6809b0134054406b804e0d0a025c6e1278500ee4c3847f12f900de01f88c280531b041a440279d4a009c01b8d4e804f00a401b8585004e0a740904027806e17bc0258de3024600a401d869f1a360364304821f00e210bc0838ddb0c6e30ec013835d1baa024c035836d249e01fa049c0c307c901fe6f580b70f7d01c668d8609043e0902025c03700521e842c24037806e00a201dc0291b8600de096873c806b0fac36c4029898e05ac26381590e1d008e6de8029006a32740598e2d0162316405a8e81015e008c0388d2f01a633a4125939f0d2a085440c807f202a144a01acea5004601c469780d319d2046c62c824b02d605246b284bd040500a60118e83012600a406d8e80805300a40118e8300e234bc0698ce901aa046c125939f006a36f431d80cd00fe1b3c02584508053024c0118e831d12128c7408029068e0d3404c916e8053008c74180931d12128c74080c31b7a01c41258d2f01a633a408d8029007600dc1fd93a506ca0c8404a916f22d60c0c305839b0d3a39da01bc0231d06024c74484a31d02025c8208071049602e41cd83b9077639dc22280bb0666068c26b80371ce502ee011807104963a0c69780d319d2046c36640b981a633a40388d2f22c6359425e814d0ea5025e0118e8301263a242518e81018636f4038824b1a5e034c67480d5023600a401d8149006a18cc31b862b0096184404a8e73274a194405c80f2812b0d940dc810d026601b2049c02300e2092c02580231d0601c469780d319d2035408f80711a5e3a240a68d648097008c74180711a5e034c67480d50236012c1ab835306b60d340688e811ce63a2c73b8dbd068a395c04981090c7219e48bf90150579024e0388d2f05560254708402380e234bc0698ce901aa046c05d8d65012636f401180f3181a12f2011c10f1d023a240388d2f1aca053404982691b7a03a40698ce90c5218bc31887030866121c2448e7706c2025c01189671dd625d2049c0711a5e3a246b2814d0176043c74080d319d2035408d8dbd01d20124079875324a618a431784330c3e39dc1b080971cae0aac7378e1102b2024c2c78c9c81d301c46978e891aca053405d810f1d02034c674828301ea144c314862f084e10cc3188e7724c60d8404b8e570b720aac09440bb9b7a305c08780711a5e034c67480bb06ce0d8473b80e90e0610cc74440e99ce63a040388d2f0c6e1a649448e8881770fec0878e8100e234bc0698ce901aa046c014803b1b7a2fe421381070c7218dc33c80971cae008c3068e1101260dac05d81c70c220d2c73b923101d1025e0388d2f01a633a408d8029007605b42da836b1d1602ec1ac8b8680470a0c0388d2f01a633a408d80290076395c80a809706d602ec0e38611254a0d6473980231d15043e9668dbc81a736f40698dbd021e359405780bf193a047409341299e4a3842093ce8300e234bc0a580d91d12092c1d18ef3006904766de810f018a316405f8c9d1aca01c46978e89074645b4742841b0511043e92b8dbc81b7128c74440d3a98e3a02038cdbd00e239bc09485ba81330ee473b407f995e4e92038c12700e201fc04c810f1fb50266093811102ae39ba03fcd6500e210f473b84271d123a041a5839f0a9605240aa8c9d016a189c03f832f1ce60c0c368849b24fe3a12038c127022a430c6b2811d18b201c406d8ce9097a034c744814902aa055c1688c9d0162002c0e6848701310476062812702e1043672b81c31c02395c0df81c70396384471681751d1503a61b08bf9087a34bc21381351d1206b43e88c59019a02fc7408c9d273e0e8c94686230c6a1c0c1448ce881a30d341a98e77061239ca04bc1d502dd025618483b709964a6c272817b076614b2049c1cf02dd008e0cc802322fd01fe1d3811c802f09a4049801702d604c200bc26900fe002c75280d1217e3e340938017215d024e0b5866e80ff436c33792bb017e327c03f814f029a31ea03fcc8102a2341a02eced5009a0a44161404d82e6002e00588fb284200fe02e803f009a08e4049802d00fe32ac399872f0e6a1aac37886010c0a4f4c04a80970eca0a1a04bc3f10a6a14ec961892f062e025c30b81d7065213c427c87011265025e2249403050d025639a86050e5e1804049802d00fe4f4c4918b7b050d024e01f802d00fe246411c8093091a06d2049cecd036206d2026c02d195601fc2a98535126e246c2cc8f5f27a6025c23d92bd12621c9427888a90d564fec913403f80ba00b403f83730aa632ac049803f0892115402680e9123a10fc2498f612966025439989290cb620ea074c48d08ea0da42bd8fd4809b17041b985530a6a24b402f8925090e08240748fd5094e1f9c49a83290afa1b6c27890810a2e1ad43698190807f024c02e802d00fe32ac01f892d009a121c49286c528b60874086404d80be03a4194804d0c2e2492086c05f0a6a234491290cd0eee1f7c39240e986e6154c29a83a928c21ac2026c92d06520cb449a804d0e4a20e48438930809b154c29a86d30ae2) (ReplayFast.packedGroup 6 0x474461680fd028a3312044c071001605ac03380190bfa149c7de853d17fe12fa038c00f07b6002c0b5806700e2474429e82451b6a50046164071a94e01c4166801680e3017417a801680db01646ee406780ce02ac285406780ce09dca53800f00ce0b6c0b5801900b236ea033c01905ea05ac0078dc5147e01664358c7880671184006401f8a5a07e40fa80f080330f1400f816b001e0f6c00c401f84d2016401982db02ca003c00f8477133a259424681d312f1007e16e82db02d6003c8e8801f00ce0fc40858f3108d6176429187f680b300cc16e82db019d00ce134800f00660b7c02c898d00da24fa02cc03305be09a40078059136a253c036c553079e0f4c7d84059806605940b5805900e1019e4338f9280b30b7c1348477015a2502019c00f006601644da8967083225ea02cc16b04d2003c1e782f503ed00ce13489631336263424681d312ed007e28e85db08cd00661428db4801f0de49a891cb003e003c2ed80190bb2423200cc7f505e9003e9a88483001e007c0b591cb003203ec06e909f0111006600f91cb22620bd4019400f801e007c0b5823300324d447528483003a3b5478b9271103d003e03380b3001e007c00c816b0b66371c00f91cb045a0bd200cd351003e05ac8e5848308da019c1bc801900b202cc0b2800f009e44fc03693ff05f22104089854902ca05ac1148187105d01b60058fb300ca01b448d88a908960282036c08718de112c5a540658272249202cc01f02d6472c02c823302d60d54044405980b2006403293510baa0de434a924922ae0e6492180c927fe419c00d85bd231e03a2032c019003e05ac8e5837900ca4ffc0988841020901969a8801f02d601642ea80670032472c1bc8fb31b32275c39682f52939016600f816b1b7900660329351003e05ac8e5848306f2529c00c861722d60164044406580ca01b400f816b011b3a94119406d803e05ac8e5806701660594321822d05ea19ba032c697003e472c17c8033a93a007e1bc8ed5003e019404e803326120f0c2b2801d068100ce00f809d00ca023476a806d019a472c3228d3f02c60bcc1f080330bbe034c90f8f2680674d448e580cd003e0274322816305e615b41bc85d50065007e9a8806701b601b406691cb09060de4061864507ca2024657835f07c202541798dc702c617541da809f03de03c400f8177021d030e03380db011a3b54054806d019a472c1bc8f9505e6030c0b8812d018602fe69e8348811b019c06d806d011a087408e408da6a2120c04692711daa3c5a046c37900da177c06691cb1f2a0c74179809d205a36c2036d3510bb2019c06d8ed5019a472c08085bb0b6e0afc16087d70ff6467c14b806d017e0232080d3511daa03348e58483071240b43fd812b0f15033603380db01570b6c116407185ea1fb2033c28306f2472c03890550092002c05593ff07aa019c76a825700ea04fc0e64067a69a0f841af837927fe0b8427080668157472c1418071009220ec12a80ab019a23cc24e88e2819b155412a800b04721ccc39786d30cfa506c38888e481570de411682dd08ce176404b4071a3960de40b580ab00e203349ff82f722e2370c77481010aa2053c41f841914c211dc03d8b571551053e6d8812f04aa366c928840903890406080883f16f211dc5a74101a8a22ada066c071015605ac8e5828305c20404066813185ee36c2080c30f09ce0a02066c56d050601c417080ab0906040429e86a905060b842ef816b04d501c61bc80cd0e5a01c42ed81018baa008a038c37920ae175c03840cd819a02ac8e583791d7a05ac14182f9020203bc29e82f91975040613188011b3503368e58379026102ae8e583791d7a02ac066810102634ffc16e82f9293904060b5810106f23af4396856d0a8a17542eb81310eba1054774830f0c3a3c5ca5683e4819b472c005816502d60a0c1bc814f27fe0b846dd813109220f4445482570199053e0b2883b05ee20fc32988f2827f22a461a889c820306a4131828c8157472c005816b05060de40808097027e04c439683d10a8a378434a93990156176c6de4101a7fe43f4080414d83c619742299468829731a41ee414581de09120a0c03f002904fe17080228273081c44f4135807e04c2099c263078d04c648182071131006600f801901e103366da80679f663662010c1170232019c010801f035e0262036c36d019a01b2094c07f12f5049e2a98fb0824700bc0974121a182060208fc28f23ed04762d983bc80671f1401980f08237448c34a8db4821f03e4153402586fe0092086c13902890426598805b1676022c08485fd167104260848079163904260848983091e1164589410980b62cec92a874914d60ab4582405b91ba2cc402d8ecd14fe2ca4a39848d1daa2c7202dc05b08ee2c4a02dc71d0daa1a248db8b39267a016c9ab854914d607b458986ed1e022c72083c0cd298e34f415140f5818a1e32079c2e5004503a691d92ce81b7012405940d9a8822e2a06ac141027e307a069c519188103460ec81a4818737049048dc48177098c6d140b5a25608e2059c0bb001602cc46383ed1dca00da059c8cf006e02d4468870b0166232205dc03706f202d446888c3001608e4103853507a21ccc15788948173171c2ff80b785c6008a05ac0370172231c1f680b70bfa002c05a88c9000e3f1c0b2816b06de)) (q (ReplayFast.packedGroup 6 0x213a0aecc6906f200c48f8415b82b608bc29182f10bf5056e09180af07da2bec006918d1581052e137935a8153009c03d84c680eb01d4266409b824e076a03dc14921b6407a01ec0450b6600f405582c1013602a408f83f10fae119c0a5807a82830f6c1ee40a98db202a203dc00b0282087c03d40cb9936032c36541598242051a054cbab0502002a04dc1b30526317201ec16b02b2119c02282c1057e056411b864b294e1f5c2d985b106f2021492a8c69007a06348cf809a807b3974054803d04be202c0938a4b08ea34dc754842f1d5d056602280ab80660542027c5c121b90116055804f0e920212001c003008902c600180b08127000c04941578006101a0aac00302b50546001820c80a7000c029414f80060e3a0a2c00313f5050e00184c28283000c5fe413f8006318209ec0030f5904e60018e02826b000c35e405f8006017a098c0030ec904ae00193e4824f000c824412180060b9208dc0031385044e0018b58821f000c5dd410d800626ca085c00312b9041600189868203000c45340fd8006238207dc003124503ce00188f081e3000c48c40ef80062402074c003137903760018b3481b7000c5f840d98006275206ac003126d034e0018b76819f000c5f140cd80062662064c00313a103160018bc28187000c55a40bf800625ca05ec003090902de00189a4815f000c5a640ad80062532053c003148d027e00189cc809f02ac04880ad059a06cc027809f02d6000c25f848508ce4d441bf8063014d02b613280ab80060b8c04840a180060b8a04fc0030122027c171403b800600ea04fc269012216cc04e826500061d4403194bf1e3e0f8ca0f83dc813b000ca10409b846e11941c584670b264e2c2958120812b0fdc05e4091810a18f4a5d85b3028e0174005804d23f201ec044cc951b75021600185fe804b0c4c1fc802481034ac41f6830d1006063c5d1407980060b9a03ac0d51962050c61340559412015403a8a0707e2283c03c848d1dca280a03cc00300ea281c5068ed5140611645004075884e01d444b40558006283403c805480eb000c5068479141e281c0408a0507da01d449e8edd13fe02142cd86e113dd02165078a070006283423c84890b4a280429f90e080eb000c03a8a0c8103000c3858a0c80eb01d45038a0f0fc202a202ac05500eb01d492a89d880eb000c5068749055a27fa02ac00314060f3c506893d00aa1c9c30284d1112d01560018a0d00aa225a038c03f11e9016e001805b17ea122c5f4405b8006124424b8be2800f000c0f682950aa2001c02d8b3d04e6169c7bc87330e621b4c33985710aee13c41279365096a501202dc00303da154400385a31ee61ccc39886d30ce60e142b8857709e2093c86c940500b6067c139940726c901b600180f280cb000c05b405984ee06ca01bc0030bfe02ba016cd6d19ee04f4632401982462d1a007c2790f5d000e00c802d009228fc00c802d009202ac032802d0006154402c8037001e00ac36b847700da12348994065803200b40248037001e016493586d70056000c1ed846d289e0b7c2a89133091a00740488baf253e2ee418d8e70805b00dc02c80030bca00b4163830b00c901b62808b52805b0164001800f07b632ac016848d1d664f2473e403780e200b401b800300b212242d286f70e6a1814007806d0062504c5a0406d803201b40164071806e000c02c84890b4a1bdc39a86050bca003c1e7807100ea04d447282dd28aa31342368b81028101d6007800300b212242d286f70e6a181403883cf0e661b4c09380370032012425684ab089611b400a926b189a0b6c508407180e200fa01bc00300b212242f2800f010a01d409a808901021aec25b846d24d600da044c00f00ea00fc00185e5026a016404283cf0912169437b872f0cfa1ccc36986b50aa2120ca27803704e2215c96a85151dc208d4a1a8bf70752148c278908911fd01d6042800300b212242d286f70e6a181400c800f00921e3c41980710102513c03a4085800601642448019001e02140408483005a0124419926b032e01d2016c00f005a23d2042cc350f1e23d2040c551002a050423b83d1226501c623b8f0080db02ac0244067947e02a2001c00300b3013400c40038006474c007803f120500f6033803c8007000c040805880cf057472484a11c95016600c80490dd2016400c800f042e17f41318a4b06d5016600785fd132d000e007806707b6026c6da80190092019c007809b07b60164918806d0a9243d40428071003201240628003017d0216918919f003201248cc825d2426206493d89170eda140c2de40718a9208a467a81f301e101b6024811b251e315473e8e2501b2121c12b8a3f1481019e0338059001e026c32b83db09fa3782033c00f00b2006402482df22ce28fc8cf8bf900da448c00e833d00e22e2c00a802b00ce121c2258159194d01c632b808501361a0a036ca3b146628a452083cb090e41b2033cb8b002a00ac243844b1d1d016600c804909060ae200cc06d02d6019c00c800f00b2529c0bf91d100e2123c248833512222b8c5da8473280203bc0868cbb059a2d6a038c05907e205ac6e282530a160bd202cc06d02d6006400780591b76003c00c806d00b205ac03391d101fa3e1c2ec83db044a32ac6ee4059a3a60162036c00b02d6019c00c800f07b601c4044806d00b2) (ReplayFast.packedGroup 6 0x26d42a8802f021a14cc010826908aa00c4029899c807f0034086897b200a3e044ab402f807e00bc4da403f821a09a44d4914b0e3a3b3433b402f805e043413489a9229611c44d5844b0e4e181414284ae805f003408683f10dc23e044b38957200a25ea010c00d021a16644d4859b00b2259a006c02112ce0434134800d135211c44c6897b1da228fc4d54021821a09a400689a922961c8c335897b003f44440b2400d931a043400682ad12ad003600f89b5021a26344bd8021136200343568966801b0434134800d135e055c4ce400d8ad64cfc4a183ed001a3072010c98d003e26d4148897b04e615ac134810d0042259c0178597135e04dc00b899d08ea06da017c97b1356043413485071f2e267429981690876044a010c9ab12f616b44c6810d05061d843388ff1012a067c04c401f821a2634134899d109225ea00cc08519c5005e00b826900aa006449d82b502d601e46d38091004500664a7805502ca11e41df893f04ee529c4a384890bd61cbc300841f1281005e01f80170032001c23c91b70032007c02a80070e52181c77e893b147e08740d98092803f015400b8019024205ac00387191b623ca417880210066007c29791ab0e3a3c349ba802f015d0086010847913e203fc9ba4021a216116a00cc16b00320a0c03c802300aa0ad40228da680330064111893b0dc23e041f689450b1a1ca430389390601006600b816b0042016c03c801913e9016e37083ed00b608b200bc0a7002e0484178949c802f029c134801700435294116805b00f1005e13489e500ba28f4564816b00aa28bc0a9808f0c8e291433985630042005c8818d0f059a27e40d9805a814f09a40b58f810016285c0909392807f01343a480a3007e1d2403687490242004492a803d04c600a46dd8d9904be121c4ef4029880a00a201fca3f0e92012401f40a38092001a038c16b1bd901862aa814c80b705240b5933100e204ac054824500b611fc030405b815201c40959331029205ac13b80a700b6028a053c0a70292441412b80b4815302e4038812b029205ac998847900c3052405e8061015102e6038812b029205ac05e818926a2123c245810e816b098c3648d40814702f423e407184ee4cc4005807101461244103889d00aa50dc8a540a3801603c409890a7294e03ea038c00b029205ac13b933100e2035408080f1147e441407d883b0896094407e86c902063464685838910ca0982038c00b04ee01c488288e31236452c39186c70b520dd44924071801605240b59331107601c42388a3f113a244c128848b017501c600593311f0a227451f88ef113d017e244897e80a713c40b4404180be240a00cc48f1b75001e0038085003207341f8803f1dca02c200cc03f0016109c000801902ca05ac2458de5089603c40d980e123f603f200cc0110161001e005808b00ca00fc00580d5000e169424486f70e661b4c07791cd186a13c407885b907da047c7444007801600fc06a806d0032073411c87330da6338c07780b1028a0f4400381fa807f002c00c803f055a20ea01fc04124aa059402980b3014246340f481cd11aa3b5401f4053947e010492a816500e246dc39486070602093c393860502d6015c2b581ed039a00040f4848b1bd212ac0198053079232ac6008603041e0c8c3164071808249540b2846d08ea11c479880a3039a00041f681e901ae3172020c53300ae006405c82ad107607b407980b5047211d43978601203623f42a3813721b21bb447f84f1008201c2079c0b9010a008c29980191206017c01f905306f2318c391871d12621afc78685971daa0734760891b07da103c47184f11e7e14440b44057820e002c079812100ae06a41318e20820f021403640f380da021403681210032041c177816502d607a46dd81cd091e03ca083c83b0352098c714922b0e223fd4059826d023a3664713810709463892079c0f307e20b3c3a540f381fa4cfc080405782424954a4e40198016015c479813d01e600641e884750f0a048a09ec0f30b36166405982d311d1015e2a880f30a6604f41fd88e502da073422a803100ae13c42cd816882db03cc23a87e0827b23a40b681cd01e6166409e80ec82db533c0b6871d1d9a02f477483ff11cd05b647480f327a6034a0b4c6f52071059e0a8846682bb01e4011415b85b202ca0abc4f3100a3d6441c411389e200c2069cafb015f00645a780af01a62d242cb93f481a700645a780af01a6141456040d3815e044c09b8a110a82034c13a802b00322d3c5a384891e361cbc30091ab11c9044e0698019169e169c05783b1022643642788533047a526431f812f033e093c2b681ed27f24524124411380322d3c1d88a111ee61cbc30080af168e20a447240d3968200645a780af11ca2d1c2468f1b08f2104a047c1a10ab6023a00ccb47003200ac089898b015e23bc06980148033044c00c8ec301a602f2089c8e5022601240698156822700ac057801101a62d0400a881b168d034e06980af07da0034769811281a702bc0698ac0822710ec01884f100562d1c4728afb08f246dc39286d3149a2d04008898b0d9205ac8fd40d3a3161ca43038efd15f500c62de803d0b6d00661bc815b00622d54122801901a62d1c2cc847b0fb900c60ae815b06f200c4089848f131e04d4066898b0b321f74091411382262d045a8812308ea))) (q (q (ReplayFast.packedGroup 6 0x3600380a30002325460c9225011900260008009001a00540428017012200da00bc091025d005600082e90012041a006c009058a041a004c00105de002404d8127007a0bbc1318043024200a46cc40098002010c008800900da10ec1f68039007a0f6c033802902b10026177826300860044090806d007a01340148d9913be200440d8a3f04bd00060008043010a00640048001008600344ba918b0e4619ac4c48015003e26fa00ac0190002010c006800912ea26248c587230cd6166c0a5914f03061c9436986e70f1214cc1fd801502ca03ac00b89cf030a00ac0be89d3009e13cc1c291af00420c1c2b9806f04b61a1a015c00d0002010c00489750032462c39187250da62624802895f0b3619ac8a781830296039c00a8017139e12c415a871d0b8206ac81484f10a720c5c93389c523fe0f9c211816b0b6a36ba010c01902ae09a200bc4f71b2213c44e989a7100a09a200ac00902b9003613480190a660024006859b12c24b94022872e801b00640008043010a09a42a8853329120f7c38e8ecd25ca25fc009812a80030024000808500c90006000801504d20064004800112c6462c39286d30aaa0954a0d80d280130004010800d13360064004899520361c9436980d30246155412a941b04d10026000802112ee002427890d9002e09a40008021001a266c00c813501a6048c1e881bc80130004010800d1336002400c85c100560ec427c8137002e095c09a80d3236e303c09180610e4900ae0008021001a266c1508014801b1794006402180860036004816502860214038400980120dd4006808508da000400c91b70e52181c9ab8014801b002467194a70b26012a004c00100120594006801504d2011c00c40158246034a006c00100122644134846d00321f844cd400984ee000a000c019058a0004004800d289a1a2c050816b1dfa027409d400d800200644b0800d13121d6c4bf803f02550036162800d12fe09a4031812a801b00044b080190a66462c03f87250e3a003435a86d31e1a154c38889530ad6215c28a8269090e50d41e784f107520ca419684e9130900060008015147e25fa00ac269003200240178017080a000400a85cd0e461afc4be840b062e42b40288108802b00ec0b2400182ca00bc00b8009080a00649718001002a3b4451f802a8003006497185cd0e4a1b9c5bf8057000201044df805d0992060c010851d017a119a000c05909e2000202ec1df0081000651f80010061016600c85cd0e3a3c3479f85110a1a00640b4826880af151c8568193062e0082020c01902122dfc4e74009803200bc00b8041001216042bd92d523c21c742e7814302c9010600c85990b36165c0178017008225f44dc8969026e26ec58389590ad64d02020c0190b36165c0178017058a10144b7854704d22594299843b055a018c23a803112a225ac2e784f903da1bb4392897120d60032010c71d1e1a3cfc28684810e52181c38e8f0d0e4a1aac79f81e10a2a0e5c041818a801300642cd85971312273c4ba8547215a436409b89a702ca0c5c27889d3083e1204150872512be1aac0f68009004100be00c81e504d200bc02b89891e7e1a1439486eb1052010202bc01904d2015c2bd858123c21c74414816480af0064407872f05f600348488f4b0e3a3c3476a805f0b0d00be00c8269005e11b4375871d1e1a3fcc2a082570e4a1b4c11a8128805f09a40ff82c50032015c090816b0e3100660828019015a286401740218dda003200cc019266202fc08282b5059600ba00cc021003100de0218073006e01560428022806f010c16c815505b2010c01b883b05b246e438e87291d9a181c972933d00a9010e3a4809d04ca010c175883b02d60f6c45d805d0be2059c116814f0a3a099c00181b300fa0f7416b805900f609a202ec16b1bc1016609f92ab0185010e021822f231e31c4131805923324cc43a487c1011609a402e8093022e17c425f808904361bca045c22f0086098c8cc81f11082065416a82670115024e998912d0126099c0ee85bc812704e4417827f0221010e12a80428117000c1ee4043811605240b580431a82022a021c08b029205ac2a5809500ba010c04980f6812b0524364409398d20542045c08b0e921554134816508f205ac04982671b31024e8db83d703f9022e2f28749005d01668498eeb0bee0bb4045809304d2037402e805881270244005822f04aa1f941b5802308da3eec10c80c0812308bc0994017802e02b2047c0d7053101e6287803080c7516c22a870d00f20a4486d8447101215ac1bc89e7183a0562009c3f108aa16ec3708063002501e61788fc7052101be1a883590a71016e193800680b3033c062808f01b5014e67a8150808b18048d582fc805f0364010c26900420f4405b40218042042c05b85350d2500862b590e3020a0334010812b01d209cc2e280b70ad6046c00085ad07d209a42258331013e00c427884f901921acc402800d0dfa0de433e8c1d005d008608294a5007e046c2d68001016e00341e680cd04e615ac13483db090e008406480a50cea00c4278828b0df61abc037832909de067c15884311d5500fea528290805f3fcc056402182261aca006c10d04d2008402289ab001a26d4076847513390036017800d07da1b8401f8966808b00840068269021a01147c0899d050a255c23a8784808b) (ReplayFast.packedGroup 4 0x1c00980090022010c00680df244249640928773006a167c04783631a7636d2004c043001a05240048db10027001c0968055003e1b62007c29303661ae2005d19f147202140028011250201aa003c00700aa010c055800c800f001c02a8043001a08dc00d8081001d001e005805500860034003803d05520a8c0bc801c80170154021800d000602f42c9843b0062108c10582a9007a001e02193c30bee052400440018042001c021800100260ba441d8097001600644718023200a056a00cc00b000e0084000801305d2009404b400b800e010c06a82390e661b4c000801305d220ec12a8555028a03bc2bb83d10015004e02d80018026001c021800b0002079c492400180160004245816b004237c2009c0131daa02c2009c0190042004c00340198a66002c01080190052246c2e980230e52181c3cb80b31dfa238a014c0070a66002c01082390e5e18042e98087004b08c40ad802280430064042401d8b2609ec115401782ce00840b5802906f2148c28e801d0002005c25f8ea5048601f41238089029e00948828084804b0dfc295851d001a048411392f9053e009407240298042084c000402181c6436c1bc81191fb201e4095401f8086101400640198086001a00bc66f02c20002006c0a1002e00346dd80178b2a001a00ac43b0b75)) (q (ReplayFast.packedGroup 3 0xb2007c22101e900260078043000e005c090804d0022099c024816300260024108822107b6328c2f880330a59002600b8049001e057c071804d0022001c1338a3f00120452009c017000e013400882670281003e00b804d0022001c1338077001a009c063849f0c110036003814f0005002691080690195001e11680070012003c006400980aa005c00380190b7a004c008804d001248bc0a34009809a00440218007002a00642de80130012006c00e857502b1007600880770086003404784170b09006e008804301be03e4034804d00ee056402983dc803310ec14440158b7600541444009809a004c00283cf02be) (ReplayFast.packedGroup 2 0x80170012164c0028049000e02140018593001616e42dd83830a5201d406882a480170a7429493ad00e900268fb814f000d001600680050a46059a002c0170012001c024800501ae0fb43604005800e010c00b81210012003c2f9919f00224a0402682671472001400583cf093e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27852 : (runProg 6 (evenMask 217) (s27852,get4 s27852 0) p27852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h31 h32 h56 h64 h77 h78 h91 h96 h102 h109 h111 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s27852 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4342 u91 91) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1079,(R (R Z5090 u91 91) u102 102),Z1079,Z1079⟩,⟨Z2145,(R Z6453 u30 30),Z2145,Z2145⟩,⟨Z3331,(R (R Z7530 u30 30) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4739 u78 78) u102 102),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R Z1282 u91 91),Z5233,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2368,(R (R Z6923 u31 31) u77 77),Z2368,Z2368⟩,⟨Z3594,(R (R Z7758 u30 30) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z503,(R (R Z4847 u78 78) u102 102),Z503,Z503⟩,⟨(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R Z5422 u91 91),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1630 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2707 124),(R Z7169 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3829⟩,⟨⟨Z859,(R (R Z4959 u91 91) u112 112),Z859,Z859⟩,⟨Z1928,Z5580,Z1928,Z1928⟩,⟨(R u57 Z2918 57),(R Z7403 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4402,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1122,(R (R Z5131 u102 102) u112 112),Z1122,Z1122⟩,⟨(R Z2185 u122 122),(R Z6749 u16 16),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3384,(R (R Z7643 u30 30) u31 31),Z3384,Z3384⟩⟩,⟨⟨Z323,(R (R Z4761 u78 78) u112 112),Z323,Z323⟩,⟨(R Z1336 u122 122),Z5271,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2456,(R Z7021 u64 64),Z2456,Z2456⟩,⟨Z3647,(R Z7822 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z560 4),(R Z4871 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u102 102),(R Z5463 u91 91),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u117 Z2742 117),(R (R Z7201 u16 16) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨Z935,(R Z4993 u102 102),Z935,Z935⟩,⟨Z1984,(R Z5679 u102 102),Z1984,Z1984⟩,⟨(R u57 Z2956 57),(R Z7430 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4154⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4528 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,Z5164,Z1162,Z1162⟩,⟨(R (R Z2236 u111 111) u123 123),(R (R Z6792 u16 16) u64 64),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3446,Z7674,Z3446,Z3446⟩⟩,⟨⟨(R u68 Z366 68),(R Z4785 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1436 124),(R Z5328 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2576,(R Z7077 u16 16),Z2576,Z2576⟩,Z3712⟩,⟨⟨Z661,(R Z4909 u102 102),Z661,Z661⟩,⟨Z1815,(R Z5521 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2762 53),(R (R Z7295 u16 16) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z980 4),(R Z5022 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2026,(R Z5733 u112 112),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7456 u16 16) u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4218⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1229 u96 96),(R (R Z5210 u91 91) u102 102),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u109 Z2326 109),(R Z6860 u111 111),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3534,Z7710,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4811 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5371,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2645,Z7124,Z2645,Z2645⟩,Z3764⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R Z4937 u91 91),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u68 Z1853 68),Z5545,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2822 53),(R (R Z7356 u30 30) u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4014 u78 78)⟩,⟨⟨Z1023,Z5063,Z1023,Z1023⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z5797 u112 112),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R Z7478 u16 16) u64 64),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4362 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R Z5095 u91 91) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2154,(R Z6545 u30 30),Z2154,Z2154⟩,⟨Z3341,Z7572,Z3341,Z3341⟩⟩,⟨⟨Z250,(R (R Z4744 u78 78) u112 112),Z250,Z250⟩,⟨Z1302,(R Z5249 u102 102),Z1302,Z1302⟩,⟨Z2407,(R (R Z6937 u16 16) u31 31),Z2407,Z2407⟩,⟨Z3614,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z517,(R (R Z4852 u78 78) u112 112),Z517,Z517⟩,⟨(R u65 Z1689 65),(R Z5429 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),(R Z7189 u16 16),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3833⟩,⟨⟨Z885,(R Z4965 u91 91),Z885,Z885⟩,⟨Z1937,(R Z5661 u102 102),Z1937,Z1937⟩,⟨(R u57 Z2927 57),(R (R Z7410 u16 16) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4119⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4420,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1126,(R Z5137 u102 102),Z1126,Z1126⟩,⟨Z2190,(R Z6779 u16 16),Z2190,Z2190⟩,⟨Z3412,(R (R Z7649 u30 30) u111 111),Z3412,Z3412⟩⟩,⟨⟨Z330,(R Z4767 u78 78),Z330,Z330⟩,⟨(R Z1340 u122 122),(R Z5278 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z7035 u64 64) u111 111),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3674,Z7833,Z3674,Z3674⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4884 u78 78) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1765,(R Z5475 u91 91),Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7232,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩,⟨⟨Z947,Z5002,Z947,Z947⟩,⟨Z1998,(R (R Z5692 u102 102) u112 112),Z1998,Z1998⟩,⟨(R u57 Z3013 57),(R Z7438 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4550,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,(R Z5177 u112 112),Z1177,Z1177⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨Z3488,Z7678,Z3488,Z3488⟩⟩,⟨⟨(R u68 Z373 68),(R Z4790 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5335,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2585,(R (R Z7081 u16 16) u64 64),Z2585,Z2585⟩,Z3721⟩,⟨⟨Z705,(R Z4914 u112 112),Z705,Z705⟩,⟨(R u4 Z1822 4),(R Z5526 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2788 117),(R (R Z7299 u16 16) u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u4 Z989 4),(R Z5040 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨(R Z3179 u64 64),(R Z7462 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4672 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5215 u91 91) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z6871 u111 111),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨Z3563,Z7728,Z3563,Z3563⟩⟩,⟨⟨Z446,(R Z4816 u78 78),Z446,Z446⟩,⟨Z1593,(R Z5383 u112 112),Z1593,Z1593⟩,⟨(R Z2660 u123 123),(R (R Z7136 u30 30) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3782⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4942,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1860 68),(R Z5552 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2846 117),(R (R (R Z7367 u31 31) u77 77) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u53 Z1041 53),Z5068,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2086 57),Z5816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7483 u16 16) u111 111),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩,Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R Z5103 u102 102),Z1110,Z1110⟩,⟨Z2163,(R Z6710 u64 64),Z2163,Z2163⟩,⟨Z3355,(R (R Z7596 u30 30) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4750 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1316,(R Z5257 u102 102),Z1316,Z1316⟩,⟨Z2411,(R (R Z6943 u16 16) u111 111),Z2411,Z2411⟩,⟨Z3618,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3618,Z3618⟩⟩,⟨⟨(R Z540 u91 91),(R Z4858 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1700 65),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R (R Z7193 u16 16) u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3840⟩,⟨⟨Z901,Z4970,Z901,Z901⟩,⟨Z1946,(R Z5666 u102 102),Z1946,Z1946⟩,⟨(R u121 Z2943 121),(R (R Z7420 u16 16) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4480 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1132,Z5142,Z1132,Z1132⟩,⟨Z2198,(R (R Z6783 u16 16) u30 30),Z2198,Z2198⟩,⟨Z3422,(R Z7653 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4772 u78 78) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),(R Z5292 u112 112),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7067 u64 64) u77 77),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3682,(R Z7839 u64 64),Z3682,Z3682⟩⟩,⟨⟨(R u68 Z587 68),(R Z4893 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1788,(R (R Z5488 u91 91) u112 112),Z1788,Z1788⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7259 u31 31),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3883⟩,⟨⟨Z966,Z5007,Z966,Z966⟩,⟨Z2003,(R Z5710 u112 112),Z2003,Z2003⟩,⟨(R u124 Z3096 124),(R (R (R Z7444 u16 16) u30 30) u31 31),(R u124 Z3096 124),(R u124 Z3096 124)⟩,Z4190⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4564 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1184 32),(R Z5196 u102 102),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2266 u60 60),Z6833,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,(R Z7684 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z384,(R Z4798 u78 78),Z384,Z384⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z5353 u102 102),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R Z2608 u122 122),(R Z7108 u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3754⟩,⟨⟨Z723,Z4921,Z723,Z723⟩,⟨(R u4 Z1831 4),Z5532,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R (R Z7304 u16 16) u77 77) u111 111),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨(R u68 Z1004 68),Z5049,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u56 Z2044 56),(R Z5768 u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3183 u30 30),(R (R Z7467 u16 16) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4702,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R Z5221 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2360,(R (R Z6882 u64 64) u111 111),Z2360,Z2360⟩,⟨Z3574,(R Z7742 u30 30),Z3574,Z3574⟩⟩,⟨⟨Z461,(R Z4824 u78 78),Z461,Z461⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5401 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2666,Z7148,Z2666,Z2666⟩,Z3789⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4947,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7387 u64 64) u77 77),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5074,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5845 u112 112),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3246,(R (R (R Z7487 u16 16) u64 64) u111 111),Z3246,Z3246⟩,(R (R Z4322 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4388,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,Z5110,Z1116,Z1116⟩,⟨Z2173,(R Z6738 u30 30),Z2173,Z2173⟩,⟨Z3373,(R Z7634 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z303,(R (R Z4756 u78 78) u102 102),Z303,Z303⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨Z2421,(R Z6981 u64 64),Z2421,Z2421⟩,⟨Z3635,(R Z7814 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z545 u91 91),(R Z4866 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1724,(R Z5455 u91 91),Z1724,Z1724⟩,⟨(R u117 Z2737 117),(R Z7197 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩,⟨⟨Z914,Z4977,Z914,Z914⟩,⟨Z1950,(R (R Z5673 u102 102) u112 112),Z1950,Z1950⟩,⟨(R u57 Z2952 57),(R (R Z7424 u16 16) u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4144 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4514,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1153 u31 31),Z5151,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2217,(R Z6788 u16 16),Z2217,Z2217⟩,⟨Z3428,Z7661,Z3428,Z3428⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4777 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1400 32),Z5301,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7072 u16 16) u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨Z602,Z4904,Z602,Z602⟩,⟨Z1803,(R Z5497 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2758 53),(R Z7280 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3974 u78 78)⟩,⟨⟨Z970,Z5015,Z970,Z970⟩,⟨Z2010,Z5719,Z2010,Z2010⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7449 u16 16) u30 30),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,Z4199⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4594 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5203,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u124 Z2278 124),(R (R Z6847 u30 30) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3528,(R Z7699 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4804 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1531,(R Z5361 u102 102),Z1531,Z1531⟩,⟨Z2623,(R Z7117 u64 64),Z2623,Z2623⟩,Z3760⟩,⟨⟨Z739,Z4927,Z739,Z739⟩,⟨(R u4 Z1837 4),Z5540,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2818 53),(R (R Z7333 u30 30) u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4007 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5058 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,Z5778,Z2052,Z2052⟩,⟨Z3200,(R Z7474 u16 16),Z3200,Z3200⟩,(R Z4267 u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4734 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),Z5226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2364,(R Z6902 u16 16),Z2364,Z2364⟩,⟨Z3586,(R Z7754 u30 30),Z3586,Z3586⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4840 u78 78) u102 102),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5417,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2694 124),Z7159,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R (R Z4954 u91 91) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5571 u112 112),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7397 u64 64) u77 77),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩,Z4080⟩,⟨⟨(R u117 Z1065 117),(R Z5081 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5983,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7504,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩,(R Z4328 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4346 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1088,(R Z5091 u91 91),Z1088,Z1088⟩,⟨Z2147,(R Z6481 u111 111),Z2147,Z2147⟩,⟨Z3333,(R Z7563 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z228,(R Z4740 u78 78),Z228,Z228⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨(R u109 Z2380 109),(R Z6928 u77 77),(R u109 Z2380 109),(R u109 Z2380 109)⟩,⟨Z3595,(R (R Z7762 u30 30) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z512,(R (R Z4848 u78 78) u102 102),Z512,Z512⟩,⟨Z1659,(R (R Z5424 u91 91) u112 112),Z1659,Z1659⟩,⟨(R Z2715 u120 120),(R Z7172 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3830⟩,⟨⟨Z864,(R Z4960 u91 91),Z864,Z864⟩,⟨Z1931,(R Z5653 u102 102),Z1931,Z1931⟩,⟨(R u57 Z2920 57),(R Z7405 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z5132 u102 102),Z1123,Z1123⟩,⟨(R Z2186 u122 122),(R (R Z6764 u16 16) u77 77),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3385,(R Z7644 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z327,(R Z4762 u78 78),Z327,Z327⟩,⟨(R Z1337 u122 122),Z5272,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2459,Z7023,Z2459,Z2459⟩,⟨Z3651,(R Z7824 u111 111),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z566 4),(R Z4874 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1761 u102 102),(R (R Z5466 u91 91) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2744 117),Z7220,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩,⟨⟨Z938,(R (R Z4995 u102 102) u112 112),Z938,Z938⟩,⟨Z1986,(R (R Z5687 u102 102) u112 112),Z1986,Z1986⟩,⟨(R u57 Z3010 57),(R (R Z7431 u16 16) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4536,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R Z5172 u112 112),Z1163,Z1163⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6796 u30 30),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3456,(R Z7675 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4787 u78 78) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5329,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2581,(R Z7078 u16 16),Z2581,Z2581⟩,Z3713⟩,⟨⟨Z670,Z4910,Z670,Z670⟩,⟨Z1816,(R Z5522 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2763 53),(R (R Z7296 u16 16) u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u4 Z984 4),Z5027,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2027 u111 111),(R Z5736 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7457 u16 16) u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4654 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5211 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z6862 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3536,Z7719,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4812 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5372,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2646,Z7126,Z2646,Z2646⟩,Z3776⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z4938,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u68 Z1854 68),Z5546,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),(R (R (R Z7359 u30 30) u77 77) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4015 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z5064,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5800 u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7479 u16 16),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4366 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R Z5096 u91 91),Z1103,Z1103⟩,⟨Z2157,(R Z6546 u30 30),Z2157,Z2157⟩,⟨Z3351,Z7576,Z3351,Z3351⟩⟩,⟨⟨Z251,(R Z4745 u78 78),Z251,Z251⟩,⟨(R Z1310 u30 30),(R (R Z5251 u102 102) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2408,(R Z6938 u16 16),Z2408,Z2408⟩,⟨Z3615,(R (R Z7768 u30 30) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z523,(R Z4853 u78 78),Z523,Z523⟩,⟨(R u65 Z1692 65),(R (R Z5443 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z7190 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3835⟩,⟨⟨Z887,(R Z4967 u102 102),Z887,Z887⟩,⟨Z1939,(R Z5662 u102 102),Z1939,Z1939⟩,⟨(R u57 Z2928 57),(R Z7412 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4472 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1127,Z5138,Z1127,Z1127⟩,⟨Z2194,(R Z6780 u16 16),Z2194,Z2194⟩,⟨Z3413,(R Z7650 u30 30),Z3413,Z3413⟩⟩,⟨⟨Z332,(R Z4768 u78 78),Z332,Z332⟩,⟨Z1349,Z5279,Z1349,Z1349⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7038 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3675,(R Z7834 u111 111),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4887 u78 78) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1770,(R Z5476 u91 91),Z1770,Z1770⟩,⟨(R u117 Z2751 117),(R Z7237 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩,⟨⟨Z950,Z5003,Z950,Z950⟩,⟨Z2000,(R Z5696 u102 102),Z2000,Z2000⟩,⟨(R u57 Z3014 57),(R Z7440 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4552,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,Z5181,Z1178,Z1178⟩,⟨Z2243,(R Z6828 u64 64),Z2243,Z2243⟩,⟨Z3489,(R Z7679 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4792 u78 78) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5338,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2598,Z7083,Z2598,Z2598⟩,Z3725⟩,⟨⟨Z716,Z4915,Z716,Z716⟩,⟨(R u4 Z1825 4),(R Z5527 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7301 u16 16) u77 77),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R u4 Z990 4),(R Z5041 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2032,Z5752,Z2032,Z2032⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7464 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4686,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5216 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z6873 u64 64),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨Z3566,(R Z7729 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z452,(R Z4817 u78 78),Z452,Z452⟩,⟨Z1594,Z5388,Z1594,Z1594⟩,⟨(R Z2661 u123 123),(R Z7141 u31 31),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3784⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4943,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1862 68),Z5553,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2847 117),(R (R (R Z7369 u31 31) u64 64) u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u53 Z1043 53),Z5071,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2112 121),(R Z5838 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7484 u16 16),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,Z5105,Z1113,Z1113⟩,⟨Z2164,(R Z6716 u16 16),Z2164,Z2164⟩,⟨Z3357,(R Z7599 u31 31),Z3357,Z3357⟩⟩,⟨⟨Z281,(R Z4751 u78 78),Z281,Z281⟩,⟨Z1317,Z5258,Z1317,Z1317⟩,⟨Z2418,(R (R Z6945 u16 16) u64 64),Z2418,Z2418⟩,⟨Z3619,(R Z7805 u111 111),Z3619,Z3619⟩⟩,⟨⟨Z541,(R Z4859 u78 78),Z541,Z541⟩,⟨(R u65 Z1703 65),(R (R Z5448 u91 91) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R Z7194 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3841⟩,⟨⟨Z908,(R Z4972 u112 112),Z908,Z908⟩,⟨Z1947,(R Z5667 u102 102),Z1947,Z1947⟩,⟨(R u121 Z2944 121),(R Z7421 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4141 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4488 u102 102) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z5147,Z1135,Z1135⟩,⟨Z2207,(R (R Z6784 u16 16) u31 31),Z2207,Z2207⟩,⟨Z3424,(R Z7655 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z340 4),(R Z4773 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1394,(R Z5293 u112 112),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7068 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3683,(R (R Z7841 u64 64) u111 111),Z3683,Z3683⟩⟩,⟨⟨(R u68 Z589 68),(R Z4896 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1790,(R (R Z5489 u91 91) u112 112),Z1790,Z1790⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7262 u31 31) u111 111),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3884⟩,⟨⟨(R Z967 u91 91),Z5010,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2004,Z5715,Z2004,Z2004⟩,⟨(R u124 Z3097 124),(R (R Z7445 u16 16) u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4566,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u56 Z1186 56),Z5198,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2267 u60 60),(R Z6840 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3501,(R (R Z7686 u64 64) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z387,(R (R Z4799 u78 78) u91 91),Z387,Z387⟩,⟨(R (R Z1497 u77 77) u125 125),(R Z5354 u102 102),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R Z2610 u122 122),(R Z7109 u31 31),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩,⟨⟨(R (R Z730 u16 16) u31 31),(R Z4922 u91 91),(R (R Z730 u16 16) u31 31),(R (R Z730 u16 16) u31 31)⟩,⟨(R u4 Z1833 4),Z5533,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7305 u16 16) u77 77),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,(R (R Z4004 u78 78) u102 102)⟩,⟨⟨(R u68 Z1006 68),Z5050,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u56 Z2046 56),(R Z5769 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7468 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4706,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1248 57),(R Z5223 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2361,(R Z6883 u64 64),Z2361,Z2361⟩,⟨Z3575,(R (R Z7747 u30 30) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z462,(R Z4825 u78 78),Z462,Z462⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5402 u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u56 Z2667 56),Z7150,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R Z5566 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u56 Z2881 56) u64 64),(R (R Z7392 u77 77) u111 111),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,(R Z4048 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z5076 u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2123 121),(R Z5846 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z7488 u16 16) u64 64),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,(R (R Z4323 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4394 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,(R Z5127 u102 102),Z1117,Z1117⟩,⟨Z2175,Z6740,Z2175,Z2175⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨Z304,(R Z4757 u78 78),Z304,Z304⟩,⟨Z1325,Z5266,Z1325,Z1325⟩,⟨(R Z2423 u45 45),(R Z6995 u30 30),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3641,(R Z7817 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z548 4),(R Z4867 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,(R (R Z5457 u91 91) u112 112),Z1729,Z1729⟩,⟨(R u117 Z2738 117),(R Z7198 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩,⟨⟨Z915,Z4978,Z915,Z915⟩,⟨Z1977,(R Z5674 u102 102),Z1977,Z1977⟩,⟨(R u57 Z2953 57),(R (R Z7425 u16 16) u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4146⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4518,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1154 u31 31),Z5156,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2219,(R Z6789 u16 16),Z2219,Z2219⟩,⟨Z3430,(R Z7666 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z353 4),(R Z4778 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1406 32),Z5305,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7073 u16 16) u31 31),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3707⟩,⟨⟨(R Z621 u45 45),Z4905,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1808,(R Z5498 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2759 53),(R Z7282 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3976 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5016,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2013,Z5723,Z2013,Z2013⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R (R Z7450 u16 16) u30 30) u111 111),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4604,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5206,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u124 Z2282 124),(R Z6852 u31 31),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3530,Z7706,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1533,(R Z5362 u102 102),Z1533,Z1533⟩,⟨Z2634,(R Z7118 u30 30),Z2634,Z2634⟩,Z3761⟩,⟨⟨Z748,(R Z4930 u112 112),Z748,Z748⟩,⟨(R u4 Z1838 4),Z5541,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2819 53),(R Z7339 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4010 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5059,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z5782,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨Z3204,(R Z7475 u16 16),Z3204,Z3204⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4735 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z5228 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2365,(R Z6908 u31 31),Z2365,Z2365⟩,⟨Z3589,(R Z7755 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4842 u78 78) u102 102) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R (R Z5419 u91 91) u102 102),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u16 16) u30 30) u31 31) 32)⟩,⟨(R u124 Z2700 124),(R Z7162 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3826⟩,⟨⟨(R u65 Z849 65),(R Z4955 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1913 117),Z5572,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z7399 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4082⟩,⟨⟨(R u117 Z1067 117),Z5082,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2136,(R Z6129 u30 30),Z2136,Z2136⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),Z7508,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,(R Z4330 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4350 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u30 30),(R Z5092 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2149,(R Z6490 u64 64),Z2149,Z2149⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩,⟨⟨Z248,(R Z4741 u78 78),Z248,Z248⟩,⟨Z1290,(R Z5247 u102 102),Z1290,Z1290⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z6934 u16 16),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3596,(R (R Z7765 u30 30) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z514,(R Z4849 u78 78),Z514,Z514⟩,⟨(R u1 Z1663 1),(R Z5425 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R (R Z7173 u16 16) u77 77),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3831⟩,⟨⟨Z879,(R Z4961 u91 91),Z879,Z879⟩,⟨Z1933,(R Z5654 u102 102),Z1933,Z1933⟩,⟨(R u57 Z2921 57),(R Z7407 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,(R Z5133 u102 102),Z1124,Z1124⟩,⟨(R Z2187 u122 122),(R (R Z6776 u77 77) u111 111),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3386,(R Z7646 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z328,(R Z4763 u78 78),Z328,Z328⟩,⟨(R Z1338 u122 122),Z5275,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2465,(R Z7026 u64 64),Z2465,Z2465⟩,⟨Z3671,(R Z7826 u64 64),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z574 68),(R Z4875 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1763 u102 102),(R Z5472 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2745 117),(R Z7229 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩,⟨⟨Z940,(R Z5000 u102 102),Z940,Z940⟩,⟨Z1992,(R (R Z5688 u102 102) u112 112),Z1992,Z1992⟩,⟨(R u57 Z3011 57),(R (R Z7433 u16 16) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4546,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1164,(R Z5173 u112 112),Z1164,Z1164⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6819 u30 30),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3458,Z7676,Z3458,Z3458⟩⟩,⟨⟨(R u68 Z371 68),(R Z4788 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,Z5331,Z1447,Z1447⟩,⟨Z2582,(R (R Z7079 u16 16) u111 111),Z2582,Z2582⟩,Z3715⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z4911,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1817,(R Z5523 u102 102),Z1817,Z1817⟩,⟨(R u117 Z2784 117),(R (R (R Z7297 u16 16) u30 30) u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5028,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2028 u111 111),(R Z5737 u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7458 u16 16) u31 31) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4666 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u120 120),(R Z5212 u91 91),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),Z6869,(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3539,(R Z7720 u111 111),Z3539,Z3539⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4814 u78 78) u102 102),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5375 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2649,(R Z7131 u30 30),Z2649,Z2649⟩,Z3778⟩,⟨⟨(R (R Z757 u77 77) u111 111),(R Z4940 u102 102),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u68 Z1857 68),Z5549,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),(R (R (R Z7361 u30 30) u64 64) u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨(R u53 Z1032 53),(R Z5066 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z5801 u112 112),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨Z3211,(R (R Z7480 u16 16) u111 111),Z3211,Z3211⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R Z5100 u91 91),Z1104,Z1104⟩,⟨Z2159,(R Z6670 u64 64),Z2159,Z2159⟩,⟨Z3352,(R Z7577 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4746 u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1311 u30 30),(R Z5253 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2409,(R Z6940 u16 16),Z2409,Z2409⟩,⟨Z3616,(R (R Z7784 u31 31) u111 111),Z3616,Z3616⟩⟩,⟨⟨Z526,(R Z4854 u78 78),Z526,Z526⟩,⟨(R u65 Z1694 65),(R (R Z5444 u91 91) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R Z7191 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3837⟩,⟨⟨Z895,Z4968,Z895,Z895⟩,⟨Z1942,(R Z5663 u102 102),Z1942,Z1942⟩,⟨(R u57 Z2929 57),(R Z7416 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4474 u102 102),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1128,Z5139,Z1128,Z1128⟩,⟨Z2195,(R Z6781 u16 16),Z2195,Z2195⟩,⟨Z3415,(R (R Z7651 u30 30) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z333,(R (R Z4769 u78 78) u91 91),Z333,Z333⟩,⟨(R Z1363 u31 31),Z5283,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7053 u16 16) u77 77),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3677,(R Z7836 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4888 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1782,(R Z5479 u91 91),Z1782,Z1782⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7251 u30 30),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3881⟩,⟨⟨Z956,(R Z5005 u112 112),Z956,Z956⟩,⟨Z2001,(R Z5707 u102 102),Z2001,Z2001⟩,⟨(R u57 Z3015 57),(R Z7442 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4554,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z5182,Z1179,Z1179⟩,⟨Z2247,(R Z6829 u30 30),Z2247,Z2247⟩,⟨Z3493,(R Z7681 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u68 Z378 68),(R Z4794 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1474,Z5339,Z1474,Z1474⟩,⟨Z2602,(R Z7085 u30 30),Z2602,Z2602⟩,Z3729⟩,⟨⟨Z718,Z4919,Z718,Z718⟩,⟨(R u4 Z1827 4),(R Z5530 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2806,(R (R Z7302 u16 16) u77 77),Z2806,Z2806⟩,(R Z3994 u78 78)⟩,⟨⟨(R u68 Z999 68),Z5045,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u56 Z2033 56),(R Z5754 u112 112),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7465 u16 16) u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4690,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,(R Z5217 u91 91),Z1235,Z1235⟩,⟨Z2348,(R Z6878 u111 111),Z2348,Z2348⟩,⟨Z3568,(R (R Z7733 u30 30) u31 31),Z3568,Z3568⟩⟩,⟨⟨Z456,(R (R Z4819 u78 78) u112 112),Z456,Z456⟩,⟨Z1595,Z5389,Z1595,Z1595⟩,⟨(R Z2663 u123 123),(R (R Z7144 u31 31) u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3786⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4945 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1863 68),Z5554,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2848 117),(R Z7383 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4030 u78 78)⟩,⟨⟨(R u117 Z1053 117),Z5072,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5841 u112 112),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7485 u16 16) u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩,(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z2166,Z6727,Z2166,Z2166⟩,⟨Z3359,Z7619,Z3359,Z3359⟩⟩,⟨⟨Z301,(R Z4752 u78 78),Z301,Z301⟩,⟨Z1319,Z5259,Z1319,Z1319⟩,⟨Z2419,Z6964,Z2419,Z2419⟩,⟨Z3620,(R Z7807 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4861 u78 78) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1706,(R (R Z5452 u91 91) u102 102),Z1706,Z1706⟩,⟨(R u53 Z2735 53),(R Z7195 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩,⟨⟨Z911,Z4973,Z911,Z911⟩,⟨Z1948,(R Z5670 u102 102),Z1948,Z1948⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z7422 u16 16) u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4506 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1150 u31 31),Z5148,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2212,(R Z6785 u16 16),Z2212,Z2212⟩,⟨Z3425,(R (R Z7657 u31 31) u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z341 4),(R Z4774 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1395 32),(R Z5296 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7070 u16 16),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3684,(R Z7843 u111 111),Z3684,Z3684⟩⟩,⟨⟨(R u68 Z590 68),(R Z4897 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1797,(R (R Z5492 u91 91) u112 112),Z1797,Z1797⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z7275 u111 111),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3885⟩,⟨⟨(R Z968 u91 91),Z5011,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2007,Z5716,Z2007,Z2007⟩,⟨(R u124 Z3098 124),(R (R Z7447 u16 16) u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4197⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4582,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z5199,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u124 Z2271 124),(R Z6842 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3503,(R Z7691 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4801 u78 78) u91 91) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1498 u77 77) u125 125),(R (R Z5356 u102 102) u112 112),(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R Z2611 u122 122),Z7112,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3758⟩,⟨⟨Z736,Z4923,Z736,Z736⟩,⟨(R u4 Z1834 4),(R Z5535 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R (R Z7306 u16 16) u64 64) u77 77),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R Z4005 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z5056,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u56 Z2047 56),(R Z5772 u112 112),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3198,(R Z7470 u16 16),Z3198,Z3198⟩,(R Z4265 u102 102)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4730,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u57 Z1250 57),Z5224,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2362,(R Z6886 u16 16),Z2362,Z2362⟩,⟨Z3577,(R Z7748 u30 30),Z3577,Z3577⟩⟩,⟨⟨Z464,(R (R Z4838 u78 78) u102 102),Z464,Z464⟩,⟨(R (R Z1602 u91 91) u96 96),Z5407,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u56 Z2672 56),(R Z7151 u64 64),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),Z4951,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1887 53),(R Z5567 u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u56 Z2882 56),(R (R Z7394 u64 64) u77 77),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z4058⟩,⟨⟨(R u117 Z1062 117),Z5077,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),(R Z5852 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7502 u30 30),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩,(R (R Z4324 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4396 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,(R Z5128 u102 102),Z1119,Z1119⟩,⟨Z2180,(R Z6745 u111 111),Z2180,Z2180⟩,⟨Z3376,Z7641,Z3376,Z3376⟩⟩,⟨⟨Z316,(R Z4758 u78 78),Z316,Z316⟩,⟨Z1326,Z5268,Z1326,Z1326⟩,⟨(R Z2425 u45 45),(R (R Z7000 u30 30) u64 64),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4869 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1734,(R Z5458 u91 91),Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R (R Z7199 u16 16) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨Z916,(R Z4991 u102 102),Z916,Z916⟩,⟨Z1981,(R Z5675 u102 102),Z1981,Z1981⟩,⟨(R u57 Z2954 57),(R Z7428 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4520,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1155 u31 31),(R Z5158 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2224,(R (R Z6790 u16 16) u111 111),Z2224,Z2224⟩,⟨Z3441,(R Z7672 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z361 68),(R Z4782 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1418 u60 60),(R (R Z5320 u91 91) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7074 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3708⟩,⟨⟨Z657,(R Z4906 u91 91),Z657,Z657⟩,⟨Z1813,(R Z5501 u91 91),Z1813,Z1813⟩,⟨(R u53 Z2760 53),(R Z7286 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3977 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5019,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2024 u111 111),Z5724,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4614,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1209,Z5207,Z1209,Z1209⟩,⟨(R u124 Z2284 124),(R (R Z6855 u31 31) u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3531,Z7707,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4807 u78 78) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1535,Z5364,Z1535,Z1535⟩,⟨Z2635,Z7120,Z2635,Z2635⟩,Z3762⟩,⟨⟨(R Z752 u77 77),Z4935,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u68 Z1848 68),Z5542,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R (R Z7342 u64 64) u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4012 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z5061 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5788,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R Z7476 u16 16) u111 111),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4736 u78 78) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2366,(R Z6914 u111 111),Z2366,Z2366⟩,⟨Z3591,(R (R Z7756 u30 30) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4843 u78 78) u102 102),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z5420 u91 91),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2701 124),(R Z7167 u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3827⟩,⟨⟨(R u65 Z851 65),(R Z4956 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5575,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2916 57),(R Z7400 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4088⟩,⟨⟨(R u117 Z1069 117),Z5087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2141,(R (R Z6310 u16 16) u30 30),Z2141,Z2141⟩,⟨(R u124 Z3291 124),(R Z7511 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩,(R Z4334 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4352 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R Z5093 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2151,(R (R Z6533 u30 30) u31 31),Z2151,Z2151⟩,⟨Z3339,(R Z7568 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z249,(R Z4742 u78 78),Z249,Z249⟩,⟨Z1296,(R Z5248 u102 102),Z1296,Z1296⟩,⟨Z2406,(R (R Z6936 u16 16) u30 30),Z2406,Z2406⟩,⟨Z3613,(R (R Z7766 u30 30) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z515,(R Z4850 u78 78),Z515,Z515⟩,⟨(R u1 Z1668 1),(R Z5426 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u53 Z2722 53),(R (R Z7179 u31 31) u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3832⟩,⟨⟨Z882,(R Z4964 u91 91),Z882,Z882⟩,⟨Z1935,(R Z5657 u102 102),Z1935,Z1935⟩,⟨(R u57 Z2922 57),(R Z7409 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4118⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4418,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R Z5136 u102 102),Z1125,Z1125⟩,⟨Z2189,(R (R Z6778 u64 64) u77 77),Z2189,Z2189⟩,⟨Z3390,(R Z7647 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z329,(R Z4766 u78 78),Z329,Z329⟩,⟨(R Z1339 u122 122),Z5276,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2475 u64 64),(R Z7028 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3672,(R (R Z7831 u64 64) u111 111),Z3672,Z3672⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4883 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1764 u102 102),(R (R Z5474 u91 91) u112 112),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2747 117),Z7230,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩,⟨⟨Z941,(R Z5001 u102 102),Z941,Z941⟩,⟨Z1995,(R (R Z5691 u102 102) u112 112),Z1995,Z1995⟩,⟨(R u57 Z3012 57),(R (R Z7434 u16 16) u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4548,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R Z5176 u112 112),Z1172,Z1172⟩,⟨(R (R Z2241 u111 111) u123 123),Z6823,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3463,(R Z7677 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u68 Z372 68),(R Z4789 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5333 u112 112),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2583,(R Z7080 u16 16),Z2583,Z2583⟩,Z3719⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4912,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1818,(R (R Z5525 u102 102) u112 112),Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R (R (R Z7298 u16 16) u31 31) u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5036 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2029 u111 111),Z5742,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3158,(R (R (R Z7460 u16 16) u31 31) u64 64),Z3158,Z3158⟩,Z4230⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4670 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5213 u91 91),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),Z6870,(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨Z3540,Z7723,Z3540,Z3540⟩⟩,⟨⟨Z440,(R Z4815 u78 78),Z440,Z440⟩,⟨(R (R Z1552 u78 78) u96 96),Z5381,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2658,(R (R Z7134 u30 30) u111 111),Z2658,Z2658⟩,Z3780⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4941,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1859 68),Z5550,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2845 117),(R (R Z7366 u31 31) u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨(R u53 Z1038 53),Z5067,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨(R Z3232 u64 64),(R (R Z7482 u16 16) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4376 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5101 u91 91),Z1107,Z1107⟩,⟨Z2161,Z6693,Z2161,Z2161⟩,⟨Z3353,Z7586,Z3353,Z3353⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4749 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1315,(R Z5256 u102 102),Z1315,Z1315⟩,⟨Z2410,(R Z6942 u16 16),Z2410,Z2410⟩,⟨Z3617,(R (R Z7788 u31 31) u111 111),Z3617,Z3617⟩⟩,⟨⟨Z532,(R Z4857 u78 78),Z532,Z532⟩,⟨(R u65 Z1698 65),(R (R Z5445 u91 91) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),(R (R Z7192 u16 16) u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3839⟩,⟨⟨Z899,Z4969,Z899,Z899⟩,⟨Z1945,(R (R Z5665 u102 102) u112 112),Z1945,Z1945⟩,⟨(R u121 Z2942 121),(R Z7417 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4478 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R Z5141 u112 112),Z1129,Z1129⟩,⟨Z2196,(R Z6782 u16 16),Z2196,Z2196⟩,⟨Z3417,(R Z7652 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z334,(R Z4770 u78 78),Z334,Z334⟩,⟨(R Z1364 u31 31),Z5284,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z7065 u77 77) u111 111),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3680,(R Z7837 u111 111),Z3680,Z3680⟩⟩,⟨⟨(R u68 Z586 68),(R Z4892 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1787,(R Z5480 u91 91),Z1787,Z1787⟩,⟨Z2753,(R (R Z7256 u30 30) u64 64),Z2753,Z2753⟩,Z3882⟩,⟨⟨(R Z964 u91 91),Z5006,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2002,Z5708,Z2002,Z2002⟩,⟨(R u124 Z3095 124),(R (R Z7443 u16 16) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4562 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1182,(R Z5193 u91 91),Z1182,Z1182⟩,⟨Z2249,Z6831,Z2249,Z2249⟩,⟨Z3495,(R Z7682 u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z379 68),(R Z4797 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1495 u125 125),(R Z5352 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2607 u122 122),Z7093,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3732⟩,⟨⟨Z720,Z4920,Z720,Z720⟩,⟨(R u4 Z1828 4),(R Z5531 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R (R Z7303 u16 16) u77 77),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z5046,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u56 Z2038 56),Z5760,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7466 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4692,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),(R Z5220 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2359,(R Z6880 u64 64),Z2359,Z2359⟩,⟨Z3570,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3570,Z3570⟩⟩,⟨⟨Z459,(R Z4821 u78 78),Z459,Z459⟩,⟨Z1599,(R Z5398 u112 112),Z1599,Z1599⟩,⟨(R Z2665 u123 123),Z7146,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3787⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4946,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1864 68),Z5557,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 Z2878 56),(R Z7384 u77 77),(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z5073 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),(R Z5842 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3237 u31 31),(R (R Z7486 u16 16) u111 111),(R Z3237 u31 31),(R Z3237 u31 31)⟩,(R (R Z4321 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4387,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5108 u112 112),Z1115,Z1115⟩,⟨Z2169,(R Z6733 u16 16),Z2169,Z2169⟩,⟨Z3372,(R Z7620 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z302,(R (R Z4753 u78 78) u91 91),Z302,Z302⟩,⟨Z1320,(R Z5261 u112 112),Z1320,Z1320⟩,⟨Z2420,Z6976,Z2420,Z2420⟩,⟨Z3633,(R Z7812 u111 111),Z3633,Z3633⟩⟩,⟨⟨(R Z544 u91 91),(R Z4863 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1712,(R (R Z5453 u91 91) u102 102),Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R Z7196 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨Z913,Z4974,Z913,Z913⟩,⟨Z1949,(R Z5671 u102 102),Z1949,Z1949⟩,⟨(R u57 Z2951 57),(R Z7423 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4143 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4510 u102 102),Z88,Z88⟩,⟨(R Z1151 u31 31),(R Z5150 u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2215,(R Z6787 u16 16),Z2215,Z2215⟩,⟨Z3427,(R (R Z7659 u31 31) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z346 4),(R Z4775 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1399 32),(R Z5297 u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7071 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3686,(R (R Z7847 u64 64) u111 111),Z3686,Z3686⟩⟩,⟨⟨(R u68 Z592 68),(R Z4903 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1802,(R (R Z5493 u91 91) u112 112),Z1802,Z1802⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7279,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3886⟩,⟨⟨(R Z969 u91 91),(R Z5014 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2009,(R Z5718 u112 112),Z2009,Z2009⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R Z7448 u16 16) u30 30),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4586,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z5201 u112 112),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u124 Z2276 124),(R (R Z6845 u30 30) u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3527,(R (R Z7696 u30 30) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4802 u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1499 u77 77) u125 125),(R Z5358 u102 102),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨Z2613,Z7114,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z737,Z4926,Z737,Z737⟩,⟨(R u4 Z1836 4),Z5537,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2817 53),(R (R Z7310 u30 30) u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4006 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z5057,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u56 Z2050 56),(R Z5773 u112 112),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3199,(R (R Z7471 u16 16) u111 111),Z3199,Z3199⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4733 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),Z5225,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2363,Z6897,Z2363,Z2363⟩,⟨Z3585,(R (R Z7753 u30 30) u64 64),Z3585,Z3585⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4839 u78 78) u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1603 u96 96),Z5411,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u56 Z2678 56),Z7158,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R Z4952 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),(R Z5570 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R (R Z7396 u64 64) u77 77) u111 111),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R Z4074 u102 102)⟩,⟨⟨(R u117 Z1064 117),Z5079,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5981,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z7503 u31 31),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4398,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R Z5129 u102 102),Z1120,Z1120⟩,⟨(R Z2183 u122 122),(R Z6747 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3382,(R Z7642 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z322,(R Z4759 u78 78),Z322,Z322⟩,⟨Z1331,(R Z5270 u112 112),Z1331,Z1331⟩,⟨Z2455,(R (R Z7006 u31 31) u111 111),Z2455,Z2455⟩,⟨Z3644,(R Z7820 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z555 4),(R Z4870 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1736,(R Z5462 u91 91),Z1736,Z1736⟩,⟨(R u117 Z2741 117),(R Z7200 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨Z917,(R Z4992 u102 102),Z917,Z917⟩,⟨Z1982,(R Z5678 u102 102),Z1982,Z1982⟩,⟨(R u57 Z2955 57),(R Z7429 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4526 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨Z2230,(R Z6791 u16 16),Z2230,Z2230⟩,⟨Z3445,Z7673,Z3445,Z3445⟩⟩,⟨⟨(R u68 Z365 68),(R Z4783 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 Z1435 124),(R Z5325 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2560,(R Z7076 u16 16),Z2560,Z2560⟩,Z3710⟩,⟨⟨Z659,Z4907,Z659,Z659⟩,⟨Z1814,(R Z5508 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2761 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5020,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2025 u111 111),(R Z5732 u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7455 u16 16) u31 31),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩,Z4214⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4618,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1211,(R Z5208 u91 91),Z1211,Z1211⟩,⟨(R Z2290 u112 112),Z6859,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4808 u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1544,(R Z5366 u112 112),Z1544,Z1544⟩,⟨Z2639,Z7123,Z2639,Z2639⟩,Z3763⟩,⟨⟨(R (R Z753 u77 77) u111 111),Z4936,(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R u68 Z1851 68),(R Z5544 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2821 53),(R (R Z7343 u30 30) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4013 u78 78)⟩,⟨⟨(R u68 Z1016 68),Z5062,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5796 u112 112),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7477 u16 16),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4737 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2367,(R (R Z6917 u16 16) u77 77),Z2367,Z2367⟩,⟨Z3593,(R Z7757 u30 30),Z3593,Z3593⟩⟩,⟨⟨Z493,(R (R Z4844 u78 78) u102 102),Z493,Z493⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R Z5421 u91 91),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32) u64 64)⟩,⟨(R u124 Z2706 124),Z7168,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3828⟩,⟨⟨(R u65 Z854 65),(R Z4957 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5579,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2917 57),(R (R Z7401 u16 16) u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4094 u112 112)⟩,⟨⟨Z1076,(R Z5088 u91 91),Z1076,Z1076⟩,⟨Z2143,(R (R Z6346 u16 16) u64 64),Z2143,Z2143⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7514,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,(R Z4336 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27852 ok27852)
