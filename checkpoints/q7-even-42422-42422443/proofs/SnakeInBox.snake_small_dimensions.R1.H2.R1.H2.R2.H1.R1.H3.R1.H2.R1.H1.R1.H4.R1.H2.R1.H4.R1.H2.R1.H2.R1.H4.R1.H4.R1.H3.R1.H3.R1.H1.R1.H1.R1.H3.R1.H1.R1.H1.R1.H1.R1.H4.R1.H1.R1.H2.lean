import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 1153018271696814102) (lf 90117)) (node (lf 95119098552483) (lf 112156226453532) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681115943860034904068) (lf 927840484922605620) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958091) (lf 1022407285701640218) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 3473789) (lf 882808891795603488) (lf 1646761)) (node (lf 1417261) (lf 98966650535988) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 15301640282) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023651) (lf 1022425979412856888) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 95666437931054) (lf 8560181059691454447664) (lf 11879456909)) (node (lf 401453) (lf 95669054717996) (lf 401453) (lf 401453)) (node (lf 48933972369429) (lf 963883575726997582) (lf 48933972369429) (lf 48933972369429)) (node (lf 115457101795695841518534718) (lf 846773496364531724) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563877013) (lf 117655797940231) (lf 140750642462788) (lf 14563877013)) (node (lf 11585104751532957843482) (lf 11677630510) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859683) (lf 139646433427558) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 1153030365788028942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3244383) (lf 1153049058022850582) (lf 1204359)) (node (lf 10846892702916925472774) (lf 138546787287068) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821735768226848774) (lf 98964100300852) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389500973) (lf 1022418281220735008) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 229383) (lf 7674593222366639472676) (lf 11476885643)) (node (lf 130304007577765) (lf 927843788423544890) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758931085) (lf 8412634134196832010298) (lf 13758931085) (lf 13758931085)) (node (lf 8389566517) (lf 1022435875822960708) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 1089620) (lf 140750106329144) (lf 10403111059)) (node (lf 11289668610479358230546) (lf 117659287601196) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 119311441748119) (lf 1135020364117262414) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 140750105968652) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 117658348077084) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 918829989548884014) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229124) (lf 1044959917515800588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424565) (lf 6493974571253223391252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3342697) (lf 1153025968546758682) (lf 1613957)) (node (lf 3825541157) (lf 138546787581980) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 138550948364346) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 936838890701586468) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891648401540) (lf 1294343) (lf 846777896155938854) (lf 918828891648401540)) (node (lf 34637904994343) (lf 963883580558852174) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 963872582892437562) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440295513) (lf 127558583386206) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 810731505810817156) (lf 17046741118) (lf 1153040264211398712) (lf 810731505810817156)) (node (lf 101716973740181) (lf 918828888829296684) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691760790363645214744) (lf 1144039658134208596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3244303) (lf 1153006176531857422) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 918829986595848220) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551768223) (lf 963865984614711342) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500754985) (lf 1044959917650018318) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522881) (lf 7010555462912068419604) (lf 3522881) (lf 3522881)))) (node (node (node (lf 598041) (lf 3473779) (lf 8560036935707285307424) (lf 598041)) (node (lf 3154485291) (lf 810743601041932334) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 13825409102) (lf 5302231115) (lf 5302231115)) (node (lf 958563) (lf 103365905178672) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 783720902088310828) (lf 882808892869345328) (lf 1187857)) (node (lf 131403519221903) (lf 117658348355670) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396576851988690042896) (lf 963882476215369804) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436586065756268) (lf 846761401736445964) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910037) (lf 113258624122958) (lf 1044949475376562256) (lf 1677910037)) (node (lf 8120639541) (lf 9371909854331165917228) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451415) (lf 1135024762164019286) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 7010555459613533536270) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 688156) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 12080283700) (lf 5033746499) (lf 5033746499)) (node (lf 1007725) (lf 124804502634516) (lf 1007725) (lf 1007725)) (node (lf 3457357) (lf 8560172037099036901396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3211609) (lf 1153022669743390742) (lf 286727)) (node (lf 125906229436579) (lf 113255335444508) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9298086853637220974644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 124807187480602) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 3383707) (lf 103364831199264) (lf 1812045835)) (node (lf 59926403915789) (lf 12483543098) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531337228) (lf 17046683738) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056403) (lf 140754334187576) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 12080685108) (lf 1153035865627951152) (lf 14027202705)) (node (lf 97318524526737) (lf 7895990184446622285868) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308436063486623764) (lf 113257751412814) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153061709118619886) (lf 8560081960708442816524) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1269787) (lf 139646433181703) (lf 1153035867104346182) (lf 1269787)) (node (lf 105016045559979) (lf 11677777966) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 1022405085738827788) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 140747018584078) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3514795) (lf 720660609083113498) (lf 1597579)) (node (lf 96218610196643) (lf 1144031961552699420) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 1026919679140855860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 1022431475360464928) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957921293) (lf 112155286536199) (lf 846777896021721124) (lf 24740957921293)) (node (lf 103915460010125) (lf 1026922980225876026) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523139655) (lf 927843783457488954) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549861) (lf 1022431477910601798) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 737287) (lf 1153025970560024632) (lf 14161240211)) (node (lf 12550824099) (lf 11543707692) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1144027563506466894) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 1153029266142167052) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 10604183580) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916332548268) (lf 927837186790375470) (lf 103916332548268) (lf 103916332548268)) (node (lf 9003074083391570215076) (lf 1022401787338113038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277113) (lf 7674566191972782178324) (lf 3277113) (lf 3277113)))) (node (node (node (lf 581639) (lf 3539307) (lf 1153030366593335322) (lf 581639)) (node (lf 7046897705) (lf 810742501530304556) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 1022418281623388198) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723237347941498886) (lf 10604290132) (lf 1153025969352065062) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 113260301844558) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656582) (lf 1026922976467779642) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13872496543863466164312) (lf 6493893502061884063756) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1252013892092182534) (lf 102262634921989) (lf 936853188714823742) (lf 1252013892092182534)) (node (lf 134702591025317) (lf 927836087278747692) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 138546787582036) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 846764700405596174) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802154638) (lf 95665565057052) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1144019321196232862) (lf 1026916379263713326) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738601) (lf 1022405086275698708) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 7010591491709087449108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 3375481) (lf 7010555469509138186272) (lf 1253511)) (node (lf 3154468875) (lf 963865988372807726) (lf 3154468875) (lf 3154468875)) (node (lf 6107521035) (lf 737364) (lf 6107521035) (lf 6107521035)) (node (lf 974931) (lf 855780694478536752) (lf 974931) (lf 974931))) (node (node (lf 5435957263) (lf 11543814188) (lf 103365904941104) (lf 5435957263)) (node (lf 131404458745999) (lf 10604183642) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432137) (lf 963882476483821644) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 1153006176397639692) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797333) (lf 125351037140999) (lf 17181409374) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 9371972904725949218860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576329145188270158) (lf 1144039658134208602) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3490077) (lf 1153018271159943182) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 835612) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 12080431156) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 1022405086409916438) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 140747421237268) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 140750106050582) (lf 548875)) (node (lf 6641602578041397330052) (lf 113256543404060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1026919677798547508) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 1022435873004388378) (lf 893029) (lf 893029))) (node (node (lf 5033385995) (lf 3506559) (lf 7969849211738563002400) (lf 5033385995)) (node (lf 11068532857727317475340) (lf 14362591318) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980293) (lf 139653278580836) (lf 13758980293) (lf 13758980293)) (node (lf 9224480056518695862450) (lf 124809066807384) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812111379) (lf 1026919680013271092) (lf 140749300285488) (lf 1812111379)) (node (lf 97318457409680) (lf 9371729710346070769708) (lf 97318457409680) (lf 97318457409680)) (node (lf 65427317923927) (lf 8412679181188222074958) (lf 65427317923927) (lf 65427317923927)) (node (lf 1148555360443678910) (lf 7674674273965792755724) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10404368996933625331722) (lf 1135032459349426276) (lf 972891875030270032) (lf 10404368996933625331722)) (node (lf 103916399583387) (lf 837765193840148526) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 1022418279878557708) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 846759203250028564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 1153018271965249562) (lf 7158066364012550996100)) (node (lf 95668787273862) (lf 138546787336220) (lf 95668787273862) (lf 95668787273862)) (node (lf 963883583311200390) (lf 112162668904506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 140752723378208) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 125353251864604) (lf 140750106165284) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 1144016570537721914) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 9371873833230728282170) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523817079) (lf 140752723689542) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 1089638) (lf 7969885253729721565240) (lf 29139004497941)) (node (lf 31339638579237) (lf 837764094328520748) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108004270019068054) (lf 117655797940308) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326217) (lf 1153049057351761932) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615247) (lf 837764092583575580) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9371873826633658515502) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 1022413881966198798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440955) (lf 6789140490831622602772) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1153049058291286042) (lf 1630343)) (node (lf 15637749927) (lf 927836091842150444) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 13691191372) (lf 14027399365) (lf 14027399365)) (node (lf 7315726417) (lf 936839988602601510) (lf 7315726417) (lf 7315726417))) (node (node (lf 113810124955787) (lf 10604306522) (lf 7010591507102250238000) (lf 113810124955787)) (node (lf 91277957943850287122137102) (lf 10603937876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074416623758) (lf 1144016568390189114) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1024123) (lf 846758103201513484) (lf 1024123) (lf 1024123))) (node (node (lf 118207768879251) (lf 112159112200268) (lf 107764756758596) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 963864884029325356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844703002698) (lf 117655797973078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326229) (lf 7674584203072756809742) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 98962086723612) (lf 2214830097) (lf 2214830097)) (node (lf 3825606689) (lf 1026916380605972526) (lf 3825606689) (lf 3825606689)) (node (lf 15638233288) (lf 828743701940862996) (lf 15638233288) (lf 15638233288)) (node (lf 3162439) (lf 855787293226024980) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3473785) (lf 8560081971703559094304) (lf 1253509)) (node (lf 11611234467) (lf 1135002774213197870) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 16912449620) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 1022431476434206768) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 94566926450732) (lf 7674701315354766327856) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 125354929750116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107603027) (lf 112158239834188) (lf 6107603027) (lf 6107603027)) (node (lf 16980549821) (lf 7969714092754625363980) (lf 16980549821) (lf 16980549821))) (node (node (lf 5972959257) (lf 138547391594580) (lf 8560262132181328658494) (lf 5972959257)) (node (lf 101716906541208) (lf 98967723868206) (lf 101716906541208) (lf 101716906541208)) (node (lf 2105553) (lf 138546787582042) (lf 2105553) (lf 2105553)) (node (lf 3244321) (lf 7674674275065304383502) (lf 3244321) (lf 3244321))) (node (node (lf 8338730055520019054755) (lf 918836583665713180) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 837768494790950964) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1022424877619511318) (lf 614443) (lf 614443)) (node (lf 3211601) (lf 6125039690877872898070) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 936831192174034966) (lf 1138821)) (node (lf 8412526040113757855876) (lf 117653516222492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 963869282344288308) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 140754333941786) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 95666571690012) (lf 1153035864554209312) (lf 13624254603)) (node (lf 95119232770189) (lf 1294456) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 16912449656) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131093) (lf 1022424880303865918) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 12482723847) (lf 936852088934760504) (lf 10134659219)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907479) (lf 9371909873022863589454) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 936852085981970444) (lf 3195139) (lf 3195139))) (node (node (lf 86871821664394) (lf 1294364) (lf 140751984640088) (lf 86871821664394)) (node (lf 9224227824150620029082) (lf 7896125293534955274286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644037) (lf 1022425976460066828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457327) (lf 846761402273316884) (lf 3457327) (lf 3457327)))) (node (node (node (lf 565253) (lf 3408231) (lf 855787293628678170) (lf 565253)) (node (lf 3288670247) (lf 1144039658134208540) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 12482986042) (lf 5973286983) (lf 5973286983)) (node (lf 909359) (lf 1022418281489170468) (lf 909359) (lf 909359))) (node (node (lf 774698310208405636) (lf 8053293063) (lf 6789194543922755797030) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 112160789971020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 102262635135034) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800663) (lf 140752723771472) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 936849883871707192) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 7600977387255553949740) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777753) (lf 138546787336276) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 846759202847375374) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282383) (lf 94566053412892) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705583) (lf 1135002771931168814) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 936826794463068174) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 1153011674492731412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 204817) (lf 3539313) (lf 7969732118148251156512) (lf 204817)) (node (lf 12416589993) (lf 94568604024876) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 117661569302606) (lf 15638077641) (lf 15638077641)) (node (lf 13577299093589848621104) (lf 828759095103651888) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7600770206283894702214) (lf 138549069389948) (lf 828759094768107568) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 138549069316180) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465225) (lf 8412643151291691417676) (lf 5436465225) (lf 5436465225)) (node (lf 2072827) (lf 8559955859918876213260) (lf 2072827) (lf 2072827))) (node (node (lf 7895918115861830975622) (lf 113258623828046) (lf 108864268386374) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 963864884297777196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825607806998102042) (lf 1026938370838528086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 7305658328797149446158) (lf 3277079) (lf 3277079))) (node (node (lf 88521290481808) (lf 1144013269854748700) (lf 88521290481808) (lf 88521290481808)) (node (lf 175925618933792) (lf 1144009971320422446) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638003880) (lf 1022424877485293588) (lf 15638003880) (lf 15638003880)) (node (lf 3293511) (lf 103364025892884) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384593) (lf 3375485) (lf 7674674284960909033504) (lf 1384593)) (node (lf 12550791339) (lf 927840489888661556) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 14362132566) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 140754334122032) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 95666437783598) (lf 7674728336952530599984) (lf 10805715087)) (node (lf 3288719405) (lf 138549069316216) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 9298185946023162839116) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902529118) (lf 7231862344203410636812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393367) (lf 1026938371845161046) (lf 7674737355146901635140) (lf 12416393367)) (node (lf 34638576115739) (lf 9371756733043346669614) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564335777) (lf 1144039658134224996) (lf 14564335777) (lf 14564335777)) (node (lf 3195173) (lf 140750105985038) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 102262634922012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 918833286070501428) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 124804636852246) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 7305658333195195957270) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 7674674279463350894614) (lf 548869)) (node (lf 99517145063587) (lf 112158239719452) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 7896134304032744914996) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958059) (lf 1022408385213284378) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 3506557) (lf 891816091050360864) (lf 7379454317793767374980)) (node (lf 26941055131685) (lf 98966650683444) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827885064449117683724) (lf 835674) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023635) (lf 1022435875017654328) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 95666438078510) (lf 1153030368069730352) (lf 14026940557)) (node (lf 401449) (lf 7527055302971760164908) (lf 401449) (lf 401449)) (node (lf 48933972254741) (lf 113255738146894) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358953151) (lf 7010555458514021908492) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416458905) (lf 117656804851798) (lf 1153049061109858372) (lf 12416458905)) (node (lf 11585104749883086422042) (lf 117659421818926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 1022395190134030348) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 1153035863346249742) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3277151) (lf 6493974574551758274586) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 139646433132572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113812943986883) (lf 1135006070466101300) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315497005) (lf 124807187529760) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 1105948) (lf 846773497975144484) (lf 13624369291)) (node (lf 103915728511117) (lf 102265185271866) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 918836586618650682) (lf 15906480269) (lf 15906480269)) (node (lf 7852564565) (lf 124807723860036) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 14362001413) (lf 7674701319752812838968) (lf 12013723795)) (node (lf 12550840499) (lf 11543461932) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415303) (lf 1144027563506221134) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1153025967607234572) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 10603937820) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 9371864819434403758126) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 140752723214348) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473717) (lf 6789122476433113088020) (lf 3473717) (lf 3473717)))) (node (node (node (lf 122887) (lf 3359083) (lf 7674728324857902694426) (lf 122887)) (node (lf 7046766629) (lf 139646433427484) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 139650460008506) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 1044959919126413348) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 1294471) (lf 8560118003799113007142) (lf 1171471)) (node (lf 26941189316623) (lf 113260301598798) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967695) (lf 9298122885732774887482) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440295481) (lf 17181728862) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98966046916740) (lf 17046683655) (lf 140749837156408) (lf 98966046916740)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 103972048106303450790821912) (lf 8053899348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260687) (lf 6051252710184853962766) (lf 3260687) (lf 3260687))) (node (node (lf 720663361889681550) (lf 927837185984806940) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015844126878) (lf 963865985822670894) (lf 105015844126878) (lf 105015844126878)) (node (lf 8121032805) (lf 140752723230734) (lf 8121032805) (lf 8121032805)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3506547) (lf 1153012774809681952) (lf 598057)) (node (lf 3959791659) (lf 11678236718) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 138552290541646) (lf 6107537483) (lf 6107537483)) (node (lf 958547) (lf 138001327194160) (lf 958547) (lf 958547))) (node (node (lf 1140973581) (lf 783720902222528556) (lf 891816092124102704) (lf 1140973581)) (node (lf 105015105904783) (lf 1135024764445753430) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448525) (lf 112156226519116) (lf 14027448525) (lf 14027448525)) (node (lf 1711436586065756268) (lf 7969687071156861091852) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214797335) (lf 113257751363591) (lf 140751448539216) (lf 2214797335)) (node (lf 66524279119913) (lf 94566053789740) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364451407) (lf 1144031961552978006) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 7674638246268285353998) (lf 3244315) (lf 3244315))) (node (node (lf 3422871587) (lf 14362001436) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 117659824472116) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 1153029266679037972) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3227993) (lf 891816090379272214) (lf 548871)) (node (lf 99517413531813) (lf 963883575726948380) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 9371873829932193398836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 1022424877887946778) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 3408255) (lf 1044938478381236256) (lf 2885787659)) (node (lf 11068532859376786292772) (lf 13691502668) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082885) (lf 15301656676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 124807724630084) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 972874282844225584) (lf 7674638256168252850316)) (node (lf 797232803100295312) (lf 783720899202629676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 1135020364117213262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445881521099734106302) (lf 1153018271025725452) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 32437539397651) (lf 125353251881060) (lf 972886377472131142) (lf 32437539397651)) (node (lf 105016045559963) (lf 11677925422) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 1022407284762116108) (lf 1859747) (lf 1859747)) (node (lf 3375405) (lf 1153049057485979662) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1153009475872096282) (lf 1335443)) (node (lf 783718705347707014) (lf 125351037190172) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 927851487757353094) (lf 9371972909123995729972) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16980484301) (lf 1022435873407041568) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 5637373957) (lf 7231952429390097743908) (lf 42334217805837)) (node (lf 130303739076749) (lf 102265185419322) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 927843783860142138) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980549813) (lf 1022435875957178438) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 1106010) (lf 8560172056890246201400) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 117653784674388) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 1153035863212032012) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 138549069316124) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 138551150198964) (lf 927837187595681838) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731273252903) (lf 1022405085873045518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 7969714097152671875092) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1153035864151556122) (lf 1171591)) (node (lf 11342766245) (lf 11544018988) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 13690945612) (lf 14027399367) (lf 14027399367)) (node (lf 16040714415) (lf 124807187578918) (lf 16040714415) (lf 16040714415))) (node (node (lf 9961593105863934074886) (lf 10603888647) (lf 1153035864956862502) (lf 9961593105863934074886)) (node (lf 91277957943850287122169894) (lf 1135020366399242318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936862535504150670) (lf 1026922977675739194) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 13872496543863466164280) (lf 7674485122781442850828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10256777027746147745798) (lf 102263507845178) (lf 972881985733853246) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 927836088084054060) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 139646433427540) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 7231844330904412749838) (lf 3227925) (lf 3227925))) (node (node (lf 855771350710796430) (lf 1135002771930857500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228325425) (lf 95665565417518) (lf 4228325425) (lf 4228325425)) (node (lf 8121032777) (lf 1022407285298987028) (lf 8121032777) (lf 8121032777)) (node (lf 3260741) (lf 7969822183543728963604) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 3408249) (lf 7674638256163890004000) (lf 1384583)) (node (lf 3959775267) (lf 95668115554350) (lf 3959775267) (lf 3959775267)) (node (lf 13893214411) (lf 15301640276) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 1022424879364341808) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 11543085063) (lf 1044938479454978096) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 138549069316186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 941365585509941392) (lf 963882478497087564) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249050869) (lf 6493974566855176880140) (lf 17249050869) (lf 17249050869))) (node (node (lf 3825410069) (lf 8926462036) (lf 140753059151976) (lf 3825410069)) (node (lf 101716906541208) (lf 94566053888044) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777873) (lf 8053899354) (lf 1777873) (lf 1777873)) (node (lf 3522845) (lf 846777894545326094) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 983068) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 12080578612) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 1022408384944848918) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 1153049057888632852) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 1153025968278323222) (lf 286739)) (node (lf 8412490009117514285188) (lf 113257751363612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 98964100251700) (lf 56630151028807) (lf 56630151028807)) (node (lf 1024109) (lf 124804905287706) (lf 1024109) (lf 1024109))) (node (node (lf 9597722763) (lf 3539327) (lf 855771896439357472) (lf 9597722763)) (node (lf 97318390292645) (lf 1294426) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 983142) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 127558584074344) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 98964972961844) (lf 1153049059767681072) (lf 3422724115)) (node (lf 97318457376912) (lf 7600869300864496861228) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 963883576800755790) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249067261) (lf 7969822179145682452492) (lf 17249067261) (lf 17249067261))) (node (node (lf 102815008776339) (lf 138547391594598) (lf 1153040265822011472) (lf 102815008776339)) (node (lf 105015911276699) (lf 837765195048108078) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 124807187365900) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 7305586274501646270484) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106501) (lf 3506533) (lf 846777895350632474) (lf 106501)) (node (lf 95668720124038) (lf 139646433181724) (lf 95668720124038) (lf 95668720124038)) (node (lf 1646665) (lf 113262180548666) (lf 1646665) (lf 1646665)) (node (lf 909415) (lf 140754333990944) (lf 909415) (lf 909415))) (node (node (lf 81000834017453136398098436) (lf 6845333511) (lf 7674701308757696561188) (lf 81000834017453136398098436)) (node (lf 8707655931444491223180) (lf 927853684028194892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 963872580610719802) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121147495) (lf 1022435876628267088) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 983045) (lf 891813887597920312) (lf 46731190542357)) (node (lf 29140480991253) (lf 837764094731173932) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 1144031961552699476) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 5903624714399380570126) (lf 3178765) (lf 3178765))) (node (node (lf 105014166282395) (lf 918828887084204060) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341807) (lf 963865983540953134) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 124807187382286) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 846766899831537684) (lf 3473723) (lf 3473723)))) (node (node (node (lf 204807) (lf 3457393) (lf 6125057710773940551712) (lf 204807)) (node (lf 11879653541) (lf 94568603877420) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 138552156323916) (lf 14564270277) (lf 14564270277)) (node (lf 7047094321) (lf 1022435873809694758) (lf 7047094321) (lf 7047094321))) (node (node (lf 113811198697611) (lf 10604306534) (lf 7231952435987167510576) (lf 113811198697611)) (node (lf 105015240155307) (lf 125354929586260) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071970524325265550) (lf 927853679062138956) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1040507) (lf 7231790286609372577804) (lf 1040507) (lf 1040507))) (node (node (lf 118208171548823) (lf 1026932874152804428) (lf 1044942878306795588) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 94564040474668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844703002650) (lf 1135024762163773526) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162391) (lf 1153011674090078222) (lf 3162391) (lf 3162391))) (node (node (lf 1297054836503805968) (lf 1026919677798285340) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 175926021652528) (lf 9298185929530488422446) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638233256) (lf 1022418280415428628) (lf 15638233256) (lf 15638233256)) (node (lf 3211591) (lf 882808890990297108) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1384581) (lf 3506553) (lf 1153018272367902752) (lf 1384581)) (node (lf 12550774955) (lf 12080889908) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 17046683732) (lf 13893197963) (lf 13893197963)) (node (lf 111830139851395718072385586) (lf 1044959919931719728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 11678031918) (lf 7969849220534656024624) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 1144039660281905252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1144026463994593356) (lf 6107619411) (lf 6107619411)) (node (lf 16980484285) (lf 720652912501719052) (lf 16980484285) (lf 16980484285))) (node (node (lf 5973155865) (lf 139646903238740) (lf 1153040264614051902) (lf 5973155865)) (node (lf 12416516248) (lf 7527082325669036064814) (lf 12416516248) (lf 12416516248)) (node (lf 1712289) (lf 139646433427546) (lf 1712289) (lf 1712289)) (node (lf 3277089) (lf 828740403070435342) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 927843783054671900) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 7600977391653600460852) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 6789122477532624715798) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1153035863883120662) (lf 1204357)) (node (lf 1368103) (lf 125351037141020) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 8412679166894570913844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 1022407286104293408) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403045515) (lf 98959536390151) (lf 1153040262600785952) (lf 10403045515)) (node (lf 103915460059277) (lf 16912728188) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906513101) (lf 17046683768) (lf 15906513101) (lf 15906513101)) (node (lf 8121131061) (lf 1022431477373730878) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 13691297868) (lf 972880885953790008) (lf 10403094675)) (node (lf 3557187619) (lf 112161729380396) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 1026933971449757774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 972880883000999948) (lf 3227907) (lf 3227907))) (node (node (lf 102265185853586) (lf 112160789856284) (lf 1153049062452035672) (lf 102265185853586)) (node (lf 9224227824150619963546) (lf 918829987535618094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134705812644005) (lf 1022431474018287628) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162419) (lf 7969687075554907602964) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155205) (lf 3424615) (lf 936852086921494554) (lf 1155205)) (node (lf 3825541159) (lf 8053899292) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 125356808634426) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 124807187562532) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 139646432673799) (lf 846773498109362214) (lf 918813498284261508)) (node (lf 1433647) (lf 112160790216780) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 1135009369000935482) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798679) (lf 124809066037336) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 16912523388) (lf 8560226100085774745656) (lf 83418980840614172431630340)) (node (lf 11363716796102272647188) (lf 918828887621337132) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526426882133) (lf 139646433181780) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 7305586271203111387150) (lf 3293453) (lf 3293453))) (node (node (lf 87421577519247) (lf 1135001672419213340) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911243935) (lf 1144009971320127534) (lf 105015911243935) (lf 105015911243935)) (node (lf 8121032807) (lf 1022431474152505358) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 846767999343181844) (lf 3375425) (lf 3375425)))) (node (node (node (lf 335889) (lf 3359091) (lf 8560027928508030550048) (lf 335889)) (node (lf 15637815465) (lf 94568604172332) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 13825163342) (lf 15638143177) (lf 15638143177)) (node (lf 1657385143260282928) (lf 1022418282294476848) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7600842263877932630150) (lf 138549069406332) (lf 8560118009296671146032) (lf 7600842263877932630150)) (node (lf 131403519221927) (lf 139648580960340) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465169) (lf 927853680270098508) (lf 5436465169) (lf 5436465169)) (node (lf 2089211) (lf 1153002877862707212) (lf 2089211) (lf 2089211))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 140750777450566) (lf 963853893275631750)) (node (lf 9002857885867424645268) (lf 963864885103083564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072781) (lf 9371972927815693402198) (lf 2072781) (lf 2072781)) (node (lf 3293463) (lf 7674593210272011567118) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 12482723868) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 128108407095464) (lf 1022425976996937748) (lf 128108407095464) (lf 128108407095464)) (node (lf 3342663) (lf 1044938477575929876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646737) (lf 3391869) (lf 7969822190140798730272) (lf 1646737)) (node (lf 11745452171) (lf 98966650388532) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 14362280022) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 124807187726392) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 963865986829303854) (lf 8560172052492199690288) (lf 11879456911)) (node (lf 3288719405) (lf 139648580960376) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 112158239932492) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529086) (lf 1153011673955860492) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563877015) (lf 117654589980679) (lf 8560181070686570725444) (lf 14563877015)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248755873) (lf 1135032458745413732) (lf 17248755873) (lf 17248755873)) (node (lf 3260709) (lf 1153025967741452302) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1144016568389681180) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 8412634130898297126964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 1044959918186889238) (lf 1941675) (lf 1941675)) (node (lf 3424597) (lf 6789194535126662774806) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 7969822184643240591382) (lf 90119)) (node (lf 99517413499043) (lf 1135019264605519900) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 927840485325258804) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 1022413882771505178) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 3539325) (lf 936852087324147744) (lf 1138699)) (node (lf 24741897609229) (lf 1135006072748081204) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 983130) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023603) (lf 1044959920468590648) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 95665565057031) (lf 936845485825196080) (lf 11879587985)) (node (lf 401425) (lf 7600842279266732589100) (lf 401425) (lf 401425)) (node (lf 64327403610133) (lf 1026933971449708622) (lf 64327403610133) (lf 64327403610133)) (node (lf 141304358887615) (lf 7231916387398939181068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14563942553) (lf 125353251864666) (lf 7969930297422576746566) (lf 14563942553)) (node (lf 94905178124557991190806554) (lf 11677679662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 1022398488668962828) (lf 843875) (lf 843875)) (node (lf 3260711) (lf 972855591146553358) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3318163) (lf 846764701210902554) (lf 1204363)) (node (lf 10847144904496058220550) (lf 117653784674332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393167559) (lf 1144013269855060020) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484325) (lf 1022424878290599968) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 102263507337244) (lf 7674638258362913259556) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 963872585442574394) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 9298077849736501100602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 1044959921273897028) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 14362386518) (lf 7969849224932702535736) (lf 14161207443)) (node (lf 12148170915) (lf 125355869110316) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 9371972923417646891086) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 7674728317161321299980) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 125354929586204) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021037) (lf 927837186387722286) (lf 139100906021037) (lf 139100906021037)) (node (lf 8707908163813707907236) (lf 1022398488803180558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522869) (lf 846764700808249364) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3391851) (lf 8560172040397571784730) (lf 188423)) (node (lf 3825606697) (lf 1144052852273938460) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 113263388508236) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 140752723410980) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961448974183116652550) (lf 113260301967438) (lf 1153022670817132582) (lf 9961448974183116652550)) (node (lf 34637904994319) (lf 1026933975342153806) (lf 34637904994319) (lf 34637904994319)) (node (lf 113813078204559) (lf 102262635184186) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440164409) (lf 140753059471464) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 98966248267908) (lf 102263507550266) (lf 1153049060304551992) (lf 98966248267908)) (node (lf 103916265447573) (lf 927836086876094508) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 138546787434580) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326223) (lf 6493974567954688507918) (lf 3326223) (lf 3326223))) (node (node (lf 855771900802187414) (lf 95663149137948) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139650796044462) (lf 9298122879135705120814) (lf 139650796044462) (lf 139650796044462)) (node (lf 7047258185) (lf 140754333843470) (lf 7047258185) (lf 7047258185)) (node (lf 3178821) (lf 1153018271562596372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869320014184452) (lf 3539315) (lf 6789194540624220913696) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 837765198806204462) (lf 3154468899) (lf 3154468899)) (node (lf 6107553867) (lf 139651802185806) (lf 6107553867) (lf 6107553867)) (node (lf 958515) (lf 855780692867924016) (lf 958515) (lf 958515))) (node (node (lf 2214731791) (lf 810742499852582956) (lf 936852088397889584) (lf 2214731791)) (node (lf 131404458746023) (lf 1144031963700510806) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448521) (lf 112158239785036) (lf 14027448521) (lf 14027448521)) (node (lf 208915598884980) (lf 693631314737446924) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3825410071) (lf 125351037140997) (lf 118759873036376) (lf 3825410071)) (node (lf 8120639529) (lf 1135001672419590188) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418639) (lf 125351171489882) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 792711606051405838) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 737308) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 12080332852) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 140752723279892) (lf 892971) (lf 892971)) (node (lf 3539277) (lf 1153035863748902932) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 972880883672088598) (lf 155659)) (node (lf 125906229469349) (lf 113255738097692) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878448541828) (lf 963869282075836468) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023323630321834) (lf 1022425977399590938) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033271307) (lf 3441023) (lf 140750106132512) (lf 5033271307)) (node (lf 90673421184014633310388236) (lf 13825720398) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027432139) (lf 15301804132) (lf 14027432139) (lf 14027432139)) (node (lf 1859763) (lf 124807858847814) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 918833288956182580) (lf 1153040263674527792) (lf 1204243)) (node (lf 97318457409704) (lf 783720901215895596) (lf 97318457409704) (lf 97318457409704)) (node (lf 1761367) (lf 1144027563506171982) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619838) (lf 846777894411108364) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 50031738724379) (lf 125353252028516) (lf 140750776680518) (lf 50031738724379)) (node (lf 103916399648939) (lf 138550143057966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 1022408384273760268) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 5903633724897170210836) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3391845) (lf 846773497304055834) (lf 1597587)) (node (lf 783718705347707014) (lf 6845841436) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 963880284776317062) (lf 98964100399156) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980484269) (lf 124805307940896) (lf 16980484269) (lf 16980484269))) (node (node (lf 80999653353768227677749252) (lf 5637373959) (lf 1153022670682914852) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 102265185566778) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784583) (lf 927843785873408058) (lf 52232238784583) (lf 52232238784583)) (node (lf 16443547829) (lf 124807858077766) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 15301910628) (lf 1153029269094957112) (lf 1220629)) (node (lf 837768498751226002) (lf 139649520484396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 1026938369496236116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260681) (lf 1153040261258608652) (lf 3260681) (lf 3260681))) (node (node (lf 1279038238836817932) (lf 139648580960284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138551150198956) (lf 927837188803641390) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798918) (lf 1022407284896333838) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 720657310548230164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1153040262198132762) (lf 1237127)) (node (lf 11879653543) (lf 837764099294576684) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 125358016593996) (lf 14564270279) (lf 14564270279)) (node (lf 7449944145) (lf 1022424878693253158) (lf 7449944145) (lf 7449944145))) (node (node (lf 9961593105863866925062) (lf 10604306516) (lf 140748629196838) (lf 9961593105863866925062)) (node (lf 91277957880799342247591950) (lf 1144027565653999694) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781587041621250719886) (lf 9371972912422530613306) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496543863466033208) (lf 6051198665889813790732) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1252047977019793414) (lf 102262634921991) (lf 140750240579646) (lf 1252047977019793414)) (node (lf 103915996881045) (lf 927836089292013612) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 1026938369496268886) (lf 119311374549144) (lf 119311374549144)) (node (lf 3277077) (lf 7674566188674247294990) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 12080021532) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 1144009971320176686) (lf 4228325409) (lf 4228325409)) (node (lf 8121032745) (lf 1022408384810631188) (lf 8121032745) (lf 8121032745)) (node (lf 3293509) (lf 8560117993903508357140) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646727) (lf 3424633) (lf 7969786161343779700768) (lf 1646727)) (node (lf 3959775243) (lf 95668115652654) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 835668) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 891809489886953520) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 94563637493767) (lf 140750106263600) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 139648580960346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 9298122895628379537484) (lf 1728595) (lf 1728595)) (node (lf 17249050861) (lf 846764700271378444) (lf 17249050861) (lf 17249050861))) (node (node (lf 5972893717) (lf 8053751815) (lf 1153029269497610302) (lf 5972893717)) (node (lf 12416614568) (lf 1135001672419835948) (lf 12416614568) (lf 12416614568)) (node (lf 2105561) (lf 138546787434586) (lf 2105561) (lf 2105561)) (node (lf 3178785) (lf 7010591488410552565774) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 16912449564) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 138550545711156) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 1022418280549646358) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 7305604289999667413014) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548899) (lf 3391835) (lf 7674737329858134196246) (lf 548899)) (node (lf 8412526037914533249156) (lf 1135020364117164060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 1135006070466052148) (lf 56630687899719) (lf 56630687899719)) (node (lf 893005) (lf 1044959918455324698) (lf 893005) (lf 893005))) (node (node (lf 10403029131) (lf 10603429895) (lf 1153025968949411872) (lf 10403029131)) (node (lf 103915728511147) (lf 15302115428) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980237) (lf 16912449638) (lf 13758980237) (lf 13758980237)) (node (lf 8389599349) (lf 17181728956) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 98964099989511) (lf 855787295641944120) (lf 1812127763)) (node (lf 97318323159184) (lf 810742496966901804) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 963883578008715342) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249059068) (lf 1153022669072302092) (lf 17249059068) (lf 17249059068))) (node (node (lf 102815008776331) (lf 138546787581957) (lf 140751447769168) (lf 102815008776331)) (node (lf 105015911211163) (lf 9297996778346138517550) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 1022421578413490188) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522861) (lf 1153003977911222292) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3539301) (lf 7010591495007622332442) (lf 172037)) (node (lf 1384489) (lf 125351171489820) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 12482936890) (lf 4899528773) (lf 4899528773)) (node (lf 1040495) (lf 1022408385884373028) (lf 1040495) (lf 1040495))) (node (node (lf 112711552835723) (lf 8053293061) (lf 1153025969217847332) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 112160789921868) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 102260621869114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147479) (lf 124808529166416) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 1089656) (lf 8560181064089500958776) (lf 46732801187861)) (node (lf 31339638464533) (lf 837764096744439852) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 6845841492) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195149) (lf 1153002877996924942) (lf 3195149) (lf 3195149))) (node (node (lf 88521357582479) (lf 94563637493788) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 95663552102446) (lf 8523341883) (lf 8523341883)) (node (lf 7047274597) (lf 1022424877082640398) (lf 7047274597) (lf 7047274597)) (node (lf 3506491) (lf 7231862348601457147924) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598023) (lf 3482023) (lf 846766900636844064) (lf 598023)) (node (lf 12416524453) (lf 963864888861179948) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 139651667968076) (lf 15638012101) (lf 15638012101)) (node (lf 1657385143260479568) (lf 1044959919260631078) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 113811198828687) (lf 10604290168) (lf 7674674293757002055728) (lf 113811198828687)) (node (lf 97318524510351) (lf 10604036180) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 7896134317226884448332) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 7969660049559096819724) (lf 1007707) (lf 1007707))) (node (node (lf 118208171532435) (lf 112159112495180) (lf 140750643232836) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 94566053740588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844702937114) (lf 1144031961552732246) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211543) (lf 6789149494732342476814) (lf 3211543) (lf 3211543))) (node (node (lf 10805829785) (lf 98962892029980) (lf 10805829785) (lf 10805829785)) (node (lf 175926021652512) (lf 9371972905825460846638) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108407095464) (lf 103364025933844) (lf 128108407095464) (lf 128108407095464)) (node (lf 3227975) (lf 936852086518841364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1646725) (lf 3187075) (lf 846777895753285664) (lf 1646725)) (node (lf 11611234443) (lf 837768497341087796) (lf 11611234443) (lf 11611234443)) (node (lf 927853687049044106) (lf 14362034262) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 140749300326448) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 855780692532379696) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 10604183654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 1026932872072429644) (lf 6107586627) (lf 6107586627)) (node (lf 9445872513900345131196) (lf 1153009474932572172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 139647037456468) (lf 140750239809598) (lf 10268893333)) (node (lf 101716906541208) (lf 7896017207143898185774) (lf 101716906541208) (lf 101716906541208)) (node (lf 2105505) (lf 125352379465828) (lf 2105505) (lf 2105505)) (node (lf 3326241) (lf 8560117990604973473806) (lf 3326241) (lf 3326241))) (node (node (lf 55528894308389) (lf 102260219002908) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505183301) (lf 918833285667848244) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 7305631311597431685142) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1153040261929697302) (lf 1335429)) (node (lf 56628003282983) (lf 6845792284) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 963869283149594676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 1022408385615937568) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 229381) (lf 140748226543648) (lf 11476787339)) (node (lf 103915728511141) (lf 17046945918) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432077) (lf 139654889193596) (lf 14027432077) (lf 14027432077)) (node (lf 8389566565) (lf 1022425980218163268) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 13825531982) (lf 103366441812024) (lf 12013707411)) (node (lf 3959840803) (lf 113261241024556) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 113256543502414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3416479) (lf 103363489021964) (lf 3416479) (lf 3416479))) (node (node (lf 102265185853578) (lf 113260301500444) (lf 140753058463838) (lf 102265185853578)) (node (lf 9224218816401005428890) (lf 8412634127599762243630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474179749) (lf 1022435872064864268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277107) (lf 693635712783958036) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1220741) (lf 3457383) (lf 103364428546074) (lf 1220741)) (node (lf 7046766631) (lf 138546787434524) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 12483084346) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 1022424878559035428) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 95668115193861) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 26941189349415) (lf 1144026466142371916) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 1144016568389894202) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114783959) (lf 1044959922616074328) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 16912449543) (lf 1153035866164822072) (lf 810731505810817156)) (node (lf 11363716797751741415444) (lf 7896125292435443646508) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 66526426865737) (lf 125351171489876) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 675618015739559950) (lf 3162383) (lf 3162383))) (node (node (lf 105014032031895) (lf 1144008871808172060) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551866543) (lf 963865983809404974) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274569) (lf 1022435872199081998) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 6789194534027151147028) (lf 3408193) (lf 3408193)))) (node (node (node (lf 598033) (lf 3391859) (lf 6789149504627947126816) (lf 598033)) (node (lf 15637881001) (lf 1135001674701570092) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 125358150811726) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1657385142991847472) (lf 103365904982064) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 7600842271574581174406) (lf 139648581017726) (lf 1153022671488221232) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 117658348109910) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436448841) (lf 927853681478058060) (lf 5436448841) (lf 5436448841)) (node (lf 2056379) (lf 846759202713157644) (lf 2056379) (lf 2056379))) (node (node (lf 963857191877664902) (lf 113256543404039) (lf 972891881338503248) (lf 963857191877664902)) (node (lf 1515577) (lf 963864886311043116) (lf 1515577) (lf 1515577)) (node (lf 2064588) (lf 117655798071382) (lf 2064588) (lf 2064588)) (node (lf 3326231) (lf 1153012773601722382) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 13690830876) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 112162266251316) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1022431474555158548) (lf 909421) (lf 909421)) (node (lf 3375437) (lf 140750106034196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384601) (lf 3416479) (lf 1153022670414479392) (lf 1384601)) (node (lf 12550758563) (lf 98966650437684) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 138552827412566) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1022421581366280248) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 95666437832750) (lf 1153029268558086192) (lf 14026940559)) (node (lf 401455) (lf 1144052854421438588) (lf 401455) (lf 401455)) (node (lf 117661905731730) (lf 1135019264605880396) (lf 117661905731730) (lf 117661905731730)) (node (lf 14093884496544902398014) (lf 846767998806310924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805780629) (lf 117656804704342) (lf 8560226106682844512324) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 112161863598126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248690337) (lf 1144039658134372452) (lf 17248690337) (lf 17248690337)) (node (lf 3309861) (lf 1153029266276384782) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 927853678659469340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 140752723296278) (lf 1958115) (lf 1958115)) (node (lf 3473749) (lf 846773497035620374) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 8560117995003019984918) (lf 155655)) (node (lf 125905692565667) (lf 1144026463994478620) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 927840487338524724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859755) (lf 1022418280818081818) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 3359103) (lf 972880884343177248) (lf 1006739467)) (node (lf 26941055082509) (lf 1144013272002838580) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 16912449626) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056419) (lf 140752723574840) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 1135002772535476270) (lf 8560226095687728234544) (lf 14027071633)) (node (lf 97318524526761) (lf 783720898799976492) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623812) (lf 113256543453262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310388927) (lf 7674638245168773726220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14564139161) (lf 8926462042) (lf 8560226107782356140102) (lf 14564139161)) (node (lf 105016045559987) (lf 125356003328046) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876195) (lf 1022399588180606988) (lf 1876195) (lf 1876195)) (node (lf 3309863) (lf 1153040261392826382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3342687) (lf 7969714100451206758426) (lf 1335435)) (node (lf 10847144907794660253702) (lf 1135024762163740700) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 118211393151171) (lf 1026919677932896308) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676941) (lf 1022425977802244128) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 112155286536197) (lf 1153018272636338212) (lf 1155085)) (node (lf 130304007577741) (lf 102265185321018) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 9371864826031473524794) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 140752723673156) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013756563) (lf 737285) (lf 8560145035292481929272) (lf 12013756563)) (node (lf 12148170899) (lf 11543560236) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1135020364117508174) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 8560172032700990390284) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 10604036124) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971885) (lf 7896134300734210031662) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 1022399588314824718) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178809) (lf 7231844334202947633172) (lf 3178809) (lf 3178809)))) (node (node (node (lf 319495) (lf 3457387) (lf 1153029267081691162) (lf 319495)) (node (lf 7046832169) (lf 783720903766032428) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 13690896460) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 1022413883576811558) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593089371192508422) (lf 10603888645) (lf 140750106181670) (lf 9961593089371192508422)) (node (lf 34637770743823) (lf 113260301697102) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532684431) (lf 1135009369000984634) (lf 131405532684431) (lf 131405532684431)) (node (lf 66527500640313) (lf 5903597691702104670220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 1026922978548154426) (lf 882809993186279486) (lf 1237015)) (node (lf 101716973625493) (lf 7896134299634698403884) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691900403601361141784) (lf 139646433280084) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3178773) (lf 6789122473134578204686) (lf 3178773) (lf 3178773))) (node (node (lf 855771900802187406) (lf 95664357097500) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139650796044446) (lf 9371909855430677545006) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258153) (lf 1022399588717477908) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 846777894947979284) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 3252619) (lf 846773497706709024) (lf 1187975)) (node (lf 3959808043) (lf 927837191353778222) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 14362001492) (lf 6107521091) (lf 6107521091)) (node (lf 974947) (lf 1022421580829409328) (lf 974947) (lf 974947))) (node (node (lf 3288473615) (lf 11543085061) (lf 972880885416919088) (lf 3288473615)) (node (lf 131403384938639) (lf 125354929586266) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1144026463994544204) (lf 14027448465) (lf 14027448465)) (node (lf 208915598884972) (lf 8559982881516640485388) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972893719) (lf 125353251864660) (lf 140751985410136) (lf 5972893719)) (node (lf 8120639513) (lf 1144008871808548908) (lf 8120639513) (lf 8120639513)) (node (lf 1576312102422495310) (lf 125352379449434) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3375389) (lf 8560081961807954444302) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 15301640220) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 125356405981236) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 140754333892628) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 1153040261795479572) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 103364160110614) (lf 286731)) (node (lf 125906229502117) (lf 1026933971449659420) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 98962086985780) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 1022431474957811738) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3473791) (lf 7674701306558673305632) (lf 1812062219)) (node (lf 11068532859376786292748) (lf 1294420) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 138553766936676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 124808529936464) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 98961684070407) (lf 1044931877553291312) (lf 1543675923)) (node (lf 797232803100295312) (lf 9297942734051098345516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 963883575995449422) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153061709118554302) (lf 7010591487311040937996) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10404224881745549475850) (lf 125352379449351) (lf 1153049061244076102) (lf 10404224881745549475850)) (node (lf 103916399648923) (lf 139649654702126) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930430971941) (lf 1022413881831981068) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440941) (lf 6789077440436839301140) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3424613) (lf 7010555466210603302938) (lf 1597603)) (node (lf 92370185240710) (lf 8053800988) (lf 92370185240710) (lf 92370185240710)) (node (lf 963883583378350214) (lf 1144013269855305780) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906480301) (lf 1044959918857977888) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000833945388945089052676) (lf 117656804573212) (lf 972880884611612708) (lf 81000833945388945089052676)) (node (lf 6936768500368374268044) (lf 1135009371282964538) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 9298086856935755857978) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023543) (lf 1044959921408114758) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 835589) (lf 7674737348549831868472) (lf 46731190509587)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 117654589980756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293449) (lf 140746884366348) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615255) (lf 11543085084) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551150149804) (lf 9298086850338686091310) (lf 138551150149804) (lf 138551150149804)) (node (lf 108203214782563847118798886) (lf 1022408384407977998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 1153009475469443092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3408241) (lf 140747823890458) (lf 1368199)) (node (lf 12416524455) (lf 918828892587393068) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 13691043916) (lf 15638012103) (lf 15638012103)) (node (lf 7449747505) (lf 1022425978204897318) (lf 7449747505) (lf 7449747505))) (node (node (lf 113810124972175) (lf 117658348478550) (lf 846777896827027504) (lf 113810124972175)) (node (lf 91277957943850287122169870) (lf 117658348077140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656526) (lf 102262635282490) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13872496542763149099064) (lf 6493920523659648335884) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 87421443301523) (lf 1135009369605242938) (lf 972885284268736580) (lf 87421443301523)) (node (lf 134702322458773) (lf 9371873825534146887724) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232909840411) (lf 117654590013526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 1153009475066789902) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 98961684070428) (lf 2214830105) (lf 2214830105)) (node (lf 4228259873) (lf 1026916379398012974) (lf 4228259873) (lf 4228259873)) (node (lf 108807751456828358694338600) (lf 1022413882368851988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 1153022669609173012) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3449251) (lf 792721501656055840) (lf 1187973)) (node (lf 11745468587) (lf 95668115800110) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 983124) (lf 13758980235) (lf 13758980235)) (node (lf 811059) (lf 1022425978875985968) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 1026915281966759980) (lf 7305766433879904206896) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 125354929602660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 9371909871923351961676) (lf 5839167571) (lf 5839167571)) (node (lf 17249050813) (lf 7674566187574735667212) (lf 17249050813) (lf 17249050813))) (node (node (lf 3825475609) (lf 138546787287045) (lf 1153035866567475262) (lf 3825475609)) (node (lf 12416614552) (lf 1144008871808794668) (lf 12416614552) (lf 12416614552)) (node (lf 1777825) (lf 139646433280090) (lf 1777825) (lf 1777825)) (node (lf 3211553) (lf 7305739393590442262542) (lf 3211553) (lf 3211553))) (node (node (lf 12013887651) (lf 17046683676) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 139650057355316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 124807187447830) (lf 811051) (lf 811051)) (node (lf 3178833) (lf 1153006177068728342) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 891795195900248086) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1144027563506122780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834057990211) (lf 1144013269855010868) (lf 47834057990211) (lf 47834057990211)) (node (lf 892973) (lf 140752723329050) (lf 892973) (lf 892973))) (node (node (lf 11476770955) (lf 95666437472284) (lf 1153029267484344352) (lf 11476770955)) (node (lf 97318390292621) (lf 1294438) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432133) (lf 17046683750) (lf 14027432133) (lf 14027432133)) (node (lf 8121131109) (lf 17181925564) (lf 8121131109) (lf 8121131109))) (node (node (lf 3422773267) (lf 12483338298) (lf 882808893406216248) (lf 3422773267)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 9298122896727891165262) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 855787292689154060) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 138547391594616) (lf 1153049061915164752) (lf 837756402512576650)) (node (lf 9224227824150620029098) (lf 918829987132964910) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 1022424876948422668) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359023) (lf 6493947549655459119124) (lf 3359023) (lf 3359023)))) (node (node (node (lf 303109) (lf 3359079) (lf 1153022670011826202) (lf 303109)) (node (lf 2751782949) (lf 125352379449372) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 117660227125306) (lf 5436416071) (lf 5436416071)) (node (lf 909391) (lf 1022413883442593828) (lf 909391) (lf 909391))) (node (node (lf 112711552868493) (lf 8926461980) (lf 1153049058962374692) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 963882481047224396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1026922976333430842) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523800679) (lf 1044959922079203408) (lf 8523800679) (lf 8523800679))) (node (node (lf 83417800140907063963435012) (lf 983047) (lf 1153030368606601272) (lf 83417800140907063963435012)) (node (lf 11363716797751741530148) (lf 9371783753541599313964) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108003719927611542) (lf 8053801044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 6124994650483552600078) (lf 3244301) (lf 3244301))) (node (node (lf 105014166282391) (lf 94564040146972) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341871) (lf 95665565368366) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 1022425976594284558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522875) (lf 8560027921910960783380) (lf 3522875) (lf 3522875)))) (node (node (node (lf 335877) (lf 3506545) (lf 7674584212968361459744) (lf 335877)) (node (lf 15637749925) (lf 94568603926572) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 13825114190) (lf 14564335817) (lf 14564335817)) (node (lf 1657385143260479536) (lf 140752723427366) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 6420178585566483398790) (lf 10604306552) (lf 7969822198936891752496) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 10604183636) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465229) (lf 927853679464792140) (lf 5436465229) (lf 5436465229)) (node (lf 1007675) (lf 666609716973174796) (lf 1007675) (lf 1007675))) (node (node (lf 711652314142883974) (lf 1135019265209892940) (lf 972886383780364358) (lf 711652314142883974)) (node (lf 9002839869819446395028) (lf 1144008871808499756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 1026938369630568534) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227927) (lf 846767998940528654) (lf 3227927) (lf 3227927))) (node (node (lf 10805829777) (lf 98964099989532) (lf 10805829777) (lf 10805829777)) (node (lf 175926021586976) (lf 1135002771931463726) (lf 175926021586976) (lf 175926021586976)) (node (lf 128108407095464) (lf 124807187431444) (lf 128108407095464) (lf 128108407095464)) (node (lf 3260743) (lf 972880883537870868) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253521) (lf 3219847) (lf 7010591498306157215776) (lf 1253521)) (node (lf 11745452195) (lf 918833290633904180) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 125358687682646) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 140752723509296) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 927837189676056622) (lf 1153025970023153712) (lf 9731956877)) (node (lf 1450033) (lf 138549069316198) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1026932873280389196) (lf 6107586579) (lf 6107586579)) (node (lf 2089087) (lf 6789140486433576091660) (lf 2089087) (lf 2089087))) (node (node (lf 10805780631) (lf 1026938369496236039) (lf 1153049060707205182) (lf 10805780631)) (node (lf 1531963) (lf 9297969756748374245422) (lf 1531963) (lf 1531963)) (node (lf 17248755921) (lf 1135032458745266276) (lf 17248755921) (lf 17248755921)) (node (lf 3178789) (lf 1153022669206519822) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 102260621656092) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 7896125296833490157620) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 1153009475603660822) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 140747555454998) (lf 1138823)) (node (lf 56628003266595) (lf 8053751836) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 1022413883174158368) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 1089564) (lf 1153049058693939232) (lf 13624270987)) (node (lf 97318390243469) (lf 918836589168787514) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 918836584605384762) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566549) (lf 1022431477776384068) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 688133) (lf 1044938479991849016) (lf 14161191059)) (node (lf 3959840787) (lf 11543412780) (lf 3959840787) (lf 3959840787)) (node (lf 119311441748167) (lf 113257751461966) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 1044938477039058956) (lf 3449251) (lf 3449251))) (node (node (lf 102264984453258) (lf 10603888668) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227823600260169882) (lf 918829988340924462) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 124803965763596) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375413) (lf 1153006176934510612) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1351813) (lf 3506535) (lf 140750106083354) (lf 1351813)) (node (lf 3288670245) (lf 139646433280028) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 12483231802) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 936838889090973732) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891447050372) (lf 1294341) (lf 1153018272770555942) (lf 918828891447050372)) (node (lf 26941189349391) (lf 113260301549646) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967751) (lf 963872580879171642) (lf 131405666967751) (lf 131405666967751)) (node (lf 17047675094) (lf 140752723837016) (lf 17047675094) (lf 17047675094))) (node (node (lf 83572884127876) (lf 17046683653) (lf 972878680890736696) (lf 83572884127876)) (node (lf 101716973740197) (lf 918828888023990316) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 125352379449428) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 1153003977508569102) (lf 3211535) (lf 3211535))) (node (node (lf 105014032031887) (lf 11677319196) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 8412679163596036030510) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274537) (lf 124804099981326) (lf 7047274537) (lf 7047274537)) (node (lf 3473729) (lf 846773496901402644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 335897) (lf 3424627) (lf 846768000148488224) (lf 335897)) (node (lf 1400875) (lf 1144008873956327468) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 13825261646) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 124807187660848) (lf 974965) (lf 974965))) (node (node (lf 7600842271574514024582) (lf 139648581034110) (lf 855787295105073200) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 1026938373388664918) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436448785) (lf 9371873843126332932172) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 6493947545257412608012) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 113257751363589) (lf 114361826525264) (lf 1253401)) (node (lf 3825639465) (lf 9298122878036193493036) (lf 3825639465) (lf 3825639465)) (node (lf 52232909938767) (lf 1135024762163871830) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 846773496498749454) (lf 3162395) (lf 3162395))) (node (node (lf 3422855203) (lf 13825064988) (lf 3422855203) (lf 3422855203)) (node (lf 5033730115) (lf 113261777895476) (lf 5033730115) (lf 5033730115)) (node (lf 893027) (lf 1022435872601735188) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 1153025968144105492) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646745) (lf 3441021) (lf 855787294031331360) (lf 1646745)) (node (lf 12550758539) (lf 1026919681690992692) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162573) (lf 139652339056726) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056439) (lf 1022424879901212728) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 891809489551409200) (lf 10805715085)) (node (lf 3288702993) (lf 6641611587432091074604) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369477) (lf 1144026463994839116) (lf 48933972369477) (lf 48933972369477)) (node (lf 14093884496544365527102) (lf 6789194529629104635916) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393365) (lf 117655797940229) (lf 8560262135479863541828) (lf 12416393365)) (node (lf 11585104751532957909018) (lf 113261375242286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140751985574048) (lf 138546787582054) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326245) (lf 7969885230639977381902) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044227608580) (lf 112155823800348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115941660810297348) (lf 9371864822732938641460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056431) (lf 1022405086678351898) (lf 2056431) (lf 2056431)) (node (lf 3490133) (lf 7010555464011580047382) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba637487aca5bf221439183d28a3f147c3484831836247ca3d1c337106221543d152dd8f321eca3c7c78f0ce51e5e4448796a5b708dc72a52c5a58a019296cc2d505ba0e7a059c065258a02ca96bd1d10f751cf642a8830818f010c43a873d018d4b5602180c6a5a718ec2d6472b90ce1cac03247758fee074c3dc8774a54b019495281f8a5a320bc437887ea59f14940e452cd900e1d4e43a8752a59720f440c52af83064aba42ec87d10ba19ca95cc1d325721d5a964c8090e9321dc3a452c7887e151a962d2b30e513a267448e7907a238ca961c10f029548360bd81568e6b483439a52c186322fb295fc6a510bf21bc42f86729017219c40552bd8eda4aee43a873ca573219c3b8529da5724a746a952b98ac2159469052b7876a310295ac7f1256721dc39a52b1830a4abe0828082a55b041c04152ab8e6a21dc3aa52a98ff21422953c06503f64a963bc8728a547151c396c0650e5a2032950c80b10ce1fca94fc04b05e9206e0c38082833b1ae42b084f30aa6206c41487b511220e042f5870083370674012819aa53b158c68b46e1a3561a7c2f186e0a5370e043db8558a53308fc0fc52978c421b9a94ac32b065211b2933c6db0c92499a3dbc7b70f8620728e6c3b5239a0dfa401c86f10051f9e31b84d70be61f9c25a529390521fb2930c6350ac21ae493051d98dae06348ec52918f861eda41ec8551079221e44387ad0df71b4c37d866b06f94a3e8e88878a51b086c945c65705ee0bb2944c6dd0dea19f41cb52278b0a489a943c6b70c761be2942c4190b594a0e2da8656a50309641ba527f88aa020a3afc8750ebd211639680648fcf211443e87e68f5720943d5527d8dba0ef438747258e4a1e2a40ac8150df149ee31a86f8908f211c2f9487b8d7a1c2238ec71d10f5488626b865a902b1b54443888b0e4a1c7443c88152442178c373527984f2183293bc6dd04f20ef432487110d0a0e7a93ac0d5099d49ce36e8279077a19241cb86850e21204e44488128dff1b4c37f468390f621f43de43118dba0efc388430d862201e4186453584520bd2297c5350d0614ba938c47308e200c2937c6d30dc248ac936c6d30d6e18ec37d526b84b6175a2d8c5850b6149a6235923aa4cf0ef4385526584a2092c2d152638b1608b2930d1af0df1210e39288430be5497e2f988791112210a3c9c7e310521e4a390c7211035497630f925b8ac61b4c92d86e110f21c9440988870f81496e2b184650c821b4c32f86630df2473c2a8525990fa2052236c46f08da00c292bc6f9239f473c40a5255805a06621f6c69101460fb40948030a4a70e9431682b0a4a30c0432b524f8b6a16ba926c83b1119492e2c4858b0061492635c85650df11f8642a87e0a48f185c26b8461248b02ac242524389aa133a920c657247f21ec43e884ea47b469442652298c2e48a432b87971112213291dc62f20b548e631a92378da61bea91ac3010cb548ce2c386a90c4a168a918d0951fbe069c791522f81aa09e41dd82f0a45b161c314905aa457484c443483b90de20ea914c26105f60b2a1b7c36f0be5489e20c85b0a44b040418952238be6206442a8846a4431b542a886630dc948762fe85f524391be636986f8a43f135432a521d8d52168a90dc551090a485e90b8812a433221c90bc8890fb948564099213911221e23ccc8550f311cb6425872ca4230f8c215435b809e0b6c1164351807e092c0f2821485af0d4433e835a8457013c12682d7045502e601d82a30171483e3a4920d90ee1dba905c11f023a1a4202bc05b00ae0224056520986460e5a903c44b097e13aa902c6850d1e14b2901c03d02fe020a900c44f23e947fe0f28212a3fb0d541a886ad23f7095c2eb51f986aa16642055061849a092c158505b8dba09cc30640018022000428183faa0a7414c830823720b5414e11e824320a50aae01d82ab093e02f28fac04f23e904f608d813c87870f0c32483c6a3ef046c0bf813ca3eb08bc017842ca3e7060c0ec51f180a2113c04151efa13e194c84c51ed85460c528f5c2a923c147a608d83470279479e8f080bb23cb18bc15841978716065a8f1c4590bb1478601d80b88ef321dc3bc51df8496013c0f2822ea3bb013c1268230a3b70044002800100ca106c39387d190ea1f42374c72510f21ba28ecc3830ce2155a8ebc273056e0ac41ce8095020202ea148c1f70521475636c86250d521bd23efc5df0dd221e439287ad10b60df42f786728bbf177c2f2867306fa1e3e42f886f0f611c7e08c814285230fe435180ab0b06165c417871f0f1e1f7c14885f1090d474e32584d2a3a322243d651cf8e3a222a8e6c66b0df5472e21380308523188c14851c986460d628e3c81309e20fe439287f90a0d47160e282dd038516862c385a0a3871d5c43387408f831b4c32084650df219a42a847238e461f028e0c6e70bca0df28dfc403006146f635086210dc546de1bf8665236d46ee44587af90fa1eba148c0ab052146e618c837ca36f0e042f286e2a36b11542ec51b38da6204c40a87250e3a21e444586e10bba1be28d8c73d10ea1fba8d7c5f311160dbe43e884486db0dbc03e836ca35b1a6c1b086cca3571b542788550a3530be432183b707a61bec8d3c7bb234b222444351a38e4222428d0c0ab1dd9467e03b807d0629174e1338263161917462e880810ba5) (ReplayFast.packedGroup 6 0x9e417a53278c4a4c9a9a7c3f925314d3604d80d6a6971c744355349824205e40ab534789ce15fa9a2d261005a10aa9a1c25d0ba94d0634b85b70d954cfe4178816a67b1ca43c38220a677146c4018816a67305fc0a0533784f20e5a99ac09b01bd4cce2fa85a0a5ff4bfc88853318b6e48a630d9228a5334a648d5532f841e0d4a996c6210dc51b8692c871d0dc14cae38c873ea653052c3a9871aa64f1aa42d0532581360362991c4e308d61322990c64910f54c7e324870ea63b164c98dc50726331ffc41953178c3e1b8a989c26726254c5690a86e2a6271b8c9478380a5b31fac40c52d38c8e21ea961c4630aa14abe20885ac8433094c10c529b88ca154294cc507252f1fec40b52858242055a930c52f0a5a13ec0ab522987f2164a90dc25b0bb1484e32387088fd31fa4401851aa3f303ec06e51ed84c2211a265c601099547a61f1842ca3cf1c5c38d51d98a761b228d5c463235502ce01980b2a39b1b5c8e651d78dae4a6a8e0c6d324c11f9e23087e6a3731b5490d51b7808247e28d4c6dd23ad1f7e36887de91131b448e0487d88c647620cec6d703391b8636886e090ef0bec91445e18076479a2efc5e10bbd21d636891b690df1b4c8d4486d8d764a123e0c5630f81219e36e92d890cb1b5c8dc4863808a4b0a430c58525a5216e12c92ae90ab1b4c9094853806e4a62425c6d1252d21260bc836a8a6b09dc29a4001887e000241bc17f23d1065e04a8196905b04048f643818dae0e022c9c5830b2504de01a81368b5b16142d641fb806e07ea0fec03703f907e601b81f887fb00e41fe43fb80720fea1ffc03907fd02c601980b0815b00cc05640af806602ba0a5c04502950536022814c829301140a4413b806a04ea062c0430189032602180c8819b010c06640cb8086032a111c0470445089602382248443011c1104401807210020ffc03703fd089e0238226827300d409c441d8092107220fc049083d106e024841a8843012421046fd8da61bf22d7c5850b5d1e3643e878c905321f4416473191121cc23fac889106d1f2e42587ca8f0b212c3c2477b90961dea39cc84b0e711d0e42587428faf212c3fa47d590961f5a00bc867002d1f2643387c88f07219c3c1475790ce1d5a3a5c8670e951f0e43387d48f4b1f0c3d247958f861e523b5c7c30ed5201641488048fff20a43ff47e390521f8a3b4c8290ed1211e42a884690832154429482f90de21b23d0c86f0f411fee43787fa904f21bc41747b98f72209a3e7c7b90f9d20963dc884090231ee440847f78f721fda3edc7b90fb51e1e41287868efb20943be471990ee1c623e3c8770f8d1d8643b87608e5f21d4397471790ea1c5a40fc875103d1e0643a87808ce72194339479d90c619ca3cdc8610ce51cc642d86728be721242f943218f3a0c82397c79b0641019639880648e531cbc03247278e52019238dc72700c9005e38d80168e331c6400b531187f2186c3518487014e0adc0f98596a49f18cc2c2924e86fb1b5c1be43858dae0e121bfc6d706fd0e0e36b83828dcf1b4437347018da61c022aac6d50aa9156636a85588aa31b542a845538daa154a2abc6d50aad16562c185948b2f160c2cb42918c460a42982c05126094836026920ca4fb192493e487b8db621ea1adc24d06b502e608080b8a4cb161c932521180a24842929c27324a548be325922ea493190492452098dba48228ffc24b23fd47de01e91f6a4030944900413d807a04f2155c1030555478e12e91e2a3d702548f5422d809e08b2117c04f045d08ce0278232885b0144216443180a210c2215c051085510a60288428885f0144217470d8db61c32385c6db0e151c3e36d870e8e131b6c38447118db61c42118c04f0461084e01f8212873f1b741cf40bf807602fa05dc03b017507c62c581f087df16241f74143807a050a09fc03d027d036e02580da81bf012c06f471f807a1c7a0acc04d02b1056e026815a82bb01340ae40dd8096037206bc04b01ad036602580d8817b00ec05e40c1807603020a0c03d0281055e0268156828b00f40a245a38b0e168a2d3c5870b4d084601f8210843300fc10c4215807e085210bc03f042d10260208408880f0104203440d80821032205c0410815103e020840e872f1b741cb43998dba0e621cdc6dd07350e7636e839ca37b1b448de45a58b0e16922d4c5870b511bd636c86f4998f1b446634023807e008a931c04f24c51c5e38b8016a61f21a4364530da226443436390dc961f0bf41808b0e87d710b42c483eb0d214c2e348812b23454c26303827f04fa1a44983c4f909f600c28d1c6070c0a029492547eda11a44841e890ec896f1b4c32084b70e02468c3f6530587d210aa663c6d50dae331a981c61d03ee0a2a980c0510a5d4bfe8a183d121394bf60dc857ea1933dec16190c8a5f740c40d18f0aa5f33f3c0d09036a5ef11cc06880a4a5eb061c1b552f388d6133a011c06b00460852978c01f00420662374c6d10dd1221e8d2882a8f5b1b4444347258e4a1eb2977c69d0c321b8e36886e28f2321543c852eda1623f7419a9120a04711948d54fa1a0463e840d28eea8dcb1b4437251b984ce46e2975cfaf034a3bd2974c2950c194b9e7d78ef5034a40aa909c4f30ac2154a443c6e32426221a3f5c8550fd54b962b086f8a5c74b8477681a520494b860d081a71dc1)) (q (ReplayFast.packedGroup 6 0x549e44088410ca94b9635c92e4a6bf170c3645181a3024d7c8cc5525a522224c91b55238b6a18cc92854f1a9e21b22a90c6c92a3f4d4c2d6551d8c8e1322a8dd2370bd60df2a8cc7a1105e217c19c85010d99545e3659515905e2142a89c5f10bc65446180828aa4a3185c928550f83aa152c2bf550d90861e2a3cdc8470f35542ea069236a68f075c9a343e787ce101c1f1852caa131cf440c55078b261204a82c7e31065540e22a840eaa0318d41da9456a5af4b5c1e948578fc6215aa7fc30107a553f60bc825d06e553a631a86b10b8653a491b54eda9da223aa7dc32323920d4c0bf813ea9f3184c37348299052213aa1fd43f111953de2e1859529eb53c436554f38b86164aa78c82910d54f3639e93cca9df469491b54ed9082195aa75c8870b294e8e31493a2a9d348f432a54e78d3e1b8aa72c02b004a0544a0b54e3a416530aa70c33503f1537e0ad94dd824a048c34854db812603dc8f080bb28b2035ca6cc46b0c965272a6bc7db0e89535607480af0e6e1f0c257841aa9a703e40d881d8a9a352f438d54cf8a065336087813aa99717d430084a4a993128c24a860c8eeb03cc3ba84e0a98f0ca413e839ca98b10d41ee81390f9e0feaa61c17d027d530631485a2a97f1dc40e9478982f2093c1b842238b56088c21087db0f1152f63a98148a97700cc077871aa973131c21554b78a4610b2a5ac02b004e067aa59c18301f249faa58c1a7027152be08881a1027152b61a38140a9571ab42d454a98fb61d72268c50307ba0fea265c4cb09a1529e1db83b318855296023803703b64a9c11187810eee1c6c2e281faa7d301f49f454a38292004c11054a1889e10ba979c64725e5527e32483c10e1d527631793bc8f9f1f3c3a8549b8ca64672953c0370b7a16d495354998f020882a4bc45b0bb152560c38372a9271d4c43140c7811e031a906c121241952463099240a91f10ec395548d81020c4aa45c5f90c160ac224fc48f093e1832a44c16d021e521e28a814aa90b016402d86c706d1520e0938095071e067aa40c32706e151fe3a58740a8fb1674205547b824e1a42a3cc10f027151de2738428a8eb07a410a54738b360852a38c24b04591d3e2ce85da8e77018402e806303f21df43a7873b28df04dc00680aca8db14940ad546b823604faa34c111034a04e2a33c095017551962cc85daa8c7076c1125461810e4b54057945fa5661cfaa2ec13727ea052a064c0870191516e2cc840aa8b3024c07b80d88df746948e886fa8f7b1ef43dd87af234a1beaa2bc6d728aa211c3d9888f0df55156333866f28a748dca28d1bb06f9513e04b944d820602ea8e5d307282e14b40aa91caa897094c10a5241a4821b8aa24c2550425511e0b19431022a1d04a22c757029549fe020927ea88716742075441878a03541e3543f905e1b2a9b5c56126d550f635186a50d2e304aa1dc6d50da635caa1cd2d10b2550de335837ca86b039c072906aa86705fc1a28374a863023c96a4f4581e603a47a2542f806a00e401b8fb4a85b110c75b542b82fe0d62a14ceab1ca616ac75e54278efa1ca2a12cdf52847144c75a542180fe02041b9541380f2504aa0fc07900ee0dd2a0ec4f309de34eaa0dc17906e55066a0c8c2f0d4e352aa0cc6990d36305aa0bd3070a614d9e3509366a82b1a143478530a82701dc1b9541184ce0b3aa07c07f06e547a622491e8a81b20bc446540b83b607e2a04c29f042510162d0840523d1500e139940327b9501e0c08144a80b09cc1cd54038cfa0e72a00d22b0dcd4ffe195839ca7fb48ac37253fb81fe03029fcc17702b94fde07c80dca7eb1d243aa53f38d560e8c19186f50bf60e729f8c13506714fbe1218844a4cf0ef413c92670d0a0e7a9f6c6950dc94ee630d93b8a7d70c641bf53e980ee0c4a9f3c279073d4f962318486a7c704d428553e190261d9a27ec12909fa00a40cc53df862e0e729eec62d074a1bd29edc61f0dcd4f660908158a7af180c1cf53d58c5a1bd29e9c077027d4f460558486a79f0d741aa53cd83e616529e5c1f70d4a16529e4c69f0dc94f1e35586f4a78b1acc42f53c384de0ad29e0c26f05e14efe3568690a77b09bc30653bb8c920ef438853b987f2165a9dbc20f06b14ed62c683fca7670e3c348532f8d5a4cba381c70d0e1e1a1438153b18c4e4ebe35685a0a75b024c018419d831a06729d5c6950dc54ea635086e2a74f14ec28353a582ea055a9d1c20f0b454e861918398a3db19148f6539f84fe0e6a9cec6a10dc94e6e41786cca7331cac3a053978c160ad29cac17b02b94e4e12782308e07180c1cb43ed8e0a1c0c1f6905aa723060c1b9538f87420ad29c6c32306a94e2e1c5819aa71305dc0ab53878e921c9a9c2c20f270718a42d453818bc61b8a9bfc31907054df61318380a6f709cc1cb537986461a429bbc72111221bf29b5c6b126d5037e38e86e2813b027406f537584e648229b9c09723c14dc627886e087cf0f9c203536b8d2a46ce8d985510bc617a4371922b0df11b8634f86e123661544445936aa6df1f0c3f9536da34a15449b5c5e90df14da691586e2a6cf04d428586e326cb1ffc44153638fc21ff29a7c69709e614ec9a7536182fe0daa9afc5031fd14d7692c8550a6b71044264535987f61f3c03253578d2e164a9aac86d0d924d4e3fa8868880b189c20285a0a6a3) (q (ReplayFast.packedGroup 6 0xdc71e546f888a110474f52a583b64a92746cdd7034238226abc62d0cf2160437a85751aad39ce07580f31b35372e3a4946e9aaf18b42c086071ce6569c15882b704b2355c0bf83729b8f12842064d578d1a161c2c4867906b250ec1ba818702f2355c25084089aaf1a0434585330b0e3a346ed8de31b8e37646ef8dcb0a2a16446ab85bb1ab13a3634586810a663a4c7468def1d163a4428a95798a0655e469855a78c5a19e42c086f50ae2569aad7c03500723762ad3cf87068e1604ad3829f1c4656acad6d5611d2556ae6c981a71bad569e2c08e8f1d26194c72f4e178d021a2c29685fd0c0a13246e48e291c4e38acab38e171c5939ce31686790b021bd430385711ce6569c15895a9868e3e1aad3c62d0b0219e437a85711ce656960bf95a384b20dcaac7d589027d563602380431b5d4b8604980da9ce71624739942108554186830822e9ce718b433c85810dea17f430286070d1a0a0473982590ab615b426780fb0626034c16e80d501760e5c0cd8e232b1e05c4ac6956125c2375aac6cde31b423854970958cab431cac23b87f309c139ce31685810c0e568415a4e479c8e39cc11c8e549c8f091c11e8e46ab4317f430284cf2b3f03dc049855b017556763ac814a9b9f378c6ee86531b9d566e0d08e12ab3338940d08e0aab2f38a40d08e0eab2b5584762558f9d7a377c70881a12ac150ee03f943a9aaf161c6ab85c31ab953a630894e8aac3161cab04581874e0db42c0543b81020dd270bc4ad0a1e34022c0ce170ade563c70b83a5074e1bbc75f85fd0d021c240e68580a6df05dc0db81d88b0355c42c08ec49aeb287c69b818d1971333e0be81448b034dbc36395950b0216d46678c2d1b0235ac18c818d026a0ed41bf81a90ed21ed22c0d43b0b02161c6658d751852359c6be8319031a1a9c27883b50d6e1e3c1bf55958b0e350e69f85b51a85564e0b385132b23052c9668540921f143c4874e179c2e563e3778e86ab17046c0a15561aac255ee2dd85c31469385eac58e172af60e9c3778de51d764dbc15181a71b45385eac5816f0dde385a9b7d36f2ac1385e1d382810ab605140a18077004a046c05d8e171b46068cac6c0eb011202b439ac73503a5562e3778e309f0f161c2c58f86aaf755c4abd5589804a02eaac3c4c1085556162c88e24a6df0d849b7558382c6052aac0c7cb0eb155fe02480451be555f61e88e6aaaf71bbc76255798b0e34bc2db8d2caaef1a043458530aaeb3b1475f86c71d0d55ce2c5822eaae3161c2e8556f86c22feaab6c5870b16095c10a556b84ae0aca98ec61b07f24c72ab4cea70a063afaab3ce250a0638aa44cc5870b12102a44bc8971132020aab2c49708a210227bec03d1ef955862c3955d946e16d451d546d82fe05129d1c587143a16d450d536f8b0e27542da89d2a403222c3d7837e9f173a141e88e729f0f095410a4ebb9c623a1c1e88e769bf33ab475d85151bf10dae12e836a9efb046c04a924a9ea72074948837e9e6b18d4358923692ef1ab49d14915889e5582029c04500a63cfa396c72d0a81243e22184ad08364dbc27047898c5216822cfc44f0bad0d3e0bd946c80ab00b40ad405392ee01247c089150a4a3e1caae834f1e6a014c7be83e32abe1ab42cc859f1f15014e1a78f3500923e0448a85251f0e14340238f5d0a06014c48792010b1a0d447a983350f123dda029c5030a1a001c0298055065e558e09d898f8ea220442a0434faaba01247c089150a4a3e1c4bb80471eba1c7c1a7834b0d5a3d4c7bb955f1efa263c7c5956184a2175a4c7c6c70b22263aaafc3e3081555760248f81122a14947c3850d008e3d74040844f089611248ef822f1f163df47a9802b0b2248042818f35298615fa900c00b00a601544b6c54107fe25a63e5880c922b011c7ae80491f0248047c5955d1f0e245403f80810892056c7be81191e6a140c4b686c706e63dda48ad55d1f0e01247c080471eba48047c5891502b605dc0ba81791e6a3ddc363896d0a063df41f18407092e15fa48ac977005a046479a859f0d5a102c7be850312da25a436385911eee0d247a9459f92ee011c7ae87891eee1b1c4b689150a060cd47be8f530b3e102aaaec0491f0205ecaadc44d0a9925de0248f8112ee55660bd8525089a056c6e2c02d0859370e294815a92ef25dc7a780471eba01247c08dc51b865564016802b024608bc2948081085955660bb80471eba01247c08dc51b86056c0ab8529036e07b47bd822f049a093c7b483cb1eed25de0248f811b8a370caac89770a5314a42958690aab3011c7ae955903da556ca0d8f76aab70f441e68f6904563deaaacc24d049e555e7b483d11eed55563b78749026d25de7c380471eba01247c091e91efa477c9008f530b4e3e2c2c8896912ee14ec4c75553849e08baaa8c11902ea056aaa7c1e50421553608091e0aa970ca413e8396aa9305f40a055478b52095c2d055458c5e0adaa79c69729e5550e07c934caa83013402581caa7374e6c446550787f2541aa9fc18306e91b8627885630dc154f60158214aa770e8c9e351b38d7246ca436c58510d954e690a8556aa6f1b8c90a929aaa6b191c1885533a65a48fc9285531a55e1322a97c6e326961b22a52c2432949423e835908f079641e2a96c41109aa13229aac6370b0a16ec9aa552b82f20572a94c7f510f1) (ReplayFast.packedGroup 6 0x145c87451b787ba116c022833f021a008400d814b0eaa1d643e387d5108a106c07084a70106061483380f3276a43921b8c45b005600b42ce8215064e0dc48db5581805600b4ac09663a8fa4382ac0d4890eaa1d240b09581299e16341978214acbb0584022833f004a116422a90e521c252ecafd8f00867f0cfcb3190ceab03140c1ee94892b020ffaaf9c1a12be552060c284c2a5eb0a64a6480ba931f0cbc1b6437188aa00b40c3945b25ea52043a78358867f59747fe8235005a0cfc871836d065e0c9cb4083711f7e5a141ac947d131d5a161b88fbf2d020db4197833f21c659747fe8235005a1ab4b3c898fa1c25a1428a806300be533c281898ead0300acb4056878362536ab42d49521cd5a0e01291e092db018c02f896c92d325a42a05681846a5a0ab3fc4a11e010cfe11a802b2cfe439c19f83711f7e4e441b69067065e0c9c1ac96812d0743ac11e9656aaab55540e95681acba3ff402f810d005a51f487094cf0e8e1d4cac1965d1ffa587e28990e886e308d4015817f06e2587cb2b433f867e0db248ac22d21750cfe33d86751cbe398c19f86ad214608dc12190bb122a43aab3fc235292959f62508f012cf70694b26567988aa102ab3bc44f085959d61088789042959ce0d296719e0259be07f966d894202eab35d6671e0159a60c3845b0a995976b31965ca55b008400d84512559599e23b966581fe02eab31c235005608ecb2b56618a1e43a2b2fc1a120cd59768678179046a0dcab2dc0bb1e015966092802b29ba0cfca395657845e42eab2ac5032ca7101c870565187c61124203564f81de11f4057564d811202bab25c6bd2bfd58863f987f10f864accb109649886e106ab23c1632572052ab22c25d0105590e071847d096251829ecc1af27b15906043963f81c64b52b1ed4db1ebd58ee090815aac7301e41b987ecac6f024c07b80baac6b06ecb015633894e130487183dd2c63145c20d562f8aee43b2b16d45907764b82b15c25723e158a627087f30fde1f2495d83fb00224b5246fd1c32861237646f88dd0105589e323870eac4b15ec8765623887a1382b10c011015d587e11d8237219e0d1c851561d823657b2a47c049291d586e00d8021010507a60f4832cac33006400f80828693482c09f433f86920cfc3485617886e12b42704dcba566372ab0ac3e50811584e2508406a6b301241ee93588697467c13793e8868305041a0834b0d214ce61a29338a95f05a4a5751f7868a47da04bc09701321832b08c59d0811583e25892d4a8fb1154a3e560d85920312aa7c24b2a9d582e25792d49aaf00d46ab5609806a05b42218d56ac0f06d4a6d560587ba16ac20e534d837e4d32b01c17b27b1580607b91e0898700ec07f8082897b12f4261860cabff191c388486587662192afec3c1045913161da82630df50b8626284c70c190b5616a82e10c1957ee219807b0f8a134423b80baabf3044419a8136abef11543a755f583b6011c39387290ef21e1c0fc82f904414fbe01b8167008a111c9f755f382c6045495c8148abe3263c09c55ef8052036aaf6c181027d57ae11b81db03f957a603b807b0a99483e0e9920f02714ed622c84eb0baa11dc9da55e7807210fc42255e588a2578e24b8406abc31aac3548214abbf0ac415b81010175577612c8848abb7026c925544781ca511aaecc04b00ce575e17a8312abab0ed454455b9ab7239eaae9c0e51b75572e3298e28a747140c9d155c59b9205b471555c18b7634f2adbc161021e0522a37c5b519f54b6e2c38c270b7630a2721d46f1d4a10f475b4e359c6a4b6c7214db382e205a46ef4d57908a1d3409c45818b02355cae08db32b9937be07b809301ad36ceadb868d0c0e16046d9839d0b12161c33c8def081655c4ae08d57053e0d4cae98e8d1cf6501c7498e091c763a2c74885910d8e332c0c68d66ab6f36ccae085812ba656be70481a31b2536ce2c086070c5a36ccad782b704a60ad2ad7cdb300f256ba6d9cdb300ce56bc0338021003e18b42c086070d1a0ad4978819f072e0eec1894db38b0e18b433c85811aae181c346858b2b8a36cc03b8101056e0854a3583549b6718b42c08def0c0e509c0418db32b5f156ca3355ada9261c6a6d9c15f0c5a16046ab85890b0e19e46f7840b2ae2570430394270d1a162c15b8215065e0d5408d81812496026c73d8e931d16364c7488db3088e092401c80eb0d8e010cadb5427807e00ec15b4defaae257046ab862d0b0201b403a807b00fe020421995cb2b5a57141408e931cf609240b795d5053e0254a338f7d1c76492c250849d2b5e56e40908e8b1d1e37bc2c880f3008a509aaead46b2b555716303868d0b0e162c33c82b505623df4ae255cbab82355c2c08e7b2b961604ae095d31d1a01fc6ab86790d1a38240d18d93053e0d4c0a255d38b0255c4ad655d181d6573e04480acab9b39ecae5c3d11cbd512e2c3858b28955706ae0862d0cf216042b686f4ab9303d40738dbaab8f156c20655c586aa0852ae1c175023204faae0cd570c5a19e42c086f50aea161c2e88e2f1c4238ac36385870ba238bcadfcc8d0b6a324aadec3c10e2156ee2da8c2cab73375c19a8e3aab6f21143d483689aaf355ca07c58704ba503c2eb55b587ba243aad9c0fd012656c624e80baa8570db4a1583729c6b090c11e8e34a84f509c0ff55a78072)))) (q (q (ReplayFast.packedGroup 6 0x584b4b433388b647f419f810d0042006c0bd808301c20ccc6ab84352ab2438a199c121205a022400d845b004205ec041806102d205ac83390cf2d1e5a3407c966921ca3d7c286852521c60f74a6a42899f7e397c731828902c205b40b58ffd21ce433c9df94dc85133c0404683f31f7e0434010801b005a04e419980e101d603bc071906721ca3d7c22c968f0106439c0bb8289081356047fe43f58042006c01684c129ca10a2199cf01011a0fcc0868fbf23fa0dc4851833f005a355c219833308ee0fd421f965287eb3efc1b890a307e63c04046833308ee47f4086833f1aae10cc09c87470ea600b48739653086600b472f8e63086a438ca5b94dd2d2e3ff21b5c477086616341fa840921c10cce8fe810d067e355c21981390e9a1dec39c8021003600b472f8e63015e003c0448087205a3d7c0908129024e3ff4348833321ce52dc871843721ca03f40418187219e0cd40fe858d0bb50cce086833f1aae10cc09c802d2c1256048728289ab0e438a046d1fd07e60dc48518fbf006a0cfc086802d1cc2397472f8e6306d6439c0b685030a0a140487084550816101c2cc8477092e43940778443108a1c9c39580b30e9a4acc3f98289050a04dc0578333011202348168129024e1a44357879b0c6e13821b5c3f306e2428c7df845b005a397c731836b1ffa05ec2a6856f2ab2149c2b5906721c6537487490e502d2516c256843721c211f43ba436b82c2043425f8137065e0cd4867818706d512feb4c874687e70dc48518fbf07e604cc09a94c5276a3c040d2902d02423ff4a3b84bf008a00d419f802b005a140cb2a90e1092e102c872858d01de110c39387792bd6595a9dac025004203fc05d948121ce140c9da548188b65202a62c133006a0cfc0868025005a419c0d081a7205a3c04090953f1ffa011425f944d21ce584c870944f21ca10f442287592b061434b34856d0fd9513e081849d289e1782a26c5032caa4ed625090e087e70dc48518fbf004a0fcc3a78ffd276a419c0d081a7205a3c04a6290e72a7e58e4221843f21ca438424b944cac7305840228035067e0434422874d02760cbc19a836d219d54fe07080f328ce127487254c582c20434a629697030e1d548678749066a04eaa62d61b0ada58e29dacfbf07e61d3c7fe837121464ed4b0d9477020e43940708161008a00d419f810d088621143a6813b28e70cbc19a953f219d4ed67df837107e61d3c7fe93b51e02058402290a3006a0cfc086802b030a060c87390cf066a04ec3a6877b28e6502cb2b5473867e02a44228443057315cc87242af855e17ec15c53b582c2428c19f810d004a008401584c301fe47840c185e10502433c137833502761d343bd940b12291d3e0108121205a06840d290671e0205dc26143f380f610cc227845908b6115487190e521ce43840b684bf1ffa04841f9965f205912fe22d90e702da113c8718433021a4ed4b2e43f3806a0cfc0128e5f1cc6048481681a51e02581c05d8f5f08ee58f21b8cfbf006a0cfc01280211cbe398c1f98ffd024240b41b884bf20ce05dca3994c50e9e069478084c301fe581c05d849d2ce6113c7af847721ca4384871963d81d24d62a62c02d28fa438428194778ade439a3a7cfbf07e63ff4a3991fd097e419c0bb8371067e0434012802100361d3c6ab90e101c2020c8f8845921c64394a6280ef08ee596aa39ce5f1cc605b40b590e7219e59649dfc5272cd147f601593be8e9f0fcc7fe84bf20ce05dc1b88fbf067e0434010874f24fe438c07080491aad12fe01696631f7e0fcc7fe8121205a06840b48371067e0434010801b0056397c73191fd097e439422c808302f6053c8738503277e355c07580e52c7a3c029dfc0472cad12fe1f98ffd024240b47df91b721ce05ec22d84bea36f03cc0d08169021a46da8fecfbf07e63ff4090902d034205a4086807b00ee038425f90e7236f140c90744bf87e63ff472f8e63024600ac2a6852729ba59648fe94728977140c2b590e686e30fcc7fe802d08660dc4871874f21c210fc21e90e721ca05ec29294772c350fce7df802d236e438c227874f21c25a2421e90e507e6561c7af43f382c210fc873810d005a10f4872844f2d1e419cb4996970eb21d0c3aa94b700ba00940158e5f1cc60fcc78082ab2d22129c25d84bf2862183481682990252049c10893bf04255a4600d91f1089e00b4b4843f3810e0fcab49c43d21ca01740b080fd02063d7c78081a7010e0fcca58c76f03a50fce0d3805d25661d2405783f329615a3e0c281072c355a268db90e31f7e05840228035067e5a24b479692ad371c6cb4cc7532d2d5a4e0b08045006a0cfc00d802d23e25a5c3ac969310895a5e0868148ad270614833844f01e603948728f5f09825a462a58428ad1346dc871874f21c23efc87396892d221634281844f02c20434016969308021f143a99695885a14340a55693804a11dc05d8f0108fa43942b890ecad2305840228035067e5a3e08680e129a15a3603b84c3020e3c0423e90e4ad17127c2755689a36e438c3a790e11f7e0584086802b042a0cbca679685a97a1d1a3a7c44f0e9d5a0607790e487ff0584086802b07ba140cac094cf065e08542c683ff276a1f12ac0c10d0e8e4ed63a99486a36f46dc1b8c439086a439c1b890e0a36f3efc0b080352b02439c1b890e1236e) (q (ReplayFast.packedGroup 6 0x1176070802502ee4ab4b368750883f117487180e107fe0234875829921ce111c1b88fbf021a008400d841f01061d3c0bc90cf0d8e5984964441f87fe12fc22e90e307fe0484816808d21d60a64873844706e23efc012802b08a243841ee92c71e0257ec3e8948923fa107aa44c29921ce1174a34d66121c54b1e07080eb01c651a48338f5f0e8e06d406c87d1094e598420d44bf9cbe398c87280f301de03a48338f012c0e3d7a22ec0e107fe0a648738fbf004a00b4730845d02a20554b0d844b084a439406c84be9cc3140c87084492ca2513424b8751ad023c0222ec3ff024240b41b88fbf021a397c731845d027252bca34874f20ce3c04b03844b1cc1151e07490e488bb03841ff808d21d60a64873844706e2008400d8751102211748708449010605e486786c70a8d11761ff8121205a0a648738fbf005a117483391b701ca43947af844b098210a222ec75110221d343e583ff01c20234875829921ce111c1b8802502ee586c22590e501de3c0496396670b8610021ffc29921ce0dc47df810d1ffa0ffc22e90e10a06587ca49445d87fe3ff404690eb0532439c1b88fbf021a587c22e90672912524e09c94930e8d522622395812c3e0114a9f9488ab03587c0228035067e043422890e501e64ca2a9fc447006a0cfc0169655289a11dc24b8f0121ca03aca5d948f108a1f4439b880d015e151400885bb083d5226223961f008a00d419f810d005a438c224944d1e0203aca448845219e1d34a6ac98f026d245623b84e088bb0094b38891521c611241ff8ffd008a0234875829921ce111c1b88fbf006a0cfc086802d2912433c0c1961b01c203e43938d571ebe4acc22e5489a1c61124223833f021a00b436392c92caa522424b90e4a9130114a5d875302954b2609c92c90a8524561ff8ffd008a0234875829921ce111c1b88fbf067e0434012802d122a52243aa87530e9204e4b368f012976439422884972ca952063ed8064a8e70094a3251fd8b56595a48ac447006a0cfc086802d00f6038407f80f9291e355c7808f5f0e6e1176b2a8087081311dc05743ff9ffa011404690eb0532439c22383711f7e00d419f802b0812438c28a845d20ce0ffc87091fd01c203fc07c8107291e1c6c7808f5f21ca1d043e884af0192108415d85ab12290ffe14c90e7011a43ac22383711f7e0ffcac090a328e6533a8fed1fd0571519624c80baa3fb0234875829921ce0dc48fe8fbea77f59b478051fd808a111c19f80252cda3c04a4994ba88bb43ac8738447004a069c2cf91fd1e02117403d966c88133ff404690eb0532439c22383711f7e102422490e10a06587c96253b588020cbc2c68591042a428a962c5412926201a204cffd008a0234875829921ce111c1b88fbf006a0cfc010801b081214348fe9067258a1d6c3ac875d0f56211440880e10106060c86794850d8e04d42a152c586e2218c7df51fd806a0cfc01681a1034e40b4780953f289a1cb2204cffd081200b42148045011a43ac14c90e7088e0dc47df8035067e0094010801b0eb21d74422881101c2020c874851323fa43942608f5f01c64ae6ad88f00a3fb111c07990670a8a060c36390ce9cc3439425fc0e91ebd10267fe829921ce0dc4086961f02950a661b8808d21d63efc01a833f021a5894833829921c61134b1790e501e61114204874f112a3ff2204c08d21d658bc87284452c4a419c079829921c611341b88fbf006a0cfc01684090852129c7308ffd024205ec816961b097e3d7c02193992861398607980351cbb0cfc0868895808a5342204c0f30a4a10247fe44bfa0ce03cc7df8035067e033c44a83f2881301141f9c84505cf1dcc0e9429986e202348758fbf006a0cfc20490e508ae0a647fe812102f640b4b0d80e101fa523c7af874128620aae25990e8853300947df962520ce1024872859f08ae0dc404690eb067e0434010801b0056397c73183f301c203ac07280831e0205247af81870eb61d5486787870e9204dc197833521460aac1088299097a4b8415d8e5d05ce12fa72ec4572d150fce7df808d21d610ec024837107e5167e0d38f010b33040cad844bfa17616ac1134409867e023487583711f7e00d4b12906701e6523c3b884091ffa048481681a103a510267df83712c4a419c04690eb087603cc02483f3806a0cfcb4d4333809204848168445006a0cfc1998f01034a022407792c52c9d0cce090902d006a0cfc72f8e630666581c7af80e9291e1d04a1843719f7e05a40b6947720cd0cce25690e8811b3efc010808d066605a40b690672902439a199c08d23fa0fcc1b890a31f7e00d419f802100360ccc873845b2902419c20480830a9a038407b81030a1a3d7c87292b910c63ff40908525205a438c04784372732582a204c17b030e3ff48678335021a0fd6b428136866702341f98fbf021a00b414481390e9a1f2c19984770942438421f84d10802438c2c6859e86673efc1f991fd011a00b41449589067e043407081032c124392144c50321c21154b09408d9f7e0fcc8fe8f01011a0a2419990e702da397408681390e9a19d419f8599097e586c873816d01d603bc071906721ca3d7c0bb83f50812438a72ec33f021a10cc22c96811aad1666086816d02721d348fe833f01c212feaf3946521c10cce086802d08b6516c87083331ffa058409c87470ea6) (ReplayFast.packedGroup 6 0x1df43e384092176092c12890a321d659b4870859107fa07ee00a81fa8813043473180e91ebe03bc7808e5f011a3efc0a587590faa1d6c3be8787000601e401291e1050201f419f8409094e59b487084bb21c6131c97a90a328160cbc0a244bb87ba5922204c00300f200948f08081067e00b497082bb04de089c2f0825708561d3a046c00520ce000c03c8081067e0434016808d081203bc0748f011ebe4b8415d814b21d21d6c3ac87870f561f5425d90bb0442005421590e30e6b12b4b244409811a01144318759006a0cfc4228003010200b421b842b21c5023601a804500060cfc01684090ef602340a7884521c21114875825104ae097485d90a3219e076c19a81fd0b1a59e2046c0e91ebe03bc780805d08121dec3ea800520ce000c03c810d004a052c3ad87ab2cda438404684bb217502360018079004a478414084a71cbe398c04690a304ae4bd487584c72c0a438a046c00300f20cfc01281db0b3e07ec86785910119167e19a940b0502478225dc003049e092c12890cf214643ac19a948528ed127e03e807903b1023612e90ea800b011419f802d02c600148168129024e046c7df8035011a439407983712b5910263ac8862811b0014816811b1f7e058c08680250b3e560c3aa8749027212ec39a4005821a0624ac187590faa00147af840921ca023402e849f0ea21cd639a90e0893f03ac78081cd028e000c03c8e5f1cc6009406d80d9038a0ba4171849f01751d46b1990e88e9f438c2d590ea811b01140b1810d2b061d6404696468e6b000c040802d2bc510260228163021a560c3ac808d01e6591a0a7c039087a2112046c00300f20cfc012802d0342068c7df8f01023a047cb3680bb21c2127401c90e501e60232002c10d2b061d640b18045000601e419f8025005a039400281a103463efc780811d023e59b405d90e1093a00e4872808d86e22112002c10d0811000e0469067000a046c816800321ca053c873874f02063c040d181810ea21cd47af81191ffa0434204850d0a9910260729646829f1d4404690670e6a3d7c072800321ca001408c8ffd02c6046c8168045067e0434016840921c657948708039087e579c38d87592576053a204c08d20ce1cd47af80e5000a04647fe8163008a0cfc08694870eb2579c20490e08ea3023483387351ebe039400190e5000a04647fe8163008a0cfc086844b08ae114487190e721c2521caf387588e6b000c87280fd0e6a56cc7804735800a04647fe808d20ce058c08d902d01d6068c39a81d28e9f008400d818108ae020a39ac40921c200e400281191ffa02348338163008a0cfc3b887730e56579c21990e70302586a204c00321ca00b4af24003811a419c00281191ffa047c08e833f021a0094016837107fe3c0439a803921c2000c07b966c80071cd4001840921d600b4002811d023e0dc4046906701e6046c816802b1ebe1d3c871841f095e1d043e191fd08391d3e39a803921c200b422484070e6a00e4870810d067e001408c8ffd011a419c016811d023e0dc41ff967e8e6b00b4002811d023e0dc4046906701e604647fe81631cb912fe2268082883f023cb054409805a001408e811f06e2023483380f302323ff40b18045067e107c204871a883f00b401c803721c251f48514409821a001408c8ffd011a419c0b194bc86e310cc222843721d60dc487143ff806603cc0b1889486e3397c731843d08864384873945b296e1a4214cc16728ed053ea18814b094e1434214408d8aea43b2002c33f021a0094010801b1f7e00d404690eb06e20a64873844707fe0484816841f029e05dc00290e5020e4ab404190e10896140c871804926b2355c23b81a52cb500161ff814f02ee0a648738fbf000a140c87084090092010c8718f5f089203e4b0d4409804a3efc1ff8121205a053c14c90e7000a140c8709673083e0234875844706e200d419f802d0e4e4acc204807b01fe595478084772c9910267df810d004a0ffc090902d029e0a6487380050a064384b398371011a43ac223833f083e00d4422874d026e0cbc39392b3005659b47808089015a0a0410890a3066a21248674005829e107c1ff8121205a0234875829921ce111c1b88fbf006a0cfc08680250056397c73180050e9e069403d8f012cca581cb3684771ebe438402188450e4e1d343e393b5027500161ff814f02ee107c04690eb0532439c22383711f7e0cfc08680250042006c6ab81390092010c002800b0e9a438c7af87390f9603e4041844921c2593cb3583fa829f107c1ff8121205a0234875829921ce0dc47df9067029e439420491b721c11026090902d034204349078121205a068401a833f08121124871845da91e52fa204c121205a06840169655289a11dc780808902a31cd4057414f9f7e0ffc090902d20ce068420f808d21d60a64873844706e200d419f810d005a053c780808908ba11440a887271aae4acc204965482a3008400d802d0092010c8718f5f098203f421481510105117620f808d21d60a64873844706e23efc19f810d21c2140c4568d56829f3efc1ff8121205a419c0d0841f011a43ac14c90e7088e0dc419f810d004a008400d810308ba43842818d570092010c8718f5f08961304041814f01b111760819472883f0ffc14c90e71f7e00b420f850321c2117483380f301d6439478084512899))) (q (ReplayFast.packedGroup 6 0x4e726e2c3271b8951e60d38fc68927527424982b2a8ef05b4af8486587664b5c4325473a52222143725471a3a20df29e3c3a7278d51a62b18554a8cb0ed40c695250701516e3db8382a89f473c380544d907a16baa21c5dd0bca514a40dc25910354efe129829f06294ed61298210a75f11649355379888603d438d5359820603029aac4570a994bd628784ad08354b2602281670e554b1e10893af04254ae625880caa55b17e4267520f88aa510a8fec25927d20dca8dbc59d042946c625884e0a317143c2a250bb82020aaa7fec0e3010e12c4b0791b109c13e16301860b09a53db6081849d28cd398e171860c9cc317d430182b09cbf03f406d40a1814602843064475814611d272ed265045d3716192803095cb0794a384acd9eda0e2c7b549698c3e118c240489592d20fea424c6dd26f11f6632483c10e151f4e1b092ef26964d023a8c325064e49c23a7c46109011c66180932d0b3f48fc32d454785fa195a2a1c44b0855131e5728acd0abe2bb224cc6db0c921c24340860c881703943a083b701950bce95d875325aa00340a442eb85e6180c17544098c720b3a1b8c6470c922eaa1b5c5850c66210a19fc20703e10cce07c9324857303fc155c09523c10a6635d853b26a90a2613a80a4844f3e148c884af2315088e8d29248824b10f41ee84ad2c61048e0b09478823f585c2569620823b21144068544802b47a42654005880e59441f284c88007000c040807d000a1434204800528d200b40018081000a14342164005823a00147fe81191f7e000c086801521c6047c09190eb04ae097411190a3219e439c19a95630006048c87582512176011c00a90e30446439c08f811d000a3ff408c8fbf006a04848168081067e00b473082892caa1c9c7808477256659ea091c01521c6047c08e80051ffa04647df8035024240b40018081067e0434016812321ce049487082270532095412590cf21761b1c02392c91cc259543938477256659f214cc12521c2089c09190e7002a438c08f811d000a3ff408c8fbf006a0484816800301020cfc01690a305323984b2a847709423c04b3d87370e961cacafc8047219e093c85d4299824a4384113812321ce0054871811f023a00147fe81191f7e0434af84227800a3ff408c8fbf024240b40018079004a06949df4125853200147fe812502aa048c87381191f7e140c00a90e3023e047401a8121205a000c19f810d04aa092c86790bb0d8e011c1134299800a3ff409190e702323efc281800321460a6412790cf05ae1b1c19a8c12853300147fe812502aa048c87381191f7e140c00a90e3023e047401a8121205a0cfc08690bb008e0aac113d2c90a860684113880d20ce3d7c42282990a8d0aae0028ffd024a055409190e702323efc28185bb15a9049600a90e3000602046e24123802a088c871411f800a3ff408f90eb088e5564873411f805a00147fe812502460dc4872805d023a04647df8121205a000c03c833f021a0094128825704ba42ec85190cf066a088c873811f02761d3439c877b281657ac140836b2cf610fc78090e1093202f2111c0052ab23ff200ac0051ffa000c03e8081005a397c7318015087210d421d90e721c243aca2d854d0a4e537200ac11d000a3ff408c8fbf024240b40018025044642ec125825121d600540d081a520ce3c04b39944f21c20ccc8724015800a3ff408c8fbf0006088c85d824f219e092c8518335023a04848168081067e00b4afc87470e9a1f443bd90e90556106c00a83dd03fa43842c6840a855701240018079004a129c2598f5f05720362113c0051ffa04647df8121205a397c73181a529b63c02111c223219e0aac7af811d000a3ff408c8fbf024240b4001810d1cbe398c113825721460cd426395f902760694a6296071e01131e001822704ae428c0ed82ab1ebe01e401280490572035c15d833f29321d1a113c2ab1ebe000c03c802500920ae406c80d70576129c19f90eb0b5610843ec8787044d088e1558f5f004a000c03c80490572035c15d80d9094e0cfc12a825d214643ac0ed8222857304740028ffd02323efc01a8121205a0cfc0da906703420fcc833800300f2009407980eb25724392155c2ab000a3ff4024811d02323efc01a833f098e005420d87d10e36039407482b920cd131e024811d000a3ff408c8fbf006a0484816800300f20cfc01287190842106c2d583dd21d6438412b825d2146433c26388450e521d343be95f90b3e069478044c7800601e401280e901c6131a38cc0051ffa0484816808f0092047408c8fbf006a000c03c833f021a00943e987d10e321c6c1ee80e901c64384263d0e528ca3c0208ec0051ffa04647df8121205a000c03e807901020cfc012806100b205b40b590e7219e093caac825504ba42ec87190a321d616ac0ed854d0a1a0554874811d1ebe023c25992d529ae108208ec0d901ae129c15d8222800b001400180810a1a01f408e84098a9a439a094c12928f50476b0f8004811b021c08e4005811a001483382998afa43b208fc003010200b42819655092e438208ec0e3015d0236002906721ca0a64022800300f20cfc0868025005a02347df811d023e0dc4204814b0eb21d4c0a794bb277e4382204c02d011a3efc08e811f06e2000c03c833f021a009407780e91e023d7c8f09637050211dc0a5875b0eaa) (q (ReplayFast.packedGroup 6 0x1c4c54d968126ea49ccb3e528d94ba0f9c9468c9cac73093c116528d876258e464d836d2d4a326c2e88c970b76447a52ec3e70dde54c452e83a104e60ec4b3e864927761abc64c8699191e18442e1968510e220f44208c950c664a34927567d992a326435985bb0c661a64b4288711082323c5c68611250559ae30b826120e316ecb1e4a5d875e0ec48388dc314ba0c049dd967f15ed370e19193bb0cea1a0435e8dc32cd5547e8ff82ed05ea094cb315071961e2a6c64c830d0d32174464a967d0d6618cc2dd8c63221e15d42b89071220e0f34256951f0d9554c63778714a27f1fd442651018b7654c27b3cf6709664402898d19f21af04140ec4baf975e0f2c1e6906ca00b44fc8028517226135e62dd8d78975f435c1e7907a87cf0ec45d786a90c4a1c4cb4c86ef0ab615b42ba857107ce09cc9ba839728325a82b51c4f10aad5a8618b8c9b192e5a6c2c286b30b76481463f853b0d9221acb448c888cbb013402581c887cf0ec431286a907ce0c8c90496250c06182c64d8c970cba5a6eb2885a1279f113cb47465d8b7618cc359869909921974b4d885118fe20bc29786cb2b864f3a1f3c3b12a96189435485872832596cb3883f12ca20f9c99b9205252a487463f96a319350f9e1d8954b2cb659c4186965107e250641d88c9b2d425a8c63f83e70a5e481435781bb072e3e1464b86330b761974428882f0d965a961b08beead47507435a853b0a0e1ffc43986cd0796439ab50c407005a00a4b28839b0732071c0e28603240a056c002807701b546460848314a2174644329910a8cbb494432e8b4309ae2d3a6b1cd731a52157c6b1569f84c258f232ed2510cba5a7617e8b10ad3718cc2dd853b05321b24b2f8b4ead331c4c54e521d8d521894b38921b276a4872b4bc3292bf20e7a94ac04104f21b7430683e5080e4a54b49c04f253d5a46203968faa8e17642d05671acb6020422a82110b452ebe1d8967115365a3c1399375072e0e6c34281890e2a54d49398baf19295a3eb388a9b2d031c549398b0f1932325434c967d0d66318cb47968116555a3e1d88c99192a0a6490486030e221af463e568d8d6618cc2dd85af26a61b2ab38d67115355a2e30b828ead0318cc2dd965f2d0959c6b38827307421c541d89265192a16143198c990d3216ec359968510e221ac4209259190e13c4b448317073e2e340c482fd2d015a2636a84f110b95a16365933f86c22fb25d7c633175e2fb464c8c870d4e0d842dd86b309e2119499f526584e618a432493bb0cea349c17691df24ca168c8da85a89a4f18a414e85a30b52302622a921a975f30246908baf1a4e1a9c27882fd06c216ec35986cb10e221ac42092592d03195c2f18556ace31c54b3883aeacff1abc35e9672ace30ec4b388b0f192a1614319967d18c62e3464c8b2b190e09842dd86170daa1194b1e533f8aae4cfc365567d8762592ca9a86af2ce718cc64c8b2b18fa1a642dd86170a76195ca8ad5150d9159c619186ad0b0e370c9dd86bd2cd75984631566986e60d5ab33c20d23be0bb417a966381f60c52b30cc99192a31f414cc6990531597ea8a9250acbb03540e351bf841246fa6e1d657032609e436e922f01aa51ec8cf824d062a042408281c91b86132ab2dc5a92a8e0842b2cc6b10d7234c293ac64b24e9595e13c83bb073d17ce23185f3108e4a4440c887ca6bb4b94279856126ba222ab2ad5f92c65594e790903f2c8f025405f563da4a2210c42653cd8b861a5c30894ed1e6a0bdc44793cd056158ce1919632ac731aacaa5832326ea0e64b19d63102364724a248354ac630c8ca7d821300fa095409f8354ac5f1b64316860d01460662b16cc35076a31cab12c2792411588617e94ec819f033c265561f82320562b09c5c30a8d58463588c6eac1f186434e8594ac17068c1eb45478c72151ab04c03f00e600f4038837305ad5816afc94c6ac0350fc79a55fb8d2e1a746a454ed8c6a184479a85c329d951c643c85eb28e14a0e17e9282abf3009c0158198abef1b4c32182670772211c3d98819070a19c42ab55f185f60984a86828eaa2f545c32b55e58c5a09cc94455e3a81a3cd29b4d369246d57062e195c0a54f16fc95351af8da646ba44ac43f1129047e077811e868305fc1a055d980d65762aead5d515394c2636e930887d701441f547e78c2a1f9a8dcc4632371574603b946aa363110c8d8518b8872462a38cc6130e31151e3098546a9cb0454b2343ff822a0ffaa4bc07129c94e9608c93a4a8ab0974a4b44058c4e10122f3c5e728a94a66278929890ef18e443b52f588724bd2ad8c16b2bf1107e074841eab5b03a4b07548782ce521aa30c0e328c152ce12e94b289a310e426854cf82ce533aa70c24129c14d063599340a77f04049df51b784ae46daac0c0f72c59558e12b95f6aabf1154b08553f84a208baa92c4532c2553ce35e93baa81708dca0554c58c2253caa5fc1a32ba152b60bf94aca973113ca5c486d8c7a21b2a5bc45b296d500e1d294028193038c064540984a65022a1ac0e928693d1607a8f4490c7058443148618d6e218241bc03d106d20b612c882ca97b024cb00549382fa51aa029c04300a55226224955ea5c303dc970548588a622629c2c6ad270948462249210a3ff00fc8ff547b8c96035417a51af8b0a46bc936486585fa219296fc2fd25be) (ReplayFast.packedGroup 6 0x4d04b4688710436210494543858e260e144f6818d190d272e13382fd25ae0df21c2c71327ce1a644e58b8d04ce0e043d987b50f321c8420480c3070a321aa55c5b312ed0e1627883850aae314c232933f18c54f9e1d98b8c870b13c431c82670dae1854a8183e70cce19bc1c253b78e2631029bac53b0a114cfe3238a30870b1b5c40b881d10be4a442f78384a4431a64a8c51bf88a6101a893cd211aa60a646b650ef82da0472868c4f108ca155a1f3c46307cd41de2fc860b056d28c62358a30892709bc1f2862f04de161c9c2820f09250f962c38629270a0f9481a4e6388d6398c5185071807e00ec1575069899e117c423502f88f6196a2d1d4ab205e168a81ad38512ee40be22a84069fff18543088cf89f931ab49db4f6187f2487273ec66f108d2fb6322902309620b3a51ec0ab0c460a3a05ec10101790f9e9119502823f0964185400387ce000c3898bed023e0ef41df8b7693970bf45c6411f823e39ec4e592772b162fb417b8649278209cc38986dd06da26ec73e927324ca174451e94c92c6d2dde17e8a7093971c4c08f8e7b13760db45f68b7704e63d844e5958b026a3f225bbc2fd16ed272e17e89ca9ec31c4c1cf90350656050c7e489ed03423d827e0c17f28d52fb65f683bf1e1f1c4c54d4e6984e60c8c1d0839c97db2fb408f4a3d9e1e449c7e08a3c97db39ec3898e692b160db44dd8fc913da04d45f64fc19f92069c7b0c57520ed28f652085bb147939ee1d093749cd309cc1cf839b06460cac734836d1376050c1518f0f1f9240d40d289ec9cd30db44dd90d09ccf11942ac4e658c6e48826e1c5bb0cad26ee99f8c98823f1c4c08f89bb24e62c3a4ddc71327ce26ea518c4e3099d26ee08f9273023e0c3486f43038d5a46fa176c6850e21047e38983af023e0e2c1c889bb06460c0c587864927760bc417686750136370a4ddc323061a467c32493bb28d619d473d43038e2615742b8856d023e0e441c586dd2d4e43cc18193bb0d7a399c513853b14810c0e1c5839102e243c42218e691cca157423b86dd1cce26ec4e58a41146228f43ba846506053c0e2e18d7e9ccf43d47338f6129921c4478186bd034e3f04ae18fff0a2631f27b0d0f10c8e318c25884ad1ec243bca5e92112995370e8ef8dc32bf20664117811b049e0d5a73dd5a306ae599ca8f430384c2185c31c9070823f1c4c2b685750ae20ebc1918303161e0c342ae93e7073e43cc30187110d7a2a6c878902f20d243d423b81c71cf652f48f48f0321de068c287811ea7cf0efc54d4303877a4f9a001c3e700060c0c38a50e18d460fe4870950389e24a5288bd3e921ad2da639e87e126210c0e2c0862d074a09cc36e830306464dd4355839d0ab60624a0c81f3041e082ca818b692d5e445c08d812906aa1abc1ae837300ee519c15a82df20b6324422f861129ee35cc67f84f10aae0fe487054f78c2253da88bc5810c5a0664b17809505be0ad25b4c27306460e74a0c820b222e51ac5b455038d321a8c6be529588c6155a88bc07727d2519c15a4acda8be0322181c3a50606540c2b6855b0aea4a5492a958b14ba0db488b840700f6519c5665295874a29741b69294aa070e9452e836d04e60e741cd832b0776050c2ba9502ac63025c05d5503a0663f1c83a81a11359445e7e3911b0a06445a181c3a50c5a15b42ad85750ae2540c181827328324efc9f492812b162974566cfc720ea3c340d389ee860709cc15a94672c6e0384a0f958b14ba433c5668fc7223a41d488d911905fa0c0c02192b9006a05a495d9378aa0709cc1ce832b02860db452e90331f8e41d40d089eea903074c95e95aca833577c04a82b6a5eb096c189521d8c22170ca6291159052195a001c0030e294386a848596a14711ac93a4e7b873e071c2fd860b297a12921f2c3e50c192dbe08080c0800748741f386dd0dde000c18682790ada156c37586ed16de0c8cb57965507392dbe8cf95a3061a29740a291151cf6446c7e382df0a06183488b83e508192da61b9835480071bbc00181890ada156c37585750ae22da430b830116de58cc0139605017e5abcb568a391486281c51989bf0b06170c36a84630c725a7a5b7d58b1f7e43a487390e520ce00d40b884430a0603cc8709489081a103ca8190e307b650ec875804925ea433c124948096d32da45b78b67168620d635186110b8613c41fc84630b2654242ab40038dde531c2ad86eb0aea20d41919631073a09e4b3e8002906b085c41a83010006419c81690a302863efc0d08a3903ee2762946c6390cad20d6a0c8b69162e2dbc4de8b430c22170c09a836107f2164c41988350ffe1e942858671067148761f3928d243a1c528dfc6270b4246fc2d156b3841200c2b58c0ab1e01487690e8a9cace3596cb388406a4ab00a492a56ab87ca101a90ec5710aea15b42ad921d2d5e59f418696ab032a02fcb5689eead5f0eecb1256ad965a43a486f90e721ca3c040df844301563ff47af56ab8646595c1ce830d04fe02fc4f796a9a0ce3c040d1902ca43b48741b68a5d219e59f494ac3bb2229487631286a90b0e0c3413c83bb072e552cb2d9671243a4a52b53c57520d15a86313855708be1832946d28d07461c52b4ec0650fee1382b4cc07b2d0301fc0ec567f8d6a14ec366567d86025a72946c6ef075d2976b528c9a87cf0ec41f38a5d251a))))) (q (q (q (ReplayFast.packedGroup 6 0x184c371887f0ff6220442096130a8e16cc2dd86c70a0e0fc45f493b119150b3631385a08517000c34f86130dc622143918879102621fc41784f12c5e332414582cd06e3062493b8b88859b155c2328371059a53fc1d887110d7a31e2166cb2129e62c02145c2bb061a000c23b87c505fa184c34f86e31102210431c865b0a8e16ccb09887f105e3324442872310f2204c3c884f10da20b343e484a708ca4a6c2568b271916098414591ed0c4e07cc73692110b491f2626a85cb00061a7c30986e310fe20bcb17887910261fec27884e10fe61d2c3e4881f0aa24364233836d0ada15d41fe832f221641bc285853f03422e4e08881368f8b18e434f86130dc621e440984f10aae154c2f885ed08ce11946e84113ad721f1408947f1822205a4aaa46cf806a00e4285411380061a7c30986e310fe20bc2788879110220f442081130d871f3461e43218fe61f241fe42cd81e60f62089c4770d3e184c3718879102621fc3fd8881108213c42ab85530be2117c2f485ed08ce119436781130d6a1b0c36294910caa141c182843d103d044e27884770d3e184c37188791026155c2f885e90bda119c23281130aa6243c22f887f105e22044208b9323b2524432a8e590d91044e1b0869f0c261b8c43f87fb110221043cc88790da2584c2a382fd0b961b1c361865b0a0e142439883fd02261f1c3e583210fe2078c27080e905991b3e34f8477121e184c371887f105e2204420962f1ba22e4ca4886550d9e3966182853d103d2e4e2e18b929ba31a7c30986e310fe20bcb17890f0ff62204420879910f21b44b09854705fa172c2e6865b0ad2374441087310f921b041fe85069ba3207c2b480e910420b343c181e304491f16001869f0c261b8c43c887f105e2204420883d09e21f140c48e690f9a37441b08be89ba3062427892771ba22e2434f86130dc62214391887f0ff62204420854705fa1b041ec8509034227a26e8c18924ee39a4139869f0c261b8c442872310fe20bc43c84f10da21b2c2e18e59137e416c18b832b0e62050c1b68b71026a374282dd277073e0efc5314e599cd209cc36882fd20b20ec41cf839b0cfa0c5c3988c8b06da349c72c505985fa0f4a3e6c6d10b0a18cc2dd86b30b5e33242a3873103c60d841b2811704421e1419047c5ad7218bc140847700061a7c30986e310f2204c43f87fb1102210427885570aa6117c2f4846708ca1f141b08365121e416cb09854705fa172c363865b0a0e13541f883fd094a1f343e3856d0aea1df43f881ff09c203cc83693bf20b1416e1b88b892d7a416a487c6130dc621fc4178881108220f42dd86b30b5a524432a86c9060a243a3e2c4770d3e184c37188850e4621fc41787fb11022104b178cc924761abc9dd8b892c26151c2e586c10a0e0ff4b3f87c4a4773324b1784770d9a1b2c29e85c317260bf432d83d901e6207a664c5bb0d661b2a5e7c6270b49207e2708569103e1fba5c9c3710db62f3c5c9949d0b0e33225e7c371179e48ecb5ec68127752f3e1b8922d179d5ae6b5c8002ad770bf458056b98dbe1572b5bc5bb0a8d5ad62229398939716144e5421f879a06a2001c21f0006326a13bc27b04ee00c2b56d3190b2d44563518615222a48a2b53c3f90d46160c23186150e7a1f8442392290c9b193424056a5831a5a7a1eac1a107a95a7e1d982670701547e1b0951ead13098c51e80ab26fa0f3c0d556858b0a210aa82d50527c959fe40f8568ace70ecc133818d28b6599e3db8380acc318f4421565f9026540a8ecc69923b15456a8a9250acab49643d7963d8aae17c41c0562f8d3259fa9d3c4ef274d3c3e31b8f0eaa3f0c649f8551987f25312a7bc095033d516e0c69502a7c3009409f53b78366076296bc3d12115476635a91d8a58319ac19c528b8252067a8f3c07f00fa176a3d1c61703ee170ca7b85950cd61e8a8b8d50327c206b2787c4d70ca921de31b85c30c220fe426b8829a98a20a432a4003843e1c5400188771e1e310a893d45b2a053c3e59683010ab6098c62a89ef191228f4278818d08c61e2c4098556981303545184877843e1c5443b8c092d4a1bbc5f7836d13de04d47e3958b206606346444c0990ee087c38a869900060e9c2ad857513de322462a84f1031a118c30a88352a06324440c8817270a40d43f087fb07e200a401684870a16067c05392e2927b083c81a80292bbd24e60c68aec90ef087c0018c428f2f562cae181c4870b0694285421f80061c4c7878385043d0f861868b0f219d087e64c8c41043e19241e087110d5e1af464a8b2b060259ca10fcb0f27ce2e3464a86b30b7618cc2c286d70d32099c604836506ce2cac49e89390c2e58f443b9251043e2144427884d10b220ec41787af0f1a1e5c39185ad0d924df41be828f059e0f5c1f0853d011e045c07591e698131acc2dd86330d96597c59543858e260e1464c49cb8d76217a1c2c0030e263c3c1c28c4113764b044e5864904de0f0438886af0d7a325434c85850b765a34b42821b10d651ecb44912693971c4c0018f0f070a26ec62093e7171a4b044e543858e264edc64c87130db60e14324826f07821c4435e8c090d3245c464a9661191e18cc9458c63079603545188f6118a530269c289771812124a8b8c5d1191e170c63e96610a76318c8b880d50aee15ec0e4955909954a2e31985c30c22) (ReplayFast.packedGroup 6 0x5afe298852f09f210aab5ed2e103855986126830a8d131614232966084ef14c429786890d1613ec27c805104ed49e636d864924f15ae62dd96b585fa5242a46c07b29194b7e1df870ca5830d8496f505ba0b60e7a3d2c4ef0a761e92439ce6d10b90c4635e831084ef09dc306480188d612923d2c69906c204d428488010ffe1e9443992c087eb043c0b083f4a517028494556b387e24e12960d2c10d995a861d2937a8f470d843d153bd8c5a16049de568585fa4a328aec6ef22b9582e229840eab7b1af49ba55158c6616ec3599514aaab1aa4a8fc6250b5153fe17e94fe90cb0d8443254ff8c72196a9e2c041007e16a29bed6b30b454c6e34c83f9263654629bac6492b794cce1b08bdaa62713bc9ba52b59dda421423e9080a54f5a2459647f183421fc2932c5850c7a1194423523b8b0a4f122d0c53b23b21684283510b87a240ca17cc26105f228f21c2c8791026540c278887f0ff622043f08384a1b314f429f83f2870b0e149f250a3a3a239b2836c4470239416e13983ae9cfb39f41c1505989e206342ab4e6d8bde19bc1be4e598aea4222099c133023937461cf839b06460eba6e1c627094930262c883fc97db0fe43a745a18b660fc42d049cb887e047248cc4e32145243e13c83bb073513fe191965686f30624868411387765972001c0030dbe044c38a42d1808e010c16841918c8a211a089c0030226064427f83b30d3e184c371887910fe0ec4409869f0da22a645c58c930c921c4435e8c7b09de272c1bc8c8521a2540c6308c0918a11f3625685ac8f0b50c40b796b489ff1a7c30986e310f227ac3e48c848323000c08984ff0321172e0c690d089ff1a7c30986e31102210443f882f06420ecc1d8869f0c261b8c43f882f0f421fec1bb86df171227a4324951f0e222fa433a86850d7a31e4277853b2c5e4764284835d0b8604b41aa83571916083c1d643218c660c8219ec6c909fe53120c8c0030322044a0f1c26306024df4b05968a83231a7c30986e310fe20bc43c85cb03221e143e48b850c921c4435e833c83231a7c30986e31102210441e887f114222740c889e913ca13c40f145cb8d3e184c37188790b960f044cc87c91525172e34f86130dc621e42e58785170a1f268e8881309e20634b1e47858d3e184c37188850e4621e48e8887f0ff62204420931304ce0bf42a3837d07ae0f4c36386710d07068428445cb832226fa190c5bb19920f2c32b41918d3e184c371887923a2220442087990642099c17e86392d3e50442a382cb06fa023c2e685bb063a0c7c0c882250f0a1d92234c60b05650d9e11087850eb1078e41786130da2161431985bb0d6633243e2885f0d92524432a836506ce078ca4c937886e318cc6e1433d990631d42dd91d886431a7c30986e310fe1fec27886cf10f2204c8e888850e4622044208799064218dc13382fd17da196a190c2fd0c725a7ca08854707ae0f4c02180e52862172c2e6836727310c6e1b0962e851710442d841138006044c61f861305160c84a73888110f22104409831b190a13c45c5927703121f34a818c508637321430994e710f2220442087910c72184c36887c906350a2e14583212792220443f8879110621043fd88130ed21a0c642828106e213c4309869f13d604d49b38509087e11a40c4833c88d313c4a81855721a206a40d685e908d20f440e880b10cb6207e95a84e08d074f2443c881311061da444088410f323214139837109e2151c31c861305fa196c22285b30d0606241cf8a9913d6324c33e868526ce4a0c18883f126663232341c4f12a06155c2a985f113d604d40d481ad079a3ff41674321877e2a62145cc850c261a7c27886e3110221e43c8884105161a0c19088130f921f3636d8b2919262e2ca91864904f24eec93b8c8d0d020624b5047c98c260bf431c865b09aa1b445948c932a4609842c28c8d10865a2c313845f08ca029c63084a50c8e592c8f484c886430ec41908b288d071a7c30986e310f2204c3688c511926540c319818906360cf693b8b8a86372ca46288c9304c2118cb42428b8d3e184c37188850e460a2c1b88e7b0d3e184c371887f0f4213c41b68c9306362e2c939927713d64994ac5813526ce32342e8833d0b223f3218dc633126e0a04442872310fe1e8444088410c261a7c17e854707b2196c07989eb026a073c19e833906364a9a1b8ce7b17d50a2e1de83bf14de0ec482c41138006044c1458c390c260dc444093aa86e30d741b083710d051f1631985bb0d6616ba38cc5c319010dc61b8888127d90dc642083711cf62f92361cc3109ae30ca341c841190618cc2dd925116450dc61de8b8517ca584c19183a1265e3202145c11300061a7c14593ec86434cb434194fe851721fc4178cc91905037e06f886a8227000cb5c847702260a2c190836706ca1a7c27886130dc621fc3fd86cf10f2204c4178881108220f43c8891916320dc4361855682a3022407581a302a10dc618085f10bd21194b45871924a203bc2e5969c86430a2c001869f0c261b8c43f882f199230f2145c1132d7211dc001869f0c261b8c43c887f105e2204420883d09e20a2c3e283210f9a0dc2190c69f0c261b8c43c881310fe1fec44088410f2213c42ab85530be217a42338465121e2c9c180968b0e32494407785c30b961b1c27083210a0d1f161b0869f09e2)) (q (ReplayFast.packedGroup 6 0xde473451fb8e161aac57c477fa47e4c5a142c87f0ff622043f0873d09e2186436883f92d4e4ee491493e50a16141c0ee85c70b8a0a140b681f90efe15126b2cafb0e17326c3858869800631ba3ecc6d10b06064444092ee8e171b8435586750fb21c243188c990e162e2a3e6c7cd0ca91c2e649861125065dac42746e18d5a323435686e118d5119e22791fa843b540c90a95fa81bf18fc359858509e21b4430985bb2f065e14371949101be011c10e853f110221fc15e883d1082064442387fb105e16b432a84670d9e5c3cb8d46e18dc21ab44348c8b0c7e1a4cb5c46e18d5a2e1c6b286e10d5a324437086750c92000c3854d658d5a1b8464883c10d5a2a52370d7870dc20ec443486ad0d265e244f393fd187a4f2443c91a50f923592bc4c3b110d21ab41dd869315de4ff69fe926c8dc31b84bc44d65a4da3592bc4c8690d5a1a4cb8b888b220349b464546e18d5a322c35888690d5a44043708c80a20344043568c5ca2035e1c88086ad2702246457353818d561572880c63b0d6221a435686930cfa5e2413c839f03121b949c088791072204ca8196a308be440462657898d5a0ed461d51018c96138c88057878d5a2e1abc2c6b30c2616eca9757838c261f14a9486e2add7104410d96eaa89f19042b186f890ab1584a27885490d31aac3568c8e8447088c434543f8d6250fc93d57818c6e18e45d84d43ab82350abbfc8811082151aa84c6f7000535ee2dd85b51af546ae8d5950927715df6226842caef70bf4732577988be5272bbbc105062948fe91f94feaeeb0d841e9564588b25912bb9c46326b95dc61b0869b0d9546e631180ab23715dbe1808e64aa6f13cc2af9536aedb035493a91d309ca10b2bb5c71d25dd5da6232864126b95d9e35886f8aecb0fe47f157638e3a1b9abb0c4fb033d037e34c861301be4762952c2372549528e3ab878329455d7e04380c4aebb0a8c85d575b88ee5942bacc4530082012c07d881aaeaf44347e2850321f95d5684b909b0a063ebaba9c17d02795d461e79128ae9f148c265574d82020c52ba5c029004e59c2ba4d22907f25412ba3c6ef21595d1605f964704fe0e72ba1c0252e8301dc0a0573f89e6157c94d43d587aa0ce2b9ec463108d5be62c396f88d131b54344573b88823022b4bc27d2d2d58861db9620a36303a48d852b981d24ae2a4bc069292d4ee635193b8add71adcb7557398d7a1c32afdc69f262d4ef636c93bca4531a8c9144fff8c263ffa9e5c6a32bf5187630e93caabcb0e94af254b3809652caa68c04729a10fb636e83ecabeb00dcafa573780f2176ab9acab915ce0a4452b485f967e4f1c5fc45ef902e207442f92910bde0e0a1e1c70907861c32b98c07f2e6107ae0f58232890f4d8c24353c589e213bc6aa47258c4a4f121bec72506f95cce06a91d2ae6301dc275572f87e216cc9934af78b762bdaa2ec10f28b95cb6133837c9ccb1854732572b96ce4f1c61256538156594ab94c6350ca956460b39590ae27136c25a51b783ca46da3bfc8110efd4d7e34b935ea4431b64b8942a18542158c91053c78c5a4f1ab90c64b2e415c9e32593c0ae4b104443057238b7621b2b90c0d505dd4f46231862327a15c7e0c69294ae3b0ddc1d442a18c82158c380429385260a84306571b8cae19549bc86c8ae3316ec43045a18d321682b8bc71d0dc94df6356937c867b20bc34c858306795c56a219368ae27192c9de433d867a217a146c26105f60a32b88d22b25dd53c634c83f929e120a62e18828a6271a6498954fb86460d6408d94fa87df109c1f756f5adea3cd2b69c5632da55c1e09a87312e0d5c3e3e89648ae1b05e40ad570b84ce1b1219ec6990b860cf2a78c5c329e25312b84c3a3241217eca9d57078f3e0ce2998c69926615c161288230ae0716ec2d6527b8d6249eab80c855239e4b92b7fc63525c95bf6050819e9cfb098c30b8e7cadf746ec79a56f98ba23b122d0c4ef0b415bde04a9664a8a7050c016802b2ce14a5e35a9296a5530ee4321826728a54a5e34c84ef0a761cc495443318b8618443588699111e2234b7a873d105e165419886ca8a13142494b8550adeb170c2c186b10da61a64447888d0e7a20bc19e885eade71b4c2c2863b0f351e3e06182f48d8b19142308842832311940c845ed89e204d434c8319031a1b142ab85f10bda1e3c1c156f181aa0722b77c60305695bb697081c6aa3746948e8951aadd718ec2d85381a4b21c748f6d3812d45408e8f688808f3b4c5481146c586321a6440b881d0e421fec3d092910a120ce41c186c50bde1e72b74c611108d5b9e8b3916b0d8e4482b72c0ab1e155b8e35e8690adc313143c556dfa3864b52b6ec3610d6221ba892cbaf22494df69e2937cac3f1904230945682eb05d4b0f56db876e5b32b6cc63b235d0bb6176839ea4af495c8d556d79e6a221ca8c471781aa0baa18ec31f063a1c5c3bb81f8adab09649c856d38dfa473cb68c563204519ce369867290e71b5c3d78872ad9f15849b856cd8c8648dab65c879234a3cd2b62c68307ad53be31a96c4a49b53bc43c4fb98dde3ee2910d1cf25351ec692685b08bcf0ed435886d306c20c642f392210f625b2a339c5e70ce6217c94896cb911a546a2f3c5ef0bcd5b260e481c50136036ab63c643076e5b169fe9236ad87459c8aa85031fb95b0604380e30161) (q (ReplayFast.packedGroup 6 0x3c5e0d38f16a75321e440992949ccf13cc7334fd387f23f4a9bfc44b0859487e35d921ea6ef13bc35c8672a6d306349bf532f8b065ba2877c0ef21dd0df630b837d2a21428e36b86e3110221e485193fca4bf160c30c925f25dd1ba637483828fbf19b433086670cde1f7a98ec5870bad1eb63d6931d0cca514298ed2370cbe1eb2952d7332dd651ea37ec7211122207494883b50df94a3e12b8212a47f0ca413e839ea477025c05c522781be0d641aa82552721487e31e9226a36713cc2b091b29f931194a34433b8d4e04d419d4a478286562c9ff4a278c3e4ea2435c1351f491b861d08e6906463f247e0932e8d57025401845c9a6ee155229fc6710cd2198c1da94432e2a51c4371437b81be01cc01f803d00e259a21bcc301148d0a16947972c81bf1b8414285c906f6037c435853e81bf19d43558285144e037c2e48a6f06f61b8435680030b860de46438ca58abe318a29fc6b50a764d7a1bdc0df0b92289c14286e10d2619d490f837b0fb218c42e1949086f7487c29f80df194a0dec2e48a27050a1b8435586110b8618e432b8003109e4b4c6208c6324b2321c2e589eca43f0bf41bd4ca5a43e32928f2c2730742479290fc6e125de2204420837b2c260a12652c0df0cea329496f9786972b1acc64a453f8dc20a145ca837b0c7214fa652d21f0b910dee1bd85c901be289c355800318fa4c845c6437b81be17241bd8a27000631d49908b8486f7172451380030dc217249778879102621fc27886d1050a184406f86930cea484c652937525be2dfc5c48b7b21a21a241bd923a994b172406f8a27247e298a64bc04725491726bc680df050a1b8433a85c926ea2a3a2e4c6190b924eaa5dcc6710ab11cbe35a84190c7a32922e4c5c3110221042a38b808a7f170c34996b481bf037c5138c7283bf1b5cb8540df81be289c35581df15f90fde2ca82830cad0cf62fa84c883bf1b8497781df144e325a0efc6330d261b84142887f105e4c74440873d0c321acc2c986c90a7e0fdc4208655050a1acc98e8881107a16bc43f882f0d261b8439e93410b92583c19781df01ea52420efd5f52921045e30c943925dd037e9b486e110d61b849b497890dc24da497786930dc24c749b48619104e165414294c500721b44513888110f2204ca90833d0d96077c2e486e1050a4da45dc86190da24c745138583065e1a4c4a18c551912045c6328919192e037c5c741178d9214fc420863708ca4344b8d8847022e0dec39755218d66325a9b4c6ab144e3272435d76b10d54cc62af879ca63b0a142e186e0a53b19ec33a854b02a614c2943c0fb05b25982199c1b10665487e5138002a35f0fe435886350b8653147b0882b0e7a4694438923707961b2a657c6b1195d33b6bc5926c9723487c93a4a27850a289c37086ab0d264e0454d4a279722289c14286e1076a5b2c9774cc3876a4da2657d5e326bd2e4694386ab195e15845c88c7c994b16dca904b91850a2e449438caf0ac613c451386b10dc21aac6318ca518a624645c6864304ce0ee464a92370c2246bc445854f2ca932963558b9109e2329464a4a27944e5c44657c6ab190d289e51397110d5632525cac6ab18f9289ebc79711172a0a145c892870ac21b8435585b7195e2f1494e96af12320e846768b5f144e186c0559748995f4a1c2b18b9109e21aac6318ca50d56314c48c8b8c994b1b8414285b717221a4c33d867526392e561428b91250e15842b184f10dc21aac349867b0cea2e546578cc31232329461e85b7263b4cc498e882b0a721fd4b92852caf232ef42b28ba8ae230a143708693270318642e192ef1a7318d4358888110fe21e4420882f234a195c36583cb1e692ee6a8c92d12bf52e469c08285250e1b843558b911a72158c6858ad9123258845dc4b91951e1a4c14286b10dc21864bc897930c6a5c441d883b7172239ec2e19533160d5c4637082850d625c4491b5793876a18d49b45791a50e2464634856318ad4a1e14292870dc25c4493d45c98b920904b0752878d563254bc682850d621b8435586930cf619d42db9287111e223441e882f10c21b248ec84110a7214b463e578f850a5884370578d8d5631c29b6c81326d9473e8e7944eaf17221c998540d8d6249eca06935eaf1321fc97757878d562a6ab87c19b28ce09cc15a56cf8202519ab5cc26106dd50de9368c3c8dfb1bfc37e85eb286d541617b82f0a7fb099c0c84b6d89e20fe42854af58cf619d429b470b87f254149dc4285850a321233bc5b515e9122626f848901da196a1bcc5d123390a161bc86ab0e160a146a4863527fa358435c856125ca495c4478cfd108235fc37086110d5619e433b92832a462f5ca6c8b6ca7fb1b8435582850c220de46a486f70e2a1c2c9fe96b919fa35fc35b8af912322f5cb42923d2db55ae627886e10d5a1a4c33d867507f24c7429c852d0ba252248c153fd8b6a35fa142c3790dc20cbc3498c6f25de47ec9fe828518a14ff638583790dc24bbc44088410cf219dc9fe83b717162464a6c8af52a46296a9fec6e10c321a4c9378c92a3f71ae4b674d65ae0234c2385c3790dc21c2c3558c988e17186492d8c6086f335941bc870b15922b5c33a8a6f8006484a1bcc70b15d21c2c56b91fb1aca0de4537923f8c9219d43ecc0030e110de656b86e10c321f64977826104ce21e452d8aad1026) (ReplayFast.packedGroup 6 0x1d24025809b01b238940b48137021a043c9258df102af01c40dd815681b3060c0d890d680b3105408f8109105a15f43a486810d16016407580e3026e38946da810d021e060c0d8809b1be203640ac8579098214b220ac11f021220b420a80eb01c638944188db4882b0cbc7c38e3d023e5c4475282430afa4accaa480ad001a3a8c20a9280aa9b0b749a64415882a15f43a4803502be061c0bc818302723a84bca8df11c4a51fc86c811caa93047ca6ac2812f1920b69a1882c882b011c20a53438ae6047a416ce0b022215f43a48e252b3205a4a6a4415af26393208fc11f2a9a39aa185c5751d4d08de2c3858b05020a1ca248e3c823f15f4bc98e4d2b4e4d0c9598035061636d44168d97010e105471281052a92575c05682812ad2047c71e82bb046e56fc0db856f2ebe37c475092c90e81575e0c181a5276e382aaa4c4151c4a041418582592f2617f430395d6882b20b46cb97931c9a569c0239343006a05a420a81a71c7a08dc1f9482d905a3a2a3c1c1110f050c2eaa497931c9a569cb1f93432c1a38940b486050bee1294185933d8b021572185ce3d046e03ec12c830b05764cf2b1fcf8706863a2ab06d7931c9a569c9a18e3d046e56fc01a81b1036a382c6f8811102c25342adfc18321ad569e74f80f501d203bcb068e6aaa9302e4745534388664d0a2bed7930afa37c43aa886328fe3a8a9a1c5872686390a2bed5491cd615f4aa6ce9f0b0e194c8f1c5d11d4915f67538e4d2a9239ac11c8047006a478c752944b2a9a1c9c078857caa9b05a42bec57d1c4955260bc95a2a8ff14342c485130a2e3a84bbe8e9ca5eb011c11e8726844b36d4112975f28fe04da2bbd2f52ae23a9475386c70aed4bd697a8ea50b0e56fa97ac10505fe0aec97a42ff9d4e0bfc0b781731c4a15de2bd8ea085ff0bfc2bb823b082a4cf60238e3d2b4e076c99e45778b0e10cc753926b1d4a390c2bb9794a93316dc752544b88665e5421d93afaed63a723d3c68d0cf25c6c1aa944a85ff08ecbd58e3d03b61ddc735949905fd1dde07880f5275d0bfe3bb82ff0f4e5eac71e8059047658fc71297ad1b6a038c6cb97af2a9a00941b4832f066a55246ec57af85463a2abd6d63f1c4a1ddcbd58e3d03b60384303868d00965eb41408581281653841978dd91d1605f4bcf83ab03b206e41cf57ad80961ddc17f87a72f5638f402c823b0c0e1a34bd683691d160cbc19a8dd92f3e0e7c1d457ad85ba0c3217fc2ff2f57105473580e701da36d46cb8e8b2bd70aa4a5e53af9c4a3a9c2be8e9e85ff086c1b08e3d2bd6502c14082ff1cd64ebc74f80ef1b2e5eac0748db4af57024caa653af8b0e4ebc2e18ea4ac7f0394075960d9d1636d46cb80b9812602e28fbd5a91f0e376419781a70f0705a409b4415ae363a2a112cdb501c6029c02180132c1a5eb40de81b31be23a8c712810f02c6376420a87410f060894bd58e4c882b021c2c495ad2c7e3a7c25384b30a863a72112c033044a47dc73f42258eae1a0434686870cf208ec112872b029a10cc286841507d63a72bd6c10d1c16044408a8dd91be200f402691a2a3ef47dc74557abac1a0434053858b009e08bcbc997a100e639fc73591a303665ea61e88e24ac1b17f4303960d05ea5e84178560d9b6a3a64bd3808701c658343a087830026162c1198e4d2f5237c408a810f1c163764110823b046e39fc41b8e3caf5336d474c97a7021a029c02697a91c16468c088803d1bb15ea60268e990d0217f43888d7911e65e241da8b7aaf4f162c15d82c92f4d58362c580c52c1a0aecbd3c2331c995e9607280f11b6135e66bc97a3800631ca6bcc5870ba235e2bd0c58b2f1f0934117529faf1e013c2fe860707764a7cbc7c68d2f1d5e7e01e858b0b12026c08d8030af3b0e2c1d54939927226b2bcdc58b2a7d571e2c385892b8d5e5ebcb8e26af33129c9084d799af23b12a16d42d088e1114759542da85a3af2ab2c5870b125592bcbce1d0b5638ba72bce571d895e5622084471d4157ae71e95eb1c995e4e2c595529caf395c2d58eb0af1f5e24b2b578d84b24642ab3d5671b915e2e1a2946cab0b5614717578983260654925578788b65c52b88c25d2e215c5612d931caad3161c2c597149bcb55a46f25785858638723e9c6b30fa538de12082451c6d5dae2c4852508595d9e0bb81d8ab0b561470d45af8d7616bab9bc0d1099d3a1e7548e9d08fa3662722ce451d0e0cd46f257338d021a2c34686870cf206dc0d9930a9b0301ecb9b4d7d8c6654ca6bccd790b8616d46c04d798b0e35e46be4e778ca639dab92cd331a1a157c69d55cdab9a388ab8dc5870b160a74b8ac2530425572e71795cb1c3d576e09095daae23116498e529d81be4a741ba411f820a047ab85c61324b55b1e34a96c6a0b7416c1cc52ad8bea4ab2b83cda31bca069c718536b89e64daab74c61f0d2a16eca939316ad9b3e0c2599188ad731a54bc256b5a32a46342578f88acd31904bb3566188ca4d7222bc44d08ae132269cc6130d2a34e49d5562b8c425ae2b12c03f2c55584e226834f0a4a00b421455f58c420edca0096cc8a6f01340288536abc7143c28a901eaa4312c4a305471879e453225fc051097d51a60de920c8f1f086c3c75451889613aaa21c36d225150e61d19624a7ff1b5427886a72e0d4fc635393f0a5b31194b9f92d90971)))) (q (q (ReplayFast.packedGroup 6 0x5214340868b0a5916e66cc81a51bb5164eab2857d8bfa18141fa4577800e559470780c31c1a12bc7068605000e55942fe84cd290a3844340868b0a5a384c20ac50f050d0fd6267921086a3470c431430b800e161c2c48dc685570aac06180070bfa1814ab284cf24220c2c009c0131d6a12bc756430b800e5214908868b0d0214b416c82ff050d045e34e8116850f001cae3828685ff37e417f850f0a2637ca17fceab0a2e37da16cc17727b10a1e2c38d11050e344a155c0c3000e1a042fe86050d16161c7169565099e38a490884b11c4e5214715852d0a1e3444689857f1c461bbc143cd170c321a7497788810e7a16d42c9414d809a048411240d98b0e1624b3c40598236226403f813e802712c42598ea88013517c05640078012001c6ec8587050e382cb0e8ea10026111c8f1401380260aac74f4013800e37641438e0b2c3a03647538059000e37640ab8db51d4612c42fe84d50c0a133c750811b00260734340868b0b0e16240a3853108622b04688895b1a263a740e4814d1efa462c1d885411b2e000c6768ffc829b201c3a9814c850f001c6ec95c3050d0aae2b88ea6850f3a8c1438ea11be251fc08a8ea70ae23a7c221959100061bdca988e8a81b3001c06c8dd8850f15b475342378d021a2c02680510a6507fe02593ac83fb0acc1d741dbaf161bd20bad3e123c1055e025979e823f16249bf40d982c60166ae18df080474accae740139d46001c6ec803d0bfa18142c4850d28fe143c6f88e9d009a05d421897372495001e02c8e7f000e39ac18597a880130c2c71240078012001c02c8e7f0b16004c6cb81a700463892009c0591cfe162c00980238aee5e3c72640138012001c06c95988013016473f812d048a090473587a71c79001e00480591cfe05ac0038df1021e008c6cb811f026e569c009411f80b239fc2c3858b065e0cd471e8e8b0552085a011c0071be2043c0048e9f00b239fc0b5812d01de004c09b832f066a076c71e4013821e011474f80591cfe05ac01a85890e8e1d343a98845086610dcb4a8e9c800f002474f80591cfe05ac09680350d1a19e4011811f0f521d340ff80071b6a010c393877902ae38f41ab8335026e004c0fe89d506d255c4a4c42258b16162401d86aa82af002474f81ff006a008c02c8e7f02d6001c6da80430e4e4acc08f874d009a04b42c3858b0b1200fc3d38e6b044a0cbc09b810d001a04440188e0b012a365c0568281251e055a112c059025a076e3d38e6b2ada055e3298ea4800f002474f81ff023e1d34011804d00b239fc0b580350b0e162c0ab8e6b000e38f401f95db1c16044409b832f06a255b410b8e8b1c9a3a9414082a925ea365c95981da800f047c3a681571cd6002474f81ff0046013402c8e7f02d600d419a95b1026e382c00380132bb61c9c01d87791b2e0a1c0fc4157809a016473f816b025a1e9c71e83352b6204dc705810d02ae576a0ffc0591cfe038407a80e901de03cc7358db51b2e38942bb8093036a393416c80d6823f0024ad3811e82b3093416c9262823f00d40048e9f0046016473f816b108a011c72680591cfe161c08f83511c7a0cd444d411f825a1a3433c91df06ad008e2198443086e4ebc750400980b204b4346867900120d5c3d38e6b1cfe0f4420a400980b239fc0048e252afa0024712811f1c16044402c8e7f02d6008c09b874d0ef604b43d38e3d03fe05646da41ff8b160f3474c822b05ba0c347268281281505660048e25023e382c01180e50fe1002602c8e7f001215dcbd08e4c8013089471e811f1c16044402c8e7f02d6008c09b874d0e7239ac0048d97050e076a004c009093a4d62004ce6b044a38f408f8e0b0222016473f816b004604dc3a6877b0e92056414081ff28165384726800913aa08dcbcd8ea4846f016473f816b006a16e43bb8726844b047c705811100b239fc0b58023026e1d3439c812d0b0e162c3d382171cd60a040ed8d9705523a2a0edc08901da02b2011c11f1c16016473f815902d604b401a86810d161a3434385870b16162433c83351c7a3a2c01f87a7042a55b4011821706a20aa473580811d4a0a047268d9701da011cae787370e56523ca258e9d2b0e4c2a08fc0591cfe076c19783351c7a55b408f41db80b204b4346867903b60d5c4e641db83b638947b68d970556016473f816b046e36d417f81b31d325e9c11242ff83b6389417f83f51be10bfe0839766846f016401f8e7f02d6012caed82368557016473f80ed01c639ac6da85770362393416c954283b7016473f816b025a076c07880eb01ca39ac6cb8db50f4e00ecbae804b2bb656e411bcea31be251fca2e41db80b239fc0b580350b160f341e88e8b1d3239acb8d975d045638f46cb8e4d066a076c17f82bb061a0a0439d8c9682b3161c11a82491d4a11642ea411faac23a9202cc57d2566047c02c8e6b268638940ac80f1106205a441687790e920f3c74c8e8b071608dc15591eb0502160471e83ab065e214c0098136846f20b402c8e6b2686389474583cf1d320e2c078815902d215f43a492b30c0e17dc6cb8237015a372c006832f23ee0acc1d44831820603f46cb8db5046e021c0564059823e01640ac84158ae638920acc82d023e069c7b68d9680b320b402c8d9701b35d747454059823e15f4959805901b236d404394d50159036620a882d0afa) (q (ReplayFast.packedGroup 6 0x3946c181591b1a39cc1858da106ce36642d580070b0e364cb8d8d8b0b22322a22ec0b301e611743bb80b91d1d117607295b308ba36dc00380b3061637042c58587281236b42c897a11b5e16ac645445d8d021a2c08f845d0ad614c222ec0e5016656cc185844b2ed636f46e0800708b2140cae18da488b3161c6a14367898216242a1430b88b25c520a4c3dd083503661b38148816703c407997a5106256cc738405f886e211202cc43b1089001e0039485000e036402c80b30a66017a143c5870b16391ca048e3480bf0164185823d08ba02cc143805f2f2602ca02fc05f00b608d42c3858b1b9a363471a8f8704260cbc14081a70fdd0c2e02c80b306163e1c1a18e928fdf372ca58477b81f65532299c30b0b0e162ca0497931c8d117602c80b32b520c2ebc98e3480b302cc0039565285a0a1c2c3858900b23acc1858dc702fe3674a358e1107fe570c6fb430b80b2117475580b30fde0a1c00395651d6603cc75e942d0b0e16246d98ddf006a523c39387370e92103423b84a11aae367202cc0070b0e16243bd80072aca0a1c29980072aca50b4059805908ba28643f7828702e20d746c2830b104a35ac39392b3141e22646ed8fc11c192266ab28d872b5205fc44c8dc928d601ec04084af1c0236a43298e05062a056418982811c060aeca524d879bba12b46f04d6b8fde0a1c0b8835d104a01943fb8d6a9b0b001cab2942d016611743f7828702e2161c2c480350e4e019495987490fee355c6e38d6b800e55946cd8d992c2e367a6abc0b3050e001c0d380af001a04dc197943b113128663f7828702e20d7400395650082161c2c48899081a01b403f84a11ce62094393806525661fdc2708ea91b36283c6e48e0f034e02bc04691db1b761454aed8df4941f068cb264825806a00dc0198a0f1b091fbebc988288b9f06842e7453381c21ddc73980932cd911766cb800680b3001c2c39489050e001cab28eb701e605c4a168eaf00920c2c6d0803300b20fca059c0070b0e162422e80b30a66371c6d045cf8222355a299c00708ba02cc14387ef2aca50b42c38589081a522423b84a11b3236746cd8d9100921b1c079855b0a66570c6c280350b9d14ce6cc80491b3a1a0434585331b0e14544bf811c88bb181c2c385f70b1608d422e82470492090c11e8e5b1c723924109971b20c1117611a858b1d0a08ec1178e5481670a1c3f780072aca50b422e8059050e03ac00385870b122264206948900f6020423b8eaf009202cc7c58281062901661438007034e068c6f180591c2911761438007104a11740d381a31ba60164703445d800e209414380eb00661fbc6cb845d1d01209614380eb00661fbc0039565285a161c2c48db5104a377c44c840d291201fc23b8eab28d6523c708873703462862412c28701d600cc00385870d8e55840d194892aca161c2c48899081a01fc23b855b1b92173c024957f2b86376a2e7c58700ca047495187f7104a13843288dd90b9e35ac6bf93cb266137666bd85b50d3e4cc46b34dc99bba51ac7074db5850e069cab04d978b0e52226c7c25d24fd2866057808d011236f40ab8e10941f362cad48d9093ab286450e84191411270e22184e125421502429c06b263920c607880eb1b1d20b60b881631bed20a602480471c9d1fbe0b887a982de3a0a3d3c23524c638d23bbc0f32ba517567088e150d8e381a2bed2db0b86175220ac1152b210a1e20a8575000e0a1c6d585890b0e59e4ab295cb1c52161c2c4857d01de371c6c4457d8eee05642be8e1d008e38bc71484451c36090c01b87a70e521e1c70e8e2f0486161ca44979728c51e9ea428e2b02ce570c6f4457d9c5e38a42228dc90afa362407795cb0f4e05ac0b68e212eb238aa3d3c7771c36056470e80471c5e090c01b80410b0e162439392b30f4e37fc3bd967a8f4f056470e804b0b16162404d95db006237a408694d08ef711dc20647798d161a34095975d1c451ddeab295cb2e36388a2bec4a12c6d1056003857d290a1a042fe86050d16161ca44852d09923ac475c8ebf1d8612b420a473b9cee3b12355c58b0b12012c04980310d161a340da81b102551756add92da855755c4aca4287850e175415545d78c2220a22eac0070afa129c90885870ba255842c9ceb7095e3aba2bed565000d15de0b0945c899b395c4be42ab850e15dc15543f58bfa181426742ab800e559406180070bfa18141fa86050bfa030c2668587000e0aac22a85d7018617f4303825b04a239bc72782ef0586270a155c0c30bfa18142be84cd1d5e161c1554577850e030c00385fd0c0a161c20885772ae255942668eb7055728441558a0e8aef104414380c30bfa181426a84cd0aee001c2c385892cf228442c38a0f055638ba2bbc605082217f406184d5099a0a1c003857701fe1a042fe868b290a12840608581142a15d42968709141a282c6bc936b142515de1438007082218142fe80c309aa1334340868b0b0e16242069485141211dc2968a0b0aee14ec5094577a8c23672285c4ef0a150aae2db8a12818f138406387ee850f0aac06180070bfa181418594852aca164c26685d50aee570c17f8013050d16e67628e771d7115de00380c30b2615dc2ea86052aca17f426685b9000e5594a42873b034a36746cd86ab1b3d1cee0039565290a37746f08ddf0d5712bc20a45d58b26) (ReplayFast.packedGroup 6 0x36e436282bd045a3d6a15fc4d70c2a006c00e8073057e0b0c362822d1ca1239630584a491ab1a4c4a048b7916e006c17e88f2916f0c3c49d89090d42006c9ce887f105e22dc48183611992240245bc909273a221439188811082184c039807106ea006c0378313094e00f401d80410a8e53fc2228d571f7a434c77f83d9034e11f40b4877491630eac838489789e6155a392d1bd11021e44981892c8dbf069c0d08ede861f1c9444b89670e4a225c039806f00ea2614458855b12a6176c4c6801b11fe00ec36f830f11de0bec055898b0b763c2236fc725003623fc36f806f007e01cc18992532ce6253a44bc725003601c4037807300ea22dc48188970bb623542ad88f491ab006c47e88f90b86184401e8041106a5d241fc81a51fc122de48888b711ca00f4020896b11aa243448981350ab65d944aa48d5922222dc4b58073003601bc18788f105f623542ad895491ab00ec02088d49223006c037807306260bf448845f38daa17ca488c8e50e4a01cc03a85db0b86444a472c6930e26000c4b94693926a006c03780730626248439288e50d2600fcb10894b129e494c47796dd128e24424a5c8e5126a58841db86b11296224c391888b0f5e223c3c889210e4a2194488890d11de078c458494badb623924a3c3a32c11251630883b70c864a0c91e926c9263069481849218d2624ea48dc0df2391243600d806f00e60e9c189907091d300fc0208bce914b18bc309803b007e0104157907705ee129426a859f8b3e1b92349c8e9121a1a4c34f869d114a259a486c8e50c260edc93789309217006c037803b007e01cc317827306260aca474c8e5076e248448d89352d9657ea472c01b11e5229601f80410c4e16a244cc6350cad1fbe87e847d1e1507de31a9250803701cc0388373003607dc49a87ef0d2a4cb443c82810dbe1bdc037863506021c5418a84c521ba245c6c48c148fdf23a4137801b03ee24d434a803b007e010431a86130fde0acc17b86e51102210432b85b30b86169449647ef803607dc49a86950c524e0449641f7803600ec01f8d9d03ee24ec36c889912d62554478826f2a8a16043f78987074e536445b894b09e2244c4b0818d076a0c642b18ab6913307dc49d88990fde23a244cc93b0e4a36740fb8d99113223941b0807300e20dd401e8075128e25142ed88a50b8604d47e648e58036179c49048998e4a006c01d803f12222394486826f0c5e0acc3f782f71132242a6ccc93b03ee58241d388e891330ed4a7641f7927622646cc807300e2367c197837503ee00fc6d083612151368601f83612e8d36666cf81f7007a00fc4b58d99116e04d47dc4d9f926a367cb0489089b3f367c48483a3122d367e140971d1242006c1bd8317076a5bd26ccc96b007a00fc6cc8fb29b3b24ec392892d126a248400d8d9b8d4646ba6ccc135116d365e11782ea9b2718d4bb94d91808a4ca26c6c03b0082362e798918308fa465a6c4c32306f5361e1b095169b0b160c95f4d839f563bc40d290269ad715b43844d57926a30561b08908956f3d4c2a94a198d3e2496309879c91ab0fe40558f048037006c4a048c986c2448244fced11f4a068c7cc483181aa3e14a3d401b9062227c00d8019033d227e50c889f293e232244fc89f293e235244fc07100ea4c842a6803d0076249429d904d1fce3cb40d2889e9433000c490494f928e1c944a74899925a1c9449d4831924225041de8003263d1fbe1d287ee904b021c07180092ebd1c9635487248fdf09bc31694268ef3013c025860b0c020bd239dc8cf0aca23120fdc59103f65cea260c1930656595a225c0fd08961304af7842a8a6703a40a7445da80e037c1a443678db21b741d542778c36541a0abc0b302ae37a42ba8dfc82af055c2b9815706ce038422e8277030614cc01d86ab23e514cead1853284ef055c1b38277267a4fea13bc45d02ae0d9c00383f10d0217f4345868d0b0e162c33c827728120d5c2ad856f0aea14c43848d790eee56e46f2873a8eef0a8c1d7473b981e3034609936b182916ae00383f11bc909de22e815706ce00ec070853301261aaca2c80d70d0217f430285f70b1215bc13b84c92d0210b222ec15706ce0384340868b0d1a161c33c845d298600948f08ccf0e760d4c15185aa8e770d9c0ab845d0d021a2c2c3858b281216ae2b785750a621744aba8c7b0e76508c759445d82ae1174a614533ab9236c40748e7088bb055c0708367004a181cad4978b2daa17820abc367016611740ab853301660d9c00383f10b0e162c0ff8dab01ce387ca04830b2b0a070c54a415781660d9c0ab8f6d1c51055e1b380b301d203d46d58e1f03fe055c3bc453386ce00942cc445d9c5203a407a8dab1c3e02e471141ff8076162c2c481fe86cf11741b3856b01de02cc714857b1d710d9e340868b0a6202cc1b385730ae238c21b3c53308ba038c07780b3000e0fc42fe86050bee12947148df51d5236ec75985150b563ad426483668b57181c34681b903620e7c7078c3713c6063463a436780ba03841b393251c1d14ce22e80ed01c603bc02e800707e21a04302868d0d0e17dc2c48679023e59dc21883eb094a37d46dd8e711d663adc75a85130a660d9c70781572af23772299c6050b125db4a46445d816636242ba8da286cf144c0038587022a564456f83f9156d02ce075845d0166))) (q (ReplayFast.packedGroup 6 0x2052700d0312096194c8284dff9f0624b47954dfd8bf617d4b494df9807200dc0198ef89be747740f84df1831a5c026efd6192c36067a6edc2630c4617ca6eccf171fa11a0e34c86829ba70c941094dcb8d3e47b26e4c26707720e0201dc5bb0075371e92693c89b8b0cac0c983989b771a5c413882f0b2a1b2c0f9835d06a536b631a826306020ed42628dad28ae21348174db98d4e0c649bb4db584ae09741ab4db18c4648d231dc63b1111361618c8d849a7f0ed491b91bb27d530a6a1e8c290d4e34fa1a1c34304210cfe138833e855f096412a82ae902b059c2a292cd00e51f9e077967a8cbf161420c87e68bbb17e43008495012e599210fd3f1026a087a06cc6e70dca177432f8814801f206440e92911225003611c94a30e820314006800f01b11c0e1df87029b5f0714a2081c286ff19c41bf4dad84c618d418096e12d153686b3390d08fbf0ecc851478588c654e498b42cb87660b2a255d69f252201bc44286630dc90b2e3ef82670da2184c31c82fd0dce220443c88850f32210442391d10e46102416594ff2d0a5a7c1eb83d301d212ac11e87849b3f0bec9464d9d8daa5cf26ccc0bf018200949e94d95806600dc01c80351d9a12847da428d8c2e0a326abc61f1aad1b3e34f86cf26ca1b92444c3b5246e222c3d7871d0dca19944444487806600e42318615090e1b3a6c6c4c50f1623fa241c0330072118430a84d7090536260ea81d70105355e019803927c91b3e27886ce992f1b9c90a973e8b2f186497792d1006e00e434e8596851b00cc01b828c982b08c41198081005e10aa3f4c6bb083218f42af846509e61fa425a401980324a7a5f6c0192f112f3e00c97328d57006435544bf803212fa181c01906051d4600c875096db00646e2481b8032206a55bc0192395283e00c9416932f006498343ed80320fb24c9c0192611264600c930a931b00648d1485b8032216a4c5c01924e111b600c846c930f00649254985803247c24b9c019235100c600c80308107006404148558c8621524b8d0e521c612bc7af496b8db65b8a116c6490459259eaf086f48eff187c3bf431d806e0c72485c6391215017e024805e83f7090c0fd49618abe4b624acc6d12c55255e368925e92ab1a649c04953806e325a4a8c61b17d91cbe34b872e8fb31bdc3ec48558d7221524a7c6d527f91e7634f879c92974e8c003437589ae0dd2299c0430a65251e34c93a692831a8c5b6493d8c365d22385c61b0e1524ee34a97828f07186c8704149886a052227cc1a10f0501c6239807087df13e41f749358c6a5e02496c0e32ebd248606f938c9093037c424435381be0d4a1acc0df06b10d5606f8354922f06c4aa1431d86320c72489c6d71cf924463258e62921b037cb19490b8c2e57c2484c6b72de50f9e36a83e6920f18a449e49038c6e5c4a480c0df29f517b636a85ec83231b540c847a38d361e8a47fc6172a211ab636a96a68b471ab42d148fd8d62580247cc04f2bb123de00c845b04b64ac247ac29f2175017e079805e91e711f42d248f182c2043c28b80112b39221e93d8887298923be80b84af20310d5e06f835691d3037c38f48e1800e365423e8e9a91b30064b22445d8a2e539220dc18108b900463a187d525aa004420d48d58b22140c60848b78c22184c64748b184aa0d1ca9e94ac914b00cc071871a8fdf11dc1ed84068e4b03ac0798f2a8d8b4d6405d82a7012d065e09081bd032d1a4e03d80790bb1191606a864b07764d422f1c6950d3e34da2d3c56515b916960758a0e86f710f4222917a86eb118431b84b4864f05cc07a872c861f3f740d38f20858f00a4016819e857f0afc84a83cb20f90afe1e8975084f710fc1fd42758c5e09d405a82b281a70064342868f0a6e0fbc018407581be0c9c1ac407382ce052a038c27b01a60292037c7b525221c8444285570bc61b9a020cf6b0586430201ecf4720ba0b0c832401d8f6e4a5200dc69f262a5a8a00cc01b11e6006401e89168033007400c83b3126a1a541bd831728e65cb201fd763109d00f66c48018803b0c3c49d4019861e006400e85b3007a255c47489910b6a264a01ec01d0b66006446a8693007e010401e806f12a6169c2d289510cea17d43ec406f803200f400e85c312a900f600e85b311d200f403788ef0b8623c2037c01d0b6623a400d806f11fe170c481406f803a16cc474890905f60984392401d803a006c037807306262424187869300e20bf401d8375132e25c41b0800321b900f600d806f00e60c4c187890b116100eebbf939c803b006c00c88b712120c3c48388f711ea1a8431b953311c2242c1d588a48033007445b80190d26000c4ac401d803601bc01d804100e6007401e83130fdd00f645b801d00de01d423b84eb00e6194c2ec8d8c803b22dc00c801b11ee0bf4037801b00e60c4c45b806f00ea11dc27591088033006c00c84d70c6e2404187801b120e5ba4481401980de01d445b847709d6235400c801b01b60c3c00e803f00e6135c15f803d1c7e39047a888d9058e42ccafe90a106260b0c85242c78c2a0b141638e650d8a213201ec645003601bc01e807306260bf47e146459212006c0378073066a191418982fd21a91916038807306e90afe30a89090da21a8437184d70c2a19140378075116e11dc27580190036036c00e8073110221e4420865b057e) (q (ReplayFast.packedGroup 6 0x419e7e281a120613f6e8f790729f9b57e4978819913163f327dfd0671fb63efa838c647037e0efc2678473033d41bea5e8647099e4bcc23980bea0d713747c58e9907e5415e37b9056933f269c4d0899f133a0a644d4506582ca00327edc1a71e013e360de960291cb17ec4724ef1a11e3e3477840a588de02927cbc3232e893b3e7ed908a8dbf3e5c36f81a31d9d3b9e0d38ee69337267426b899a9fe30f2c8334dd39ba60d52741cff121153716aa58dc51d05374e6e982d69f7b1a343458fbc9d1b3a3471150558d6a1acc63c4e41a0aa390282ed48b099d389e7168e271bd25e5c28b8c78a0af000c547443b86f610ec1f9505588a65aaa817c081205d411674c8f8b0e553c1601c80331e09410e22d85d9205f01f42a650278006267a80cd48d27d21532116c1e50459370615292e88b27164c6e04f978dbe3e5a7edcf1f034e3f6a76cc1a103463b6280bc6292d1d400e7df83d11f8d3ff612d89129ff70f447864f999f324212792cf25210907b612681ec827b04f482d83aa9ff304a41c596fc914b229488f4ff3934e16ec4d449a59faa068481d472f934e26944d0899d0e5e26a27f8d0670ca642127f3c5f9272d3f0e2fa96ee9dbf0efc0e44cf58b8616ec67a40dd9dbe03727dcd57b2ab93ea6226842e9f4716ec54b444188822faa7c6c3d1079e448a01fc03f0cb53d9eb1d81c89d5f3abc1e583d121253abe87a83cd20dd309e1808eae95ff0c0417e8afe88d317e423444418b76170c613443b888210ec8bc4f259e4a44627b1cf67221d3d667b18fa49e0705ecb1d4d7b9eb23ea26bbcd7b1e0635da7acd079066a415a7a3c049008e010c7ac4eef853a0c32769c035007200cc7694eeb9dd63bba21ad187086a45f2792c3cd229103767a38f8d02ca3e8a06bc23504623a6204fc0fb12260c1c06b80dd0052027c216951c89bb3c947e140619e8a10f426c84dd1e0a01847dc4f2582c605bc7fd8653200d3c167928f049fc3011c0228ff09dd703c47754eef9dd603d40768eee9d9b00d401b80331d993f462da85c319253ede265844d1f6d3f3604d84ce8cef19dc57885bb15dd19de2e186769f87058c0b790029f7b04ac4c342e781e601140b1814f05cd3a7e07b80931d3e516279bc0451e6d3e667cc91189f734114329904286f30bf41bc42578bb2174412b951e9f6f191c2678fb5899611c4216437b81e6074c3b887730e56017c1bd4f8b808a3e2a7d9c4b3225d3ade0788eb69f630b541864ea59d4a3ada76fc1691dbd3a9607a8ea49f5759d4793c02f08593c9679386531e493d167a2843d088a43ea7ccc3d121c9229696b90ea8193229495d80c89f1f44ac12190aa9f1701240238ff89e6f011c0218f369f03013c12680829ec741d419a90549eb73d6c7e682431f613d6e12082491f6d3d4e121823d21413d460b5816d22813bd607780e31f051c9639280ef1de93d3604395ac9e8f05ac0b481611fe5244e025891291e740c478588f321f93d16883844121f13c5e784919708764622784c445086e463a783c0e301de3d8a77fc7532b6d3be67b4841f22053bae77580eb01e63c1a775ceeb01de41aa765c98b23a53b1e7658ef901de03a47634ef99dde038c7a64ecb81d603cc0728eca9de343541e690f09dbf05bc0b18f8e9d870f040e44ebf809603dc0414eb7a86a3d147b14eb584a609641ab4eb18c261a549204b0b86020bf45854eaf85fa2c32582c30105fa2c12756cdb50bb13aae17e8b029d4f44f41e890989d4b039c7a64ea380a211240414ea1822a564a5b5c5c30b6a2daa004c0092c813a7e9ba80da9d3b05e4b1d48e386022c923a6c30105fa238a02cc04900b1173e1f1803087f705a4a5785cf0e9a002c3e583fa8247218c9fa81229d3717dc30284a4829312bc20f94d7029102f614f80bc9d333a6474d82470472430a74dce99217208f486d4e998476092412290bc9d1f431411c90dc9d171454a4394a908413a0e9cf80309d031aa431293cf264d227e26b8e5085874b8c44f400d8586003273fc1a303423b6a478c4b311e139f621b84ad11e139deb5a84b1095a3e02739c241048a429a498c9311e1539ae11f93989b1b096c4c2437d9cd60df40f98e730c6a26bc1318d8c9cd70df40f98e6b041e279c4f58f350d2e170c30894ea86fb27bc1be8713278d0df60f98e731cd60c5c4d7826306f939ce19189da9cd70c8c4ed8685133239ac7314e71876626fa737c5d1089e4844b474e6b87664dd44df4e63876a27ba72bc4f326765cfa583c301160d39464478e4f8c2a21043f084812e5e1952726c6a727c5391ea9a86470d0249a246cc183020e2362720c5870c5218323d6c2630f5938fe0c690248423111c12486c70239079e0f38210903f05b40b881731f45169622381710e590d6e2509466852707941ad804f08aa16748ff829308da5852030c0eb02a21694030881e81b34db443c80d89c7b0fe45924e3189ae46e26adcd5b052233ba0f6c1ed045d24e649c8ab09c4b1adc35c8c78922703ec041464f8156185c131846328b6063440c881d0fc21e449488485147a193c4894e1d9fd2068484e4e1b8d46471ca814bab8c7218dc3198baa9c27139c27280829c1b17e42fa804b00a2134a615c6a30d4e30aa705c5610ac6282a6eccdd920fd381e78e8fd9034e4222702d1511fb2140c8b24e038a26) (ReplayFast.packedGroup 6 0xf440204f4f8c665ba27a3c079045d3c16859916e9db3132c56384cf00a21d425b6c08316da36d24cfc097133d39de0e4865d024200c2720c38b0789358e30184ce99eb0e2c3974b09858e10aa15fc2bf21b643da21dc6d9074a10ea563c4cb07ea147a514c44d085510ee21d819e944b149c0e44a0d8dba4eca496c6dd071e2fb434840e790c61d543ac92b30e865b0417d892c801b41cc7a780e70019267e84991e08ee34654a4d9110867b1dc4234833c933b45d48a183cb2221266e4cd8e0b141a1594512499b945228cc2af8a1685a733d4169498f9ac6263c2b185611a29263e68f85651aa11fc691c923d11311dc623482b30c061322239c71f0389115e17e83011611042e08590e486fb0c24183808283df0b5c1be835483d307a419681ef05610dee1e68f6a851311cc144409f8c22185c5924061813e191c2b680610302153422b85f92ab64c8c229843326aa410caf4902f24261a0433a95510db658742b787710dea0dec09f96312f160c540158e011dce3c147ed8eeb045e068c8354771813e01840c086472ab64c8c2ae44dda73a4d2c8d642d3a8de33da04fc56d00c206049aa809f05a63b64af4902f1f5214e418a877106f74f1c0a242d3a93e406204fc56d1f5201840c0853926aa0b4c04f946b0ade156cae1837b28b21dc21bdd49f2d790b4eaf480610302563c04f4185ab12530a04fc0610302153422993550ada410c8178fa91dce3c142b78fdb1dd6587470081a3133e3f6ca4f82312aa23e2c1b984dd1d320dea030c56d013e0184b1393950382441a030c56d013e0b4c80c90430ada018404f856f030a15ac16992e11d4a3e3470089a31fb6266c4c787f0933715b404f82d300c24b847d4817b0ade056c01582331e8e26742b58ea5005a54944d1899b1fb5267604f856d00c215bc0c28f8d0ad6410c83c499b9d3200d40b4837a85a7527c9ca4185a63e4e5478196ec813f01842b6809f05a6128c24a81852031126622d921a85a7018404f856d0202030405d82a7052e026424c9018830b4c7c1698498813f027c030856d0db60614909868129b6441a0c2c0610ad6027ca2c856d1f5214e40c2855b0ee10616030906303091dc61ff8ac6830b15ac04f81850ada410c83c8ff31336465a2d4d06720e5061603080ff030a027c0ec43ff9cee5b34b5a409f8ada527c1ff9019013d0ffe0c3902f06e5027e2b6856f0fda01841ff85a9290615b42b7809f0ab61cbe1d683ab05520d5a04fd49f077e027c76f45a98ade0ffc2b6949f00c21b6c0e1804b25c2024c7de864708d6424ca5e4207840e16a2248c0e91cf9101607480f51ed10ffe03096370ade018483181c285bb519c0e1409fac4e4b82030c061272a01840bd856d05ba410ca4f8f03205e57a49aa854d08a6532c2b787090e1e19d4a0d81c106260b3476390791fb63b9c4d18fb920e22292030c7710ada0b7482185390ade018481795e9203215ac2ad831524fa4c7c169809f0c5e066c1e184990cea1a1424890bd059a1cba030c56f0ee215b416e9043205e26742b58fdb1dce267c909864708d64c8c33a84572efa47d48f48405292a495474c8fb9211e3804810806107fd1dc62b6949f203239042b7856d293e410c2b58eeb1fb63b9c8178f9503a65254118876f0ee21fb49598ff69c8315bc2b69043133b15ac82242dd8ada438c891899d2c4e15ac04fcfb705ba0c34a4693e9013d267636d856d2086448c81795e9062a4064324931f05a649f487183c30cea39042b7853903362672397c2c30e5d390672087889db342ac98f91f8933b3b644ce51238ad6448a5b5cb6b1649448e821856d21c615bc8228998958f2b2c56496b9158d447e07680ef221143e687c870c9e0f03b478350e3a1c615b4a4f902f203252542b787eca1c715ac2b6949f205e08c48219019292a3a642b795e91dce268c7758fdb208a00cc0b490711e06438cb1381bf1f6d438e7d496c91f160efc1bd82c7237d41c60b481d30ede4acc87d8e01297e447c3f84ff78ada3f6c4d181690066438c7818ff71f525df4b13802d20e1438e7ed90fb1c02438ca5f911f865e0a041d4430f861e4232883c56b1f6d41168228fda9dd34b9c73f8ee91f3d43ee1df92df21f31c3c34293d69e3f454c23e8f1e940b184c30a8a048b3f184c2cf4f9582d2058c7ca50f582d205bc7e750f1a9be070a875d2dd28214396ab58082a1330db43f65063abd2519a822cee7034e268a7fbcf1720893b2607780f501d23b22795c1a71e1500368398f4f1fee0034831443b8b0204a221ad0991e56069c7f2437b86f60fcc21d8434a1c738047ed87f1134543860d0903ea12718bc14d860c9f4305840b590088dbf1b7c7d050799fb6380483c81a12125436e83983cd21b94356319863914d9434ebc28daaa197012ca6d80931f79430e0d28f20a18318bc15a4ee9834e3ba285ec3ad07560a74a4a8356a17340848008653203542ce32991769d6f18bc13882b29d4b3adc7524f83a212432c89e901b1f0641960739064a1570b748fc4ee79e163cc43298f2a9db34b9c33b8ed91dce3e7a854c6850255268e7e28feb0ca63f924cec99d1336268c4d087e9134d429605d82ad012d428e1518b6ea1430bf420450939f8a194c7f5508f9d4e44227d7cfaf07a23f3a845d5971bb941e67008fdb03423f9283bcdd10759)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc117891909c64cfc17886f7197201843c342f190621b94440887f0f221fec4178c370d6a240a117c06f0c8e1f141e093750d5e30f411785ad2a5253e2117cc3d01aa1b446608ca3198a184ca7c84f308c621e41b5881304be4a54178947b03120934117965d039600ac0ea815a8f8b01bc61f8b7b0c720bf475884d98b7630f2037c06f267e138c48c84d90d2a030c37b80610dca22043cc851b17021e1e00192fd2c4d146e13383b3214101be37b806f293e146c0018c668a374dd435783c10a361e1c9ed888110f220f4409917b0b5a320a3c3c695189e1f14372451ba9f221e44098c5122f63212037c06f0f0e2e0c34a86e511021e641d986391246146a037c06f27b621e4409917b124e24a41658b8480df2df413383b300de312a41fc86d188621b42098c7f0c2620fc48c8c8918aa063427993a90dcd20fe5c7893f107d2586090819e929f0edc5bd490396f630d429d9313128e47649af813507e216cc61d8bdb270a4ec458c82f9186121b64368c37214a21d631a92e5187121b643686b9076a472a436c53f18e920c634f86951971036635c856109e603623e2c881107a16b631985bb0f8a16b410d841110610a2e06a910704de1394a3d84cb04360a2a41fc267076601bc4c482ca8dfb07440e7969c80df13cc0c6806f07010bd620c858509e64a6c4b0918b1032030c12f883d22f20bd2337c6fd17721bfa29fc18d0a7e0ed40378875242a0dfa2f7c66d0cce19bc2f785568d0714ec2778682900b0c648e144db8f663f92209c41309b6310228ec4192e4620e441f9259252620142ac84b90a3a062406181470395200e41c92592e7d136e63e8c6309b63254b91883924b2472464344db932a35c425a8d7e8827136c61b861318f64eac440883d18b218dc63c87c5008e104a3c3c98112fe0b2c5e144139246104a394cbab1a2a2e9c8b08d128a370bf416882ca89b7136c3098c33192e30e226dc4db0d2a1b944408879107a204c39497230a351ca634a86e510f24744409887f105e2204420861318b606341bf83210a3519462dd96b90a1e16b226dc4db2381146e641973f18bd136e4098c852e7e318226cc933126e0b2c5c544a997562e9468391611a11104e2c286d10c261a542dd86b30dca3ac4440887f107a210441787c50b5a195466486c90472104c26d84a902e61ca4423878704ce09ac11044b5883218f435d858509e6157c23291c91032205c3f5883d100612e425a890310da146c28e865109b216fc964894f1b5a1d0413680c4a01745648ab85132015474e8e883b31cda077a444c6411111472e8529238a393157c73351c789e606342af91831ccd470e09a9296a38321e4a7c51bd8c2653e464b887918ca4694b7f51af860200fa8d4c4650b0a59aa8d1c55f08ca1564965972286ff0dfcb1e42c18f8a0b041b8519786460e8cb579745061a3c028c7d76f10ae491a8c5c46524465cfa063c0e9018d18762e1861ca313459c808851322d121666cf878d909e21643d7878d230f1c8c0f1518386321a6c2f7c6d70bdd399e0c68e66a2f713ccb8f51798436487a8b0c2fd22a716ec7584dc987725bec6e45151898205028a5c6bf07d545267df8ff11bb10c5e18b83569cff39fc975512f8766475a439c6a710e523968f488e4a1c33f74870908ca2571bbc1615125a00606848165123a5f641ca885c3a52809441e06a9106843f0c6410f93ea8dff0ed490086fea20f192c1be93c085430ed415050f3ab864712874d5810e5d387670e904ea113436c84450e58dde381a7f8c3cf1fe13d9e7008fdb03463b9a78fcf67038d032602180c88c133c7c8b045ff8bfe182426750e39e1a3f1c0d29032a14b184ca004f059e0a43da4cfc99f214a03024cfc4a3133d40664d190191dcd436e88e83d121d13fd6289850f1fe942f611d8245217d3a6e00383f11d3542461b08a989da300d40198ed0a0ff42f4843445188a25aaa5d7d125175e42441e890f2826f05b409b40bd865e3d6405e829f004e4ed27f8d07f1fe241d2864d47121d93fee7fd8f00a05b442c81650bda2960f3488d4009810e0022859d2bd286142ae18b8354840f18a410341e7aa9e079ca3d41038206519a849c6970d95423e31a925690e70c644394c199832179c6a8507199d21f645ac4d858dae3612814c6352e01142e9b1850a9f5b160c30891c09f3b1a6c18c83b50ce50266a5e80bf26b202642674ef39fd23cbc0d3909c9dcb413c79781a51fd13b5e76b8fad1de606948144ed79dca3e740d18ed69dcb069c0d08ee4958f5d3c563506baade33da114c22905dd419e1b08bdea0c7012c02884ca8a1313c4284502f877e5ce2532c3b5076e2992538c3b714e1406e0e4838b03853f961d9972c9213098c4844f5da05e3f3a6ffc427006111be23780da807f184c01f4351a1920b041628f5c86533f946ff835120350c9619483250751410e7ef8f23034a4102498c9311f893e560478f94a05f069c78a4f2b9e563f1280cc1a51c013ca679481a71fc53fde08a95829fe711aca8e4fb7a59e132a7d4c0e503a53e560799480979f06e45e74dad8daa4992537c6f714dd367e30b8d9e8fb318546d645a78ac6169a2eec6bd0fb10fbe0b094cc830b03fc0c243438c121772125c255068508b6125822c87db11c41f7439387260fb27c6c55b09d5122630a84888083) (ReplayFast.packedGroup 6 0x1584847421f801e01bc10f86470e261c24a4f86af0ab608bc1c08c751642312422b83b88703156c38993c718ea11e4633422f8e26191c2ad870f0762527c11783d507020634285917b103220743c8876b25225a94b448b008a172df46278b1b0b7621621c0c18d0ba60e043da872122f631421eacc8518d21a6429d8c832a2a2c8a117c7130c8e1c242ad86af293e4f1c11783d508f311e42f68b712ce62f7223ccc512ce62e2a1eac4f3031a31bc1ea917b23062f821eacbf510ca2e5a117c22f18d1087e1ea821f18fd0ee61318a3d0f16204c8e8887c843f0f54037800f077206342d0850b043e11e4a2d8819103a1e443b59291254d11e62ad8c54843f0ee49e3821f0ab611e210fc18d043e516a23ccbff08f233fa2d0c3d50006142e1ea8c7288f31ad4279818d230645ec62a43d587aa01bc0078479077213c40c68c7b0d620f961da9655111648e21eac06f001e0f541dc83b507c90dae231836b1bb511e60ce83b887cb063479a888b24b21ebc1bf43d580de003c1dc818d0c6a359200ecd3f27d619a400e43b98ab632241ea8c6907724f1c2ad857500060e9c31686d908f2192c910826f08be0f94640850b18920ed4b6b8d508a1718d435c83b5246e223c39e87e126224f34678447988f233a46a88bbd076a1854358962105fa1fc4a558d4c88f318d406f86b9076a48dc447888d1116224c3cc87fb105e1ebc391847905fa5a7c954851b07a60624061835d0386570c85544799796168423c43b998d20ee460c8d5489df0a446b443b998d213bc1dc447997962e6c49f8bc8882f562ca33830e87ef57a49a343d587aa0ed479a888f1116224c3c887af0e461e4a1eaccf11ae61f645b143b9990a1ad46448f9d17c9003e0078c3d07720f546198c370d7610642af8e570a7630fa1eaccb3195232e44019722877330f46558cbf198a0a6465a431f8ac65b4439082a1912259a2062c6170d2e170c1fb8fac801f01bc00780c48317543417c400f8e26527c5d5818b05420c7c0c685cb08ca003c2e5881d2522206441e818d07aa41542f683b9278e2c9cb918b2087730ee4b918be287ab5a7c5c543b9ad3e2e2218fcc8519060a6463a42a198d2247c63384b518d908be36b8be5190a320c1ea8c7483171c4ca4f8c5718b6156c5bf967318890316037818b018a31cc001855b278e0cbc117863704d60a840c685cb08ca003c59642a1ae5633cc13183010a1509aeb928d3b1a662d5c67384f31c6108be6918d0d19be193c5a740c583160ee4062822f04d61ef42ad863520e2199c27882a084d708bc31a831f24920ed4337888f1116224c5a987910f5e461a117c635045e1ae437d40c58c6a0aec13783a7278e156c2b6890704d611e406285f30cde105c43b8d4c8be719bc67440c58c6a15946f880c519e214ec8b244798c6a11e40c68df11a2a335441a8d1088f3335c1da847884d718d415d826b0be60c7a135c26b1a0117ce33780c519c5142e2f98a3c843f205c40e87a10ed64a4410f8bee896f2074948876b102e1e8410f431f8c820c7a241c6410cdd062e0c5892918fd0f562c2880484db0fe42858950831718d4136818b063e19bc60c431f8cde34aa0c5c635031637c418f85e717c90c7e49a8c208317159435c8635063e4724390889103150c7e31a8d37181e0ed418c951b0f3e1eec1ea426d8d0634046018d150bde343a135ccd31b26340a0c5c3b50e01031630a83b52c3e09ac13684d708c218d435c8565249212dc44780430fc2120c062818b063e1bfa49fc53b29e124d61da8db8925331946448c9b0d6a471c5f74855a6a63322337c18d08ca158c337422f968e343c68a8263045d1ef62b29249111e222c449879124b21ebc3918e67076a1e4e0f18b228df737c431a8b4904c613141da87bd0f1648dc8dd81e2882f35444c7818d12510316924888f10821fac2b286b909ae0dd473284b7082e0c1499580c48d0718d46f88c5a8ccf199c3588d5119d6376c5ae465989ae393a0cec3b5033917be35885ec8773156c1dc85ef17622f1c5d18bd9179a2eec26b86b5283a157c34c853b237217b49a7929916222de4b598bd48bdf24d449f85ef0cb2118ca2d88190e421f84448868309ae158c4a8927b1c9e2f42341d6ff174d19665e58bbd175221dc2b2846109ae59a47288bc88bdf2e945da8bb308c24d721dcc935077217ba2f9c793248d11e668f96d71a350ee61dc8267126a0bf43de86fb07ae1fe442685f30c2a587ca80874f0cb6347c68184791a1d17ce2f9865919e233a43418dc88e9f0634231836b2bed19660c68dc90772099c42a8da11a2917ce6728ce3031a37222f7c5ef0c2a0bf44a384d723a6213432c85b323a61f74133874f07e24c9c2f9967312a235a22f9cd3b0be635024a3cd232ce6343249fcb9b1be22e62494c4650cdd0f561da86b106321a6c1b083d51a7d17ce2c185f28bdf099c66f8cf319de063427984650abe44ba209c5f306d719842f7406f80de3104037836b0dee104ca4f8927800631c2209c36b082601bc63e93e718e229bc3578c99192a321c34c853b0b761f2498749038aea589a436d08d1e42068c81f483fab863ba21b5c06f06d51f168b3914d22c6110c97e81b31ef2031c81f447988f2251a3c3c4cb2ab2070a1b5cc9d190e4adc0ce8c7c85e3158463e422f8d625192037c413107e)) (q (ReplayFast.packedGroup 6 0xbc60e894f910fe20bc6418c8505a31a54664428d89c63fcc83788e484c313cc1ec418b8c461614130863f031500fe0378019026200fc38a828d049a2c3c1869111193a0bc4643428d8e2a39ec3708e6907620eec0d9828d09aa138c64e8e2505a22f5ca748bd285a35b6c44788411ffe53fa145c0ab08c6242a01fc1310e2a00fc0378019094e12e412682d1051603645c142d19c4a5b6cafa888b0e3a0b449f68b62897300640378e7b1cd206cc146833989c61572146c3390afd00fe38a8131003201bc01f824d171e01bc01f8c8918fe53e4440879110f20c34b3e91111cea1b4425386130c722cb4130828d1286210c2a780a8807f0c8c73d83a10dc239a41dd91690c2606cc0de9011007e2f1c5ec8bd50a324eac2e18dbb10fd00fe19c857f09aa0bf431c803e867339a41d0961d12362484105949485170cdc14542d181b20b42126c3bb01aa48bc126864485a30edc32182fd29f200fc440888506721e64420872308ee0b442a383d307ae111449182490df90a2e5de94f924561ae491c424da33e0934bbb8f1e826304c4145871518fa0db44dd91430ac2321a145cc9d026304c400c806f051603645f1806f00320a2c350939d236621fc4178c7b06c2332463c41d183a22f92145cbe518ea1ae435086130c6a4e74a7788810762210419b8279098248bc32582f711f2196c26a927513160a2caa5413180de006438a86bb06da297489083af026212e45f74131a24235e436e922f0c8a192c0f68dc12cae117c0c48130897331fc30988811082326c5c782fd0ce253fa145c28b075d0f669d48a26866f0edc5c2428b9c4a18d430980d529f2220441e88410cb613547da807f0516320a098cc8929f221e4409889718fd00ee0018bba803301bc09883bf003200ec73d8337293e43e438781890c620f646a98d171ac2357c5af8bc50daa46a21eccc99192a12e427991a318c50cde63e83bf1cf60cdc25c84f30dee3254319851d0c9209e493b818907b2000c685451d8b7612e41868b0f18c6157c20c910f294243fa25ccd6d1a422d9431985bb2e4644fc92843378dee000c6a4403b803204c403783bf066e00ec63e84f324ee062413c8649192a18cc63183d988ca157c25c88190ab10cde00c8337190e31f41b689bb194a450a19bc019026201bc01d8c7d19321ad427983bf0dee2eac0018c6308ca157c28e8d44807735c46b68d211aa6308c35a85bb2e464d4cbb84019826201bc1df803b26ea130493b86af0312065400c8e7b066e0f642a993ed10f2204c4408841107a184c62c84650aaa31e42f4c6370df5154e68a8d5d13062d74a7c86370602220401f884109ae548c9288ceb0bda35621ecc79309e64fb443c8813112e17a42a9973f110220f4328895d125e02a45a54337866e35446a783d916b100660378131007649dc0c4927326ea1abc1d786ff0032184ca7c888110fe21e44418885107a21043d0882f10261da43918c7b0d2a3164232863721a2155407686fb8b761f32076cc1d125e25ec0764019a4ee062400c86490dba13cc30994f90df6325c43f88790d2a419c41788130f0a332444b977919b51bfe63a8337866e316a01dc13100de0efc01d86ff1cf61c0487c870f03120c34318878b0da2184c3c786950dca1ca444084651082115c73a8371108e2f041308b5a8f1f3454232878e8f1739ec309878b0f27184c4998c9712c602a45a647018dee1c045d5872908ca1e3c00184571d6216ec697478f8c261b445e18d5d16ba53e42c290228e031bdc30987010f171a54372953711022104582837118bd1c063098003192e342237fc06f026200ec1df86ff21f24b7c0c486af0e02184c63d86950dca1ca4440887f08ca2104417801b0f1634ba380c6130df61a543728c9710fe419c417962f09511bfe037813100761bdc37f87010d2a1b94440887f108220bc0018d2f0d661e2e2dd85472ee22dd2380c0031a611bfe30986fb0d2a1b8ca9b887f105e419c6648c5e8df7184c64b8c60807700ec63a43d98d2a16ec6be403b877e00ec73d83d921f2064c18680611616443488885130a1e4004881815b00fe10ba1ecc3bf1cf6316c37b86371616321475885bb000634d201dc03b066f321434a86e5110220f4b918c82851f3c0caf496c8807730145d48d1f00763472098c131193a04c463e833702625da463140a98c4213cc180884b110221e444188850f22210440987690e46225c94a85f10bd223fc14792510cb6090c05484452d3a073c0d4816b07b11aee9ce93ed185d1a0e8e78fc882630cdc09891bd18fd19c69ce88850e4621fc41784d50d6a0d848d683d90a7207342bf413182620cde6438337191112e620c87eb107a12e43c7921e866f316ca7c8879234a0cda337d2492cd2354219cc8810f22312417c8b20866f492463a41d186c23212098d70b01b23162076c3610aae19a43389771235a0cdc19c8447048604c439681d1035603b41ec46678006339a2f9c0031a1917b62d983028ba7335c0558b48843f58dca3380771e3d01be037800f043e142c323855b0ba602642e98713293e0c342ad8c3116320c04b7245d38e264f1c61b836d00c230d461f853b266645022d0c5c31649142e10f8c37043e310c037821f0ab630e42b084f310ea222c92c92c3186111e6077969c87ab18d49ae4381ade22584b2e422f8d72) (q (ReplayFast.packedGroup 6 0x562c70342cf8aea00f4487830d06da080c844836d05da0b3c17e90ce8407000c2ad820285e302fcba180c080771ac41e8836100762dc2176c205131d0a2e186919f22a109363778018843f3c1c7648f10840709ac2f9403d874a09cc3168a4704065794a01855b077606cca0c803d043d040ea3381032bd215fa10fc36d03da0a7c3f64203874a09cc523836d2f46080c2ba828b0776156c10f824c8517080c2ba83a504e65e8c523862d0ab6506401e821f1c0e37641db82ce807b2b941b681bf05160a7c844898f040a00f4167d7910ac2158c5d3428b86da09367038213931e033c102d0670ac60742101c3a504e65e8c712836d148e18b42c086dd2216243c1ce83b10ab61bac2b885750d0a44ac97090f100fe01f403b93e9017658c49298f99211200a43189475131e101c91b8789111a16cc417977117ba135c5ef417f803201bc00a83a30646156cb5782052e8a0c340bf970927e606cc48087ed106e0c3a0bfc06f003200541028203042601bc00c857507465abc18683230ab65d14480828b05da3efca3586ed0ae205fc0df824c82ff01fc2658f2702fd0a2e844883721c90936904954b0c06182c0bf84c884270c8c1d180df0ab65d1436e94c7073a1bb42b885750c06181c30584c9225605fc35f834882ff037c03e817f06a65a6c109420387465abc102967d061a0c8c2ad9745049a5c249f9953b23aa06fc48081b3121a383495682031f7e139c27292030fd9093600183a32d5e59f42ad866716ae02ac8cb42058746037c2ad83230dba18b473d93dd1cd225cc0df8193032a15c41029063099600c4211914a802b0064037801505160b3c178824d07b20f841c443d9861a4262178c28b0ab6005412680ed2cfa0c341ec82f107c306c40c981b32a9615cc83192ad1316358c94442f181da0bc41ecc7ed28da3efa176cb0b0ac2115a168cb67184a33cc2778d3a859f01bc00c828b002a0934176830d05a207341c4838b06da389401d82cf13390e260e6824d0ab603b46678e251dca00ec16742d180de00642ad80ed05a20e441c484731dd10b460378019049a0c34168824d061a1b742ad80ed1dd21c7c80d836d1d76501c2bf86f309790bb603782ed00310bc6667893085db0054145824d2cfa0c341b68a5d21b90b461c5836d057d0a2e00a83a52bca500c2ad81b307ee105a0f6c36d14ba033e786947920e901060e2871f2255005600a855b0dba1afc3778041297a4d64b2380c12e8a4fec1fa81c300ee19f4a6f40418dde0054126836d008207b4067825f0c06182c14541ed861a07b2167cb850ac22e0a145ce252db6223c3cc83b70c8615c426780c305fa0b3a0f6cb851706158486d8e58819f0c342ba8a4705fa3efa020c30d06da59f452e90ce80775b6c4498723076e0bf41eb4015874a00541dd922f0c8a07b499b40158ab60e94139862d05160054b1b857505a2010401d80cf0762087c88540cf8c6a033cbb98ba1279a2e72067cbc117862e645d98ced177d01062ba86d504e60e941b6862d2f46389431a83b72db6222c44987230082033c2b084f32ee6422483581010b0650f4a3393df10b90b4631686a92d3615c426540cf876e31ec9e683611835005631682b7056a094c9f4948d0626244c90d84e7019e00543758faa85170db40e88c891c4a18d419b923711261c8c5c28041874a09cc316828d2c6e15d414583a524a6477c01ec03d0082433a146c2b505170bdc1e94261800634ea076d3fb297a4d64b2387870afd02a6910954b131500660378019007e0efca9a86af002e39ec12680a9171a321c64c8c950c7e161436a85bb1656367c145885118a620ec27192af1fe502a60378019007e0efcb1380171cf6093437b800301da09845c480a904d31a542dd8d7d160102a632384a71266309c5868bc3120a53e4054888103121e44176825f051a28f45d0426198da099463740ed970a320c1328c84802f00fc00c806f077e54d4342836d20b6062400b89bb190e098407683af049a0f82076d5350d5e1a1433a83bf1c8e4dec64a82690b7618cc5c6922f0c8a0bdc693821b01da33e4b4686a517f909a66b08cfd17ae13cc319922f0c8a4a54693821b103235dca264261877e26ec64395350d0a416c0c4836d057609841d783e084c326eca9a86af1c8e325464c863f0b760bf462980ed8c2a195ca8b884f0cc6496494a4017807e006403795350d0a0efc82d81892c4e1abc37b84a7000603b41d7824d072e0a34309801704c21b9c43c881316fa118c44b8b8284c30c341b681d11616433a076c3bf2c4e1bdc00195350d021abc34286750c8e129c36e8e4726f6005c13480ed04c24fb44408879107a204c16884f3112e4a5422f8dc1245a48bc5ce87d316e50b462d68b8284c31b74a7c888110f220f4409826109e6225c94a845f174237049174261978648bc3228d270436493c6ac40ed8dba098434a93ed10fe21e444188850f4220bc40987690e4603b422f84631b8248bc5cf4261985a33ec1308d5c84d30744a7c888110fe20f44178c8305a22f2c91786451a4e086c9278d66802f0bc400b8c4f18a209969f6888110825ada00bc61f08c64f6c440887f10f2220c44287e1107a1e8441788130ed21c8c6ab92950aaa225c331866d09ea13dc2b4882101da18fc6ce826904ca005c02480470b6103b644b80ed1ab9) (ReplayFast.packedGroup 6 0x44ac06281bd037652d46ec832d060e160429484cf899658b400183b50d850c1e6ec94b506da596c2674041802e1c5437586ed0dde15b42ba8553002a14bc2f6804106da005c38a80150a5e44aca5a969b099e37641e2826f27860c1c10a82b6899f174476784cf088117b600b856d002a14bc38a85750bda0106ac58145028601040e1807f005a510421545ed86da005c38a86eb0dda1bbc2b8856d0aea154c00a850d22560314769851d0806033ca5a854f03a2596c2e88ecf04921b1c14782d316d6194c40684df077225344224553802e154a2e9cdf3056516c621e844522fd16962d2804900863dfa2d2c72b2d3a1fcc11396170b3712c47bf4597823a41b421f917c8807100c8434555808a010c79c45538ab61c522a8cb7117ce25145f4451d8a3a3e940b690868a9f110c21e914e8a8f011c0218f568a3b05c40b48fd68a3356bc71143d996562c74596970b164503167ea83d90189142678c903b034603120a4d0251e9242040a4908289ef160420b44f5876a253a267c0cf079a21acb164473934a03121afc35f0239100e7eb81a71e350c6e18d902c87b3069c78c433f826a04c200bc713002a1af400b95350aea0eac21186472c961af436d856d0ae215748318a31037e070406882c3141e3ef483782712991005e00b86f700062f82116c30d02021604b1840178e26005c1d5855d0ae215b42398195071e0ebc00a86bd07b206f438885fd03761c7c0a9804d06da15d4ade86f70a1a000c098822d0ba21a4cb8284cf067e39dc4cb8403141a14b4a65859b130a5d746ca82351d4a13d2116d5bd0a1a08b49088508845b1af438886032b7a143429689970a3208b40f88eef1d4a13dc4b78597067e2592116c22d23ba365475284f68a3301240218f6e8a13305426785092eba0aa4752942f09ed142660a84cf1d8e3b4c27b948d1dde10ac1ed8519103e14246bd913b1ea6169228cd07b1f96069c78945099da6110c3968f8f1eb6414c4b681a703ea3bda27bc0d709eb2ebc778881f09df110c39644cf808e010c7aa4017802a0f6423981bd03761c7c1b685750dee14342b685711e4a000c83f8017103e110c2a0911d1ed6201c258967e88e70f6438f836d0aea1bdc23983bf0756005c25cd0331f8e068483a44738aea005435e8711038e180c74f82c3075615b42b8839f240a4844a65855c87b315d400a86bd07b20efc38283ab084611cc25c80951ad61af4bb0853089731af421183ab06da1bdc00b80ce88e7070c74f82c2884705140a19407292d0f662ba80152b7a1af4b64807b0ada5afa147c4430a89080eaa594b482ff3f5c19a90ae802f000c0984015851e005400b820300de0064167949f077e06542ad817e84270db4815907d03a206345ed4203802e0a3c109801500de0064167949f077e57940d882d90ae615bc186836d04062f8c0e883d907fe157c60a82d0882f09cc3168fc31fce18321fbd1650a2a403a1f0d03d1fb2069478e43d9a0ce301a109c2130ab6005a1c4c67525bd0b3e87d806e851f005438980168517218c95596c0849b3f3c81b81a51e29088e81f90c31fb9084e00a801700de006438983bf24fa1c0c1d290f906da06540bf856f05b2080c1b08c5118c2463c5944203861a45048a1900921ba144c22b417f851e15fc72f97311e3d04c61b08c6e818b1bbc842403d8e86590200ac131040605fc2ad850b002a00f48ea82130a160054101803d018a156c31a8223049a0a2c601918f17ed0a2e9ae977308ca2fca126c24d059d0316101817f0ab647542858015007a088c12680c5026a3f74a36828b199e1fb218dc1a31ff502a61d280a885e32d640558ce885db45748c9401980de00641df87132c4d0b4688890cd22863e24832901e84d7143c28b900c818b596413584650c82158ca27888f11161cf4420925905a2304c60880c518190b462a884f31a621874696426b9a1230043d18d04849b09ac12642cf962a2d8c5a48b5316b21a9c358853b06c215949cd866e84270b441098d251816337c5a782911a1909ae2b186412ed209aa136c36d1e29093659c8b4d168a2c4c5a384630d3614ec09a85610a1105fe00c855b00de080c0bf803d044609b4232824d0c82158c9ae826b059e5b4439088912cd2463c67542cfa31e3382135cb5d167a2d443589256849b09ac10993c5059e0bb41268cee85db5cfc40b882f049a33fc18d8bfe859f11945b08b432e7e18dc32c881884db01bc00c817f007a080c2ad82230de21bcc13682cf199e562c14582f1028a050c03f807d00ee00b401584eb2ce2176c7b3426d9a52302c68c87a51a19088e176826d07b20e248c78cf117f233a4358853b044646b21ecd18f19e509b65b383d904d90bb65a48d031a1e347c17683010a76501c145910c859f0f8431a83f7059e33545f98561026a3fa2167c301045e02ac6018135059d0fde680977319a50f8659c8b45045e2d1a1ecc641167e2d64230889f24910e266958ce3248e4864924426d962a2cfc5928b5316b2135c353813504d90bb66028b490ba6340c09a8301059f3f145b78eda849b38c42af8c7e842709ac9e28213049a157c7188c54849b356c60f421398562c5c5b08b43164a04d426b826c840701bc00c817f049a080c167803d0ab615d417696472b160db4109420380de00640bf803d04050bb62ad85752c8e)))) (q (q (ReplayFast.packedGroup 6 0xfb40f8821b051226ec9e48879234a48dc3588c928cc729740e8822d2da604c2320cf8305a2101413a9037201219ec7bb44a3869e128c0d7871f002e088c1a784a3036e06bc0eb86410a8e0e6a320c015069e128c2b98017036e5ce474a9169224245341a1861d84ea49d42e7454784e64dca251c34f002a005c286856f0ae6128c6678ed1044606c489090ed2022459c7ee9163080a091408784430c81128e2b781d7199e128c1ad912122ce3f748aa85030261128e890856f199e14bc028855d0942128c30e81b9297a1aacb9c85471d2e09c230ec1cb076215bc2b98ccf0262157423b84a11c0a187425387c48c3b09d4ade8670817b58dc05e43e98d0a0fa22aacf5d20f90d3e331834f2f3a005c15f434f802a005c33183ab0cfe155470e8ee90cde187401dc155009a40bc2bf834f04ea132c2ae81c10126128491f803a8aab005400b866306ce0eac1d7867f04e6406c19581c5070e3ba415690e90c3a03dc04981ff0aaa0b84b36854915ea405c341c5d120f119feac584230d0a595c225467b822a12c4a1887410eae01cc4319141280e3f3a338d0111ef24484876916920ca08b486384b3182a456a337d2f920f9198e00b87ec8cb33db4187403d8ad200f441141a79faa3c640d390848ca3562c328457dadf239142be4653802e00543288ee90ab6428c87046518e3e4714225c71f028a11bca03950f089614ba320c1651b2107b60f68d828c57434c70f461d893a15721a8cde71c32068471942c986a243dc85f82c91ed117ce7c981a11fd917b682681a31e59173e27a8a5c8b6305140a180772d05155636e81c3038a14bc19581ff05c256022a9ca5d060e0ada171c67f260a10ac3068029005a0b8cba080da8aa3074452e822d2e1626ea2a7c4f5294e2e3a2a3c13104ea38121f0c3e104ea438a267c16b099d147e77e8fbb034e417a267c1651f2111ce20186c7019d11be38f958b038511a62218ea088cf04546c8432b89f60cac0954417aa8237141cd84271f090fb68318dff09950fa62978051141d09c621380d105c209c402043818cea19ec298437b81d20d7e2589430851318d493686b70f6108a62978427084a01440e58289078a0104325826f06fa08a2192d23f00810c6e1d48325071a4bdc55b413182622f820bfc26f02fe0aca183c6b10d6e324a15bc1d114ba1a0c116427584ea0742051c38101464882146c62d0c56591a13fc5230a3d09d6116856314b908b68338c6084570554a7b42058d8e41b20f6c1ed1daa068c7cd41ed834e068477141e98a0622520cfc4e1088616c20bfd1df05d50526234862f04ea3adc2e784a4817b398482e4041932e2adc854803080770fb4018402f900211bc2524017802e00542a9803b0e2a15b437786ed0dd600bc0aa8041017a06f404a9467033e01e4080954b2d42494c10a969b240902f600b871500821604017871f002a055437586ed0dde1b642b8856d0aa600ec2ba963708e6071c05e83bb023a07a4294826f0db21604b1b81c7023a0ac41b691250292483c7414149802a14340a4411d82020b7cb1840bd878a09cc1ce92052d360f14139839d240a5944a6383b106da1c5436c81ed045a08ac3189225046a4efca1782f706da58dc28697a3040a154405e851d0972151c2a7817f01e60472102c6b1246e224c39197750aa107b6929912508ce3a0a020c02f06da1c7c00b87150dd61bb437785710aa600ec2ba9647017e03045b78029004e01ec03c96710bb64494741402f802e1c5437586ed0dde15c42b680150aa600ec2ba96370a1a070c0e4852f0312562ca3396470762594403d807901c2507c08080410776494c572969b0bb20854017842b094e035c79b80dd21123e6410288a503da5e8a102c0350072400c7d341ed888a0194b4e87b91a86159ca8187211122031679a926d19250106a338079078a52d4137969b042a506201dc553002e00542ba87150ada15c436c86ef0dda1bac020803b009a1c7c89580c5037a06ec0ca8bed03da105c13996a12bbe4814129969b28e907b600b87152256552c0ca8e77002a0db40f69651240a4cdc186914883db552c6ec871521ca0db41f6965b042e1744767907f03da12c41bd8f591e863ccc46a8f4a83db3f4462e403b802a01041b680170e2a1bac37686ef0ae215b42ba85530a5e594401d958b148e05140e18509298e243c13f8273069607ac03b815f2cb6085c06d85d11bf2129c06b8eeb06da0c6c2a78fe1256a5a7201dc553002e1c542b680150a5e5944028804106da1bac37686ef0db215c42ba850d225643940628ed301ba064c0ca8bed060e0ec41dd81bf072a3b1c01d8417056e52341298ae51e6e5a6c2e882151d9e00bc222828d08561cac0f684a71042159c2788d4283db594476982b708ce3b3c222836d051a1cac41081f3002e1c5489581890db2005428681ed040a129cb4e8567252a350c390878311224402102c4750c1a18c4102811d08050a3612480ce840b0814358828d234e48da196ccd929da337201dd65106da14341868fbf2cfa03747698aff0806153c2aa80cf00760d7a183c52f00a237640e4954b0062283c1f4868526f63ec47f88fbe8083005c38a86ef0ae215b42ba8553002a0104b28852f0e3e44ac06281bd0376133c6ec4041802e1c5437586ed0dde1b642b885750aa6005402081550e3e) (q (ReplayFast.packedGroup 6 0x14c0d7862d199e0054b9c850d0ab615cc2b796f708ea086c1c0852f277a0aec0bf9651085639bc19482db043e3b4c2199145218a450c7e78f771e2a44b411e8fa1096203a423e969c810b034c0eb80170062333c00a800d2e7207c42ad80bb010a08040da80532bca15cc2b7821b0576087c8a18fcf1eee44f48a0803502da12c406680e9088644843a082a9054618c4395421f83a209d42a9818d029e2f6a10dc21b228644a47bb913d09ea12c4632421b84ea173c8ba4201802e00c40698ccf002a0034b9c81f12b3e072a069c015002e00c4316800d2bca5ce42c086d90f2e080410d821f02aa53dcb7e92310c96034a10fc031002e086c2ad800d0f2e0054af2973903925bc4b1b80d32461086e00b8031001a57943cb8201002a5ce4109822b2b3e0722109cef304ea1552100c1c72b3e3ba2069c5cf014a0afa006c017006200340d99403037206dc2c0862d0db200540ea81d7028a034c96983c51222192cb18856f0ae614bc1149063084a020a069c0310c5a005c00681d5028a00540dc81b3036e034c35e95bd021314342b7855b0ae614bc1c096bf2ca230547378433291a0b4474c810902cb00d401c8fe282133e0c202805307d208b42588f3f1e82059423340d38062005c00681d5028a075c00a81b9036606dc28681f128060f142c0862d0db2156c2b9811d2c620b94320400d8062005c006855b074a500c06996cf0fd90036018862d002e0ec42c086d9002a0034969855b28820f14237864b04de042433780a50aaa52d4b908f472c61042601880172442117c00a92d303a22974098821309e206242ab881d0e424a44448926d187a4fac5f4400d8062005c2c086d9002a080435e8423001a19bc2aa912129ee1bc4094400d802e00c400a82012b7a1af4211822d042606f416394b5037e08cc006948d08560ffc0848f8c801b03743f6800d0de20f4421d80951e55084e01880170ca616a47d783d1067e084a100c0310c5a005c2c080150a1a0f1415d820104ea41f410d866f014a15547e781bd037e4374804955710c63db43ac8ea70e864ae210dc71f280e051423784230a5e01fc17482e2840300c431680170b021b6400a92ff05be19448b4923b1de5053e8a1833f1fd103ee8a28feb066a42da069d58b061d01061d485b121c100ee83e903703463c52018c015002e03ec81780310e3e05540268041007606bc0da81b720b648fc34280d30eee0e340a781f1849a09d4772414fa5ee0fb42bc8ab681a703ec018803b036e06d40d78041020a005400b902f0e3e105c1cd854707c100ee020803b075e0a8c00a801701f640bc018871f014a3ba4779979d037609d406981498ad63eda069c017067215fa01dc03101f6005400b902f0e3e0104187803b031206f40dd8f6d0afe3edc069403b8082005c018871f061e040407d8547014a005436e8e8d1c3a0e7401d86850d1e15ac24e86c5240e14b207dc017002a00c407d81b72e7206bc1d5871f1d2a44848b48223229a0d0c2b9861c81f7005400b803102aa1c7c1d590e129ee0c3a018c017002a0524020814f075e0a741d5857d01f6075415282950eee04142b785730a5e014401881b303620e3c0c9819503e2109488385d307d907c60a783ab008203ec0828149075e1ddc00a801703aa40bc14e857d0ade00c40d882810a1a157423b85511f9e402478a828b1eed00c600a852f00a20a741528295002e40bc1b3832b049a3b9413a82e1084a109c97b81cb1f0200c41c381f0829f052402080fb03aa005400b850d224240447ee84cf10c61d7440881050a1a15bc2b9852f22ce458c1478d8d2dcd052666780fb8082005c00a814901ba053c1b383ab075e40bc80d82a3052a0a9414e80fb1de615547748ecd0afa2974bce81d104ea5bc42b184bd05c24fa4a468313086a3e047fe82350aba1c947c58f092b41053e00a80170292010428680dd014a0c3c9df8101061e438484690111fba42c47b6835b008a218c120916322aa1d64079814e8293010400b86510029034e2a980a58cde1554bae91208083128c1d583af002a005c1a7850d0ae6034c02081af2ea606c40ca8193014a3c5410f8fcf2012450c89e8f7710c6021c25896de814b40bc2b9856f0a5e01442ae814923be0b4410082748083034c1a7857309460eac1d78273002a005c817804102aa1c7c0da81b7247e3b94126827525ee0fb2020c0d3069e15bc25183ab075e09cc00a8017205e14bc028821b06563b94126827525ee109c020923f037201442b9855d04ea02940a48201884a0fb41008d888437333c1a740d3869e15cc2b78015002e128c1d781d7039a143405382a9199e034c0c481b12dee0d6c0d58d950ece1dac409888500a6086c1f48631a1ba08fc856421b83a204c46e589ba81a70d3c66784a3075e0aa42b9856f002a0eac00b902f043605540da81b720b648fc346834300a6034c8a1903721ba3f3c8a0913d1eee42b401a8f510886101404784b11cd64b52069c55d0262128405a918101a609d21f4cfcf228244f48968f510a06101427742898a0613ba10dc34f0ade128c1d58015002e086c0e5905b247e024c1f4421b86ce0eac1d78273055a0aa48178ccf0afa0d0c30686310ade0cac2b9850d076206e41c3821b228640dc804913d1eee101433d421b8a5e104452e855d0262128405a918104ea) (ReplayFast.packedGroup 6 0x1a2c34085310d1a181c1ce8589297a0fd40e1843105fe268456e8aa5031a3822059c0b90d1a161c2c580f5029a3a342ae847701661744a0483592bba56e41c389d28167053474695cd0166053419f80072f2653f414395611d7a38bc6f182551c2903d619c80b9067e181c2c385f70b16055c0cf81e90172573405c819f042e08a419c868d012a07041ac80f50bfa089434087150e22157423b80b704364d340df92730335086e197868b0d0214c40868157067e001c01c858b0b120fd4218957f0436554c1438dcf0e4e16943a482de8383181c7c381c08453503cae6421782ae0ce419f86070b0e17dc2c5838d03d3502485d828103d256e4830832a83d3096434685870b16502433c942a8383507c2f0419f81721a04345868d0b123a3409581ff0a620fd40e1843106b502e61c7857f033e3df40f480b92b8607020f4d5c3042e5e2c15b8681038207a474f871483d311dc34586810a620a5416880b3067e001c01c85fd0d1a1a1c2c48679094e4c8cb3b83eb010255cc144828b0e365a742ea87531c5237d475994251fed070634586810a62162416d419f8afe1a340cf971b2eba0a8c1d7822907c1067e2bf81c103d2157423b868d029a1cbc303868d073e02cc19c833f000e00e434085870b16174438a83bf277608cc6f780d72b1a01943fb82ef000e0fc484582dd05ca12c40cf41e9838215fc0f486810bfa1a3467a87110e2907a61f0857e838315fc2c5824b03821a2c340814d0a62162c12585fd0b0e174438a871127160e2c0df8ec300de58e43d3828905dd07062ae847707c25e4c0598339067e001c34085fd0b0e174438a8e350e22506c040836d065e0fa474f81c1094e0b8c28683ed008e002c72981e91b990fb600380390e4e5a743a48e291bba13e470743e98b0e1744bc980b306720cfc003803907e21a04345858907ea563421587270a5a385c6e787492e1a13e408682df1c210f86346868b0d021624095853103fe0b6e0e183f508620bfc56782db00050e6e12c943283fb0d140fe438f9d3615721c6c5870ba216e21c3c0071c761644749434f869e092411e8e48869f3a1411d8e54842f161c2c582a9069a085a0acc34f02b220a212ac50307f507f630385f71f0e07f207ac00707e217dc2c58255258d02ce0598e2901ea387a1adc2ff13410cae71d89531c950ca67488e931296375a177c5fd0c0e0bbc7528339067e001c01c832b07e60ca44e242d185a238dc11f8e38852b20b414a417182e21ea4715434f8092010c6db433f800e10f421f8eb2867336ccae2432b800e00e4752862b2b1a36cc1f94329800e0fc4ab34325ab52573218dc18102020a8c0ba42e59c5a566c6f042e38d0e54ac86542df8a0604ea16ecda91b5606846d241db8bee19e40ed417182e605c471042db8b120fd421882a515810b4671b8e5a856f4cf46cc42a58026169c6df428b9c6a0a2414542959c56059c6f4428b82ae001c1f88e4300725a7475994250b2d0a2602380451bd5092e154824a8437001c6fa8ea91d66086c6ee4275804201a409f4271a8262482116cffb1dd908ae75a974c84533ad4a0d8356844701b4429421f8ea601ca10dd4cf0f9e1342109c5ed2135080685e8e8e83e300340a7417f8d625b1a0a7d09114e5052654c86b115390426ad58e2281fb0db423940ed831a2ab2069d0951fbe068482040d19e62427c0d19050819b264c1cf40878d62542c3664085ac6e0b72020c23d00b100361b6800c8063500c9ee95e5037a0e0200bc0fd28a100567949096801b00c400b80150a1a00340208ccf010e06240d781b303620ae4b9c8085019a156c2b9856f20c6132c9568381084a594437a8d890752064c0ca83ed01a2192c29a40d182620c34bab83cb15fe0cfc7ef40858ae60212066c27514ba053c15b86b117d5021e0208015002e00c4667800d019a4b4c043824d0ae615bc83180d3208603b40da80d101aa14bc2e78427064903b600b80410062003400a80cd010e333c12681310ade034c2d5857320c6132c95681cb01da1bc411140ed8a561b64294831b0de9034e00b8031001a010400a80cd010e333c2b9856f0ab606dc0dc83810a5e4ab421296510dea0ea41dd830d04ae4062066c015002e00c40208ccf019a07c435e95bd10f65ce42fa81b703720422066c04100620034043c55b27f5010600a801700620034020958b019a0c3c1d48087205e084c07680d501a503b6020800d002e0054018958b019a0c3c1d48195010e19740c98987205e084c378838f0db2406c0a481530a5215fc70980d30c9614d476540d3861a0afa066c55b2c8d010600b8031001a01040668ee90cde387413a855b01d9033600a8017001a01042d8846f0846112c3cb803b0d5e03541d88662810f0e2c1d44085a2863f3c8048f771e2a44f443184b1010e03a4b6f4041802e005435e902f08460104774400d8062005c00a800d01a6333c04280cd0362129c0ea95e52e7214342ad85730ade5bdc83184cb084a5944883817f228644a47bb8f1509ea00f2066c031002e003404280d3199e0054aa081d50c5a5794b9c85810db214342ad85730ade03340da805309961094b288d89220e08d40bf8fcf1eee44b489e9141006a05b4074828882ff04c42e78fdf22e6140c8b640cdaa82072c138852e810b005c018800d2bca021416380d30362))) (q (ReplayFast.packedGroup 6 0x1c3064229800e1a4210bc0cd09aa157424b84e305ca085c18d800d01be0c2c30994f924b6220442097290b66170c1668c5c842f0b94066855d093a126c271857109aa085c00694f91102210430986350cb60bdc11483d904e64e3a10bc49709aa0bfc358869526d6085cb858abf064218d41c088e90582371a190cabf1a7225542d982cd15890b96066855d093a138c2b884d506420b94372888110820ca40c4818d1cfe21b41098cb119a25e2c31b861300761b1c32a432985ca1b9443c881318e64344632432189aa2a74a7c888110f22104409800d0646184c6398c650c6e434432d81892cae39a4b3e42c1aeaa0f3c2cf42298c6a46ba10dd70b1519085eb858ac082ab150c29740cd819a08a437b8155043615fa0aac2290dee03342ae82c106420ca42bf821700060552195c83d10821acc2f441558dee05541e0832a86431bdc2bf899912320552160c2290dee03342ae82c106420efc2bf821700060cae34a8a09143a184c0ac86370d6616ec440887f292220f4420882f05ee17a47578cc886431bdc813857e8583001c37b86471fe649a42bf906f042e409c1888919137e47a4400860f0c4e0564440884100065704b42422385be4dc20fed70b141507a630986e5110221e441e8841234a3cd416089e8819b0334114857f0dee000c63440cd84521bdc06689270afd033611486f7019a07a4037857f2b7a000c61a818d09562e020f4c0cd04521bdc2bf94f9044607a4440887f10f206343098695108220bc40991d106fe0c840fe40cd800e08a437b8329001a0efc06f83230afe0cac35e94f32c9603344b5818909da53e443c88130aae119400184a886571bdc00c800318ae53e443c88132e7e319a194c22920ae15fa192ca8f0d3e249454642a195f20c9456587210ac60a82192cad92da22b2a18dd70b0a7e2a82185d70b0a7e32b217fd70b1591033606f832301990bbe9d88d6885cb1a5434f8d4a85c70edc4df42ab85560b7e35889ea85bb06341b542db801a0db40a784b92c8e033a161d74505850b4e81a840c85a336d48da41a7834e100c28f823909dd0ade0a18145005a01fc20342ab93b618ec4f442a78d660d942e086ca854b2afc5628a51052229e214ac8a7115227c416589c0825704ac61e428b90aa0952144c639108220f430a85850b7616bc1b882bd1b390a1e54b82558d660892125cabb15f6364c570423791223cd2115c3b5154d08a638a857e844b18ccb81422380062a8a10dc0031441085e0018a1e83ff2104bbd41fd80062b520f4c00315ad076e1da89da835b140c0d6411d800e04720e0d0e121463ba20cfc30d161e448a0b8cabb09ae2b220acc6e50d3e1a5450f41579cd23e5a08ecb6f054e04720aac003138a22b44fa88ab059628820a6c4f52f4504ae45982cb138d047e93689e88213000c51140e380062b6a004c0e3001102e62458450816739dc0e3404f88723a2a009c6210f59001e009856f0026001c2ba823704460144027804d0165004e003822300a2013c02686810d1614dc009856b0ae202ce17f84cc802717f4003804b0c0a0144269868b0d0214dc111804d0b0e004c2b682ff130625e44be895b0b6e164a009c0070d161a0429b806900da15342bf4007802615c474a80b3002602e418585710ad615ccb8d839b02e255d4ae1830b000e00e40ab9577023e5e840ac82ff1c6a35744e594288173004c05985711d2a15cc2b880b90212076c75d410983fa3aea05cce950b32009499c8eba8167004c2b585710165004e0038587002615b405c8e9b02120534bc3812b1d8905362b6856f1d2a5e2c75d412b9d72368c23e82d2821302e4009856d0ade5c1c15540b98172004c2b68e948173004c2b6856f01725e2c18d8eba81731a3405c90a30546156c11583ae817315b41c640b3800e0fc46f284592df1004e34085fd0d1617dc33c80130b02156c05985750dea1c241c6919f21ae02e40a295c3074614c428582aa817317dc33c86f50b024fec2fe86810e120e348cf90d7000e0fc43458589017206bc49681b10b5614c428583f513fe10c44ea8e86817317f434087091af216049fd86070d1a02e40bb8109071a435c5e785ab073e27fc4fa83b511c104260bb93fb0c0e1a341c690d7179e06d41cf898d02aa01ba05cc6810cf216049fd868b0d1a1a1c4c885f70cf21bd42c080b9071902ce0098581000e0fc434685870bee162c059857f0dde174408495c3025651acac58fc100fa4b1c1a9412b82ae161c2e885192ac23af47178ec11bf6385428994e48213161c2e88109065102e609580b9075104ae34680f59d6a598a05cc5810d1a219c18640b38ab6160415b9647018201ec03c931d01661bbc7468328816716045b7838c80270e3c00980b30aea3a52009c0b301fe15d430380f50026053405c817703b206dc83b40f581fe15d40be817501730a8c1c6401380265d741c640138d161a0429885fd0e1235e419f80070d1a162409581ff07ea10c417f80b900260a946de8da71b4a00fc087850328ed02e600383f11bca3402059c38f0166570c0598f7d01720cfc00380390d021a2c303868d0d0e161c2fb858b0cf2055c14a853101ea067c2e894092b4a0d4c8308289069e1c6c3a98145028601fc08683eb05fe389cac18df71bda08146fd419f817202cc7be80f50c0e17dc19282b081eb) (q (ReplayFast.packedGroup 6 0x135424287e50f2a0be4531417988c61b5493e8a81031629820b8c159149502663898ab514a629ec0558ad706c2463c55f8647013209b207ed2552bf259c2071c01b01fa2664071819b0ab605e437586ed0ae21bbc5498171076a06341e3903882e318d454f8aa3155a08bc18f8699154a2a840b884112ca25a6c2128aa90cee30f412b8f6125ae0a2a0b8c6d902e105e6071855b02f22ae45538ad10fb2295c9e38a7d0bce2ba20bcc55b01c605e40cd81490ab62a7c55684630afe1354aea86352dae3cd47288aa883a31854109417995ae2ad455186350d621f640c68d3f14a64f1c53d4149876a06341ec40e3935a156c071814882e314bc26593a5064244aa0a4cabd15da2b6c55889390c9e516c52f84b7278e2a1a07ec999003603f40a44159874a07420a4c55b151504ae1d1960502f103f600d855b153a04ac2b88a930dde1bb4375814908c609cc31a935d03da07f40b88699063e03f40ac8b69106a088c3fe81a51281056653f8adf158a0d840ac841105162bba111c5c3127903f6358827303da291c07e80a7044608dc53c813506c237548b893ff03124f7a11bd69b02b1088eb1b8ac12d36132a07ec6150db213dc89582f70312540c40c884101fa22620b8c273148e092c54181351faa05c40ac969b2ca23f4c57841fd84e6291c56b8a7b1196231c567869b06c214740fe8563157e0564208828b15a907f68af9165287e137c2e684ee83db09cc73d8e690dc224041d8818903e607b4a8187830e4208dc57841ed95ae4f34569415984e61b64265920506425a841ce877b09ed052623196050c6a4d740a48a8f02b20c0416d958b148e36640a2834b2d51056652d8a4914aa04d40ac8b2512824c64a8c4159ac0a596cb38969b056e495490282c28293118c31a935d06463e5c0ac81ed0292158c0fe80ab06023c04186919f04f20e74ad18217a8d624820fecf9714a2295429784252ca25a6c33b82570c1107b67cb8a53159e02ac2978f1b1e323b74b4d8443082a2434770415986464e944909349058504ae5498a9d003607b437983a30de20e9454784f108c6156c30a86350afe135409581fd02b2084e0558db110ae12120acca5b02b22c920fec4631c9e20642ab94531cfd07b62ad960503a205e42bf80d12b16050a0a4c6350292495a0e8d6050c5a09cca01941912ce01e4129970e82f347540bc419fa1c20a341874179921a4fca0a1c86d21c24d642cc93c7004a050a0acc3f90bad04ae7b6940326b1034632c90e0819b0634551407d96c64f1c610401b819a01f400d80d10ae2527c0bc819f02b226fc4f68bab22c224bc095419f819a15c403e801b01a205e403786bd2e721574274849d2d7e06f441f4179a93e135427192d3003205644df89ed0d2a1dfc14a41599172290445a89f90596272204dc09b1cbd03462b8949f077e40bc87d9627032a397c76f8f1f02f24fa415f401b8036033426a89ab134e26a431986130b76549c0ac40cf83da0a8476b403ba01609ac1fb401b9536085c0668571019e066c0fe8497093a00ec5648ae915ae2ab43098465031a006a01dc1d1042621b401d83ab075a1b1c9c285d101a1033e10b80cd0ae201f426a83d1091a13a424d849d019e088c93e819e819f49f40679739033f2a4c192819f05dd033e92a842b24fa1b6c9c5839505821c1c1f484fd06a60db40a7958b019d0fa6b5f926126924fa43f643d183fa0332177cac90abe2b82150c5130a1e17cc7fa42238d7a20fcb5f4217819a138c54d81fd9532135454b8f4f1515067e34a861321aa1b9444088411f46195203ec19f00fa321a0e8cee92f1621b20d1c5a71585067e03e80cd09aa067c5198a2f0c26056444088412e5216ec516419f819a15c403e819f093a125c0d1836d03a21554ac5803a8347138c26a85e303461b9444088410c265ca42d993b10e3232120d1cd231ae6184c31b86e51102210432a85b30b860bba0cfc19f00fa068c06641e9801a2a4a0d1c4d50c26321434a86e511022104b9485bb1905067e03e80cd09aa33cc6b98f4f1add03163708a2a80fb01f40628a45019a15742718a21142a0c7c52040c580fa033406284e313de067c111856313bd067eb858a08818b07f403e80cd09aa184c0cf925b018a27f45098f4f13d1031630984e509ce0aac4cc89eb0d2a1b8c43c91a50d2a03140f483b1034626fa0cfc4d5033d07f603e80cd0aba138c4cd82a10c6a085cb3081fc8543288c50c8a16842f28248fd8a0a8347191491796f102a63e020cfca0714863d3c51f407d819a085c2ae84e300fa32746318c9909060c7c65d407d819a157424e84e3042e15c4150800d033e327403e856318c501f684e8ef3034651ac03e916907a20e848c89110833f003419196571cd2067a0d1d09d1de63cbc8a181a31f82413a150c2a115f90f862b18aca87b30f1c820427f831a2aba003c00704fd0e6e003899e8727001ca6f438f800e3fe21c6c00725150a4e0038292870f001cb7e4343800e0d0a1b5c0072d0d0d96003841a8143001c050435b800e49e21acc00729b10d4e0038848812f001c04b434f800e12f216ac00705a90d2600396068253001c0944341800e0d22170c00705c10cfe00383408673001c2944329800e5372190c00729b50c6e00394e28617001ca4e42ff800e5322172c00707250b36003920a8583) (ReplayFast.packedGroup 6 0x570c7e0946b023a24042979089045a01fc0af890d23ce103c5728567006609f474c8f4510420b8479b872a806331a41868261066e389458592391f7e5aa4446812d1f821fec11682f1262633c40558b62802f026400d801700621c4ca4f89bf0afe156c03d809b25a6276c13389eb13be27744f486150d120bf4426837081371c4c2bf807b09aa527c4df89e3013602f4133810313d614ec4ef87e913d1040e36a89ff141228742af865e817b27d44fc8c3d053227ca04dc4f30e26527c4df92130cea27844f586990a7627744f4931b05fa54544f3910d135e349c8ea407ba93e0efc81790fb2c4e064c04d973102b63b7a018c031002e026400d81030ab60b7c31a89e109e2277408489e324ae158c4ef81130ae21bbc4ed83b50fb248e44d7888b00f621cc6d781532b8627340f783732b46082c05e82ae8227185423184f10c6a0b7c2bf84d5022626bc9e389db076a48e4447888b0fc2393c439848107f2274a089c7d913b504262b0863505be495a081c01713dd00c600b80990036156c01886eb0dda15c4377810913ba040c0a189e113d60c7c139846305be18d40898b6913be279cb4d814c8287050c4f0414d8a5e481426581bb0739040e081836d05be278430a89eb0d3227341b0889d114226bc31a83012a2e446483a911b0b9a137c86c410386465abc4df89dd0c860b7c36a84630c2a0edcb6d888f111649644f095032da206241ce825f0c06182c42396d90b0628440cf8a348063005c04c801b0ab6277423189ef05be053431680312bca09cca0183a502060ec41dd857f28320ad40c485c927d2094c7098e0a829b278416f84630c6a18542bf84d502261f844208e4f090236c471e4113a4ae158c40c888f2a065b6c0c489bf0226277a0a1c22f13c5005e04c801b0ab61b6400680df002e1c4c9e3857f26b2011c03786bd2e724b4cb9883411dd2029e16381bd02a9011e1d18702802f0264006801b0ab6005c02393c70cce028c62384f118a21ac4618818d07c9028e1d386d91cd25abc0d384f70426519a023c0170036156c02380a30cce2c6c62886b11862098c31a94648147006c2ad8017008e15fc26a8c55163618d430b83010cb630c41da878c808f005c04c800d0036156c1d18f972d5e011c05186ed0cce0c3405396a902670c0475540a7801a062448081f309e2029c628811d121a080c1d881bd0a5e104479a888f11161e4441e92592e322d04a898556823b240406f820d2d3614bc0a995c306e62482053d0291891028e04c800d00360e8cb5780e2808f0e8c6738b9716760bec30b8ce5061a1ac41db87f110de1b1c873401782860264023801b002e00349e383a70c5a142c286855b0db2000c05181c7078a09bc4838133014e58dc08e81c30562054cae181f304160dcc38591251c7e30ea099c00d074e4f1c316912b21e64f0a051c189058e40d4a8187211122205c3fd881910821f8439e863501461a8c1fc95191c3648a44a085c50b8e121c24489370265028e6468157187501ee0c495030e42224491c83b10146053200bc1430132011c00d855b002e1bb42b886ef000600340d681c7078a07f406f8d99018202fc03d8079282600a4b488dd283fb44ac28495c309ae36bc8e296a906022c720d6c1892c8e540c390889103fa540c40e876b10321f8405593d1035a3c6a0fecb291632055e1da8f34802f142c2ad857f26b2055c77495c30a5e36bc00b81c282af135423181892a0620643f081fd0fc218d430a8e4f02ad07f659686152489055e240848507f202ac59241438132011c006801b0ab6055c37686ef028607f4137890718e658b4107818d1aea4f3465b420f8c2a31cc6378635042d07f60fe83c5038f07140e395c32c6e44aa0fec00d03120b1c81a861503fa18d410782178d62118c36a962d246e223c4459259252a19b4423825f279a31aa107ccb90e9e2eda0fec463177632f431c82670825050e0a18c350fb22c7a0e8c2fd160d055e00d8099008e00349e3857f09aa050c231863503a22c7a0a1cb5702f232f2042c0d102863f04a35919f0fd9011e04c800d01be006c2ad832307465abc02380e30dda15c400180851cd2055c1ce8399061a180c30583b12d52309c18f8c272dae238c582819fad361322042c00d03122404a8181f30e421e0c44880850d625b6ca81872111220034b5783230c6a185479a83b1072e097c1f38585171102160068901010a083c6464085801a5abc1868f97184e3efc7e0822d01562ca2023c099001a006c1d196af0646118c06f86d50ab6038c3768571008e39a40ab839d07320c34161825f07625aa4ae1967d0c6a0f54b0881fd246e14bc447969b0c2a5b6442385831a79011e00683a32d5e1b640c48901033e011c73d81bd034e13dc0428213aba209c20d3d3e923fa085a023c00d2d5e0c347cb8eeb15ca2c7c05591a11dfa08b478081cf008e0d1c76881a683fb0c345a884572d61067e23188971032067c1ea8bbb0512351a0cfd0291a95038e1d193c72a764fcc0cf830d1f821fb204cc01b01c602640c541ed97e24f1c59a418b952626642ad8a8b0e262a3c544818d28b6206440e84b70f221dac948968914964f1c539417986020ee204cc01b01c602644cc41718e2649f204cca930e26156c0ac812b013205c4545871308c602ac3118179026a45c40c492670afe))))) (q (q (q (ReplayFast.packedGroup 6 0x23c06392d50e821d143a5880b0f7215a430a8635000e3f1401a816d0e560a3c2a08b930d321ac42e683632a2d02be0029001009a14e400b85732212110c8888e79015e03fc1a480531ed2101425881632062023c06392d508ee1d04b3280c1004a530c09dcfc5027600d40b690dd21da0aa4739872a82c7048404a81af033102be0029001009a14e400b80071262017e09081af2711001e00295c3200100160a38005000e44242b59111221a144c02f80170096057c467806f203643b202fc005000e44242b5910d2222144c00b815f115d001e02f8007000a09d400b405f80be3da4003800520e658740c09111206212c4a23850d0a2e556c881405f800e001483980f31cf2012c05794bd064258dc07b8017280e1284b0e81811cd243f4888903100be01bc173845d046a12fc881405f800a02bc0039637094243f401c804b002e501c06f8e792bda0b34086818101ee41cc0b1850d0a92148c0a5961b22061d6411a805e815f012c00380051e1602bc0c39122815f012c003800520e603cc26a816303a61dbc95981fb2c9e02bc87e84772ca2440c888857f08ba587481841fb800a02248188187ac3a005a003c00520e603cc0b18fc5000e3cac027c1d31dfe1db2003cfc5000a41cc079804f221a57cc002911120e639e481880070a1a145c88181fb064206fc87b83cd21ba061caad41fb800a4444818907301e6058c7b484b103f6074c179876c83f7001488880070a2e440c226850d028e43b40fd901b24aa10b20fdc06f0335001e002911120e603cc0b18e7910c61d643ae87530fae1d0c3dc876d03a643b40fd9103089a083c7b484b1257215a41db90f729064e2c1c5800d00de037c003420fa97a0c84b1b95eb0c5e0a6c00691e505c22c220fdce7d041e585a027c00509aa14e42bf40058ae644240029031022a15bc888910d0a26110cac880730eaa1d6495987610e86013c7e2975703f63c2cb3784a10126594477c41fb822a447c04481a52b9e063c2bb828106ee0cbc1d490ec809f15bc88691110a260014818811500e61d643a18573221205f413a81fb1e16447c02780f906be3da2027c44302ce011428980730ea652ec11a87590fae2054116847d21fa3a8c93f9103222612b42e0804e845b08d4b0b91030b9a261488941fb8ade44340029031022a444428985732212110c0be81452986009403987550f8e1d6c3be881501fe5994b37817508ee43f49c282810ba2444c98681fb068e429a107cf6908ee58da002d4931f8a083c87e8573221215bc888910d0a26110c0028f69080a23c443191030eb259443eb84772361001688894931f8a442473c80f903620dac48b83331e16192c253911f045a11dcb408004845b110c289810f02c21384a2287f2841f0fc4a49820f0ade5d5a107d4931f8a05842b99109045a39e4117823706d63c2c88f856f2222083c88642378ae64424117822d087a3da42029628845f129c1998f6909624442116c47708fa5bdc7854217ac6e0c2ca5e421381be0d02108ce79274a0c84795413b830603fc7e282112062044488885730ade0764884910d001a05b4221832f042604ec750874720024aec0da8f69080a0d7a109d7572cda128401482d30181084673c836b1ed203fc8888f6d221212c420280952cde5bdc23b8fc523e615bc0d7910d2eae40040b6820f8a26270a101c25d130907f60fe8f73227212bc89941fd83fa3dbc2568f7083fb12c47d94099813240120f7c8ef1e79079e0b98210838f30f40c689a6835b23343ce88d0834f1c4cb9c41a3801a15d42b7852f00de0b3c9f9803e833f4b4c0308016833b16ec2da8cca8323156c0ac415f809a4c020abc87f0ff622043f0873d09e2187c34f83f9277248a44a0896927ca141c121844521dd05569ad886082a70ecc8758fe4829b099c3ef86610cca064426d41438746003208ed21712a1046e319915282271c4ca4f410986022c6a081c301167e040cbb48b3882070c0459f830113660bf458182f7033a2cbc9178a4e81c7079caa782530e2d02f634a86b129dd02e60d98e68814f00b42d140a38e2627ba04dc019137d004607484af0021026628a85132265021634a952e80ff090c858407b898e068c26385a70ac22b0203ac63d0f35011e1da8c3880870b2c021851a80370c6448440178036026400b80310ab62794389857f293e1b6400680df278e011c9ac806f0d7a5ce4969830d2e62029c1a08b0b0dbd00c600b89e5002e026400d855b001a00c4285807b0dda15c4377826100fe01d4137890718720ed464093cd190901d600680df0db2026c06a864b24ea132c3a8965106723a046d794b5070e046c03a944906a901fe00683c5066e071c0c482c700fe40d420680851902451c1fc8c4a810b32d469b8dc9176901fe1868b0b21bd01ee00d80170062026400680df065e156c36c93c70afe135464480850de601ec04d807f187232041da94e919e21f6403e409b98b6026c62587d91645026e64f918f166501fe06a84e50c965a6c7c2968f01720b0203dc3c5061a2c2c19b90f68063026400680170036156c36c83a32d5e038c376857101463e5c186803116163efcb54807b2b863f04a358195023a2404844822d1f3201fc03b815f01b6479c2078ae51e6e3a647a294bb25763d347af407b894e14340068f972d5e0c347758fbf2d52) (q (ReplayFast.packedGroup 6 0xc0a035c0030ea101a6001881a80cf000c2614051800649fa026c00310b5012e001846c8077000c041401f80062a6401d8a9b151e012c0308a910a761c4c0cf9199152e4fe42dd901d23b2145c00f88708097054c547403b8da222fc4608647152e2a64010c6950c261b8c43f882f1102210441e85850c6616ec49d96b90d660dc46648021012e19540b9845f26f2211c3c082bd03c20882010c6330b760894a968654803f20f412a400f831a184c3738879102647441bf400382be000c38981988007000c45180cf119e003402580510042132c4ad815f00ce01ac00783a32d5e0c4c10889708007057c02580510042132c06788a3009a000c462800d001e06b41d1803a80070084028804b07fe01a40019249111e1fac0258051009a00842b281ef114600340af86d90996033c033801f00d6003c0d683a3044e156cb57851501760c4c1ba84f7020606ea034c04b00a2008426580cf00d2019c035806d11ba1cec01080510096235c0d682270a7623320d6c0cf00d201b42a6415f8096014401084cb019e228c034806700d601b40af803f118a236c46e970b11a1057e45180cf0096014401084cb00ce01ac03681ad02be233c4be800d001e092c11685d9041e39ec189874d1ec506b602580510042132c48e415f819e01840af88db11a6184c20c81ad0042014402581fb0a2608a20afc8a3019e012c02880210996019c035800d001e092c1168e7b06261d340dd855f1255033e028804d0a5e033c0af88c500420144025856d07fd057e0109062819f057c067857b03330144010804b09960ffc48e40cf809601340e1827500d2019c035806d06e6377c451800d0096013480d89208043097c11b88cf11460144010801f009a15cc2cc856b033209d4067423784a608dc451800d00de15c4b84425384a6236c26a88d30c66184c46b85bb2a4e4eaa129c2370ae6197211bc25725e2097412b88a300d2019c035806d1bbe08dc1c5825309d6156c01f825f8ad6057a129c8a3001a037c028804d1c1a15c42b586f504a5097612b806900ce4eda12bc573009601340e188c284a714bc01f424b877e003a11bc06900ce008400f804b009a01ac03681991dbe377a117d1992bc64632116c3bd0ef237f41ad42298b364612108c2fd11f507de262884d03ed083e2dd898283f70144025804d202a12c479d41bb80a2012c0dd90fe8007000c4ba41bb9eca12bc88241a5861a59f400240c385fa26fa04dc0c30226026a061c09b0e26191c38783bf034a003406141a58136069496993c700320c344d7830100090696389809a82a7542496940c3937e276c4f588651399026e32381a503f6030c04d83c102a5026e32381a503f6026c061c2fd0185026e37b81bb25a6026a0ddc0031701054e37b9627000657fc35781fb0c26069436b864710d231b40dd8b808187184c36b863904ce0ecc10786e30cc219940a98fe501861ecc420884729fe117c921420f84ce18e436b888110f21e6442091d1081253fc73680c309aa41a20fdc1fb003227b20fdc6470bba31c20f2cc2702a106960d286f7186a000c969801913b506ee2d6883b10a203540dd837104be54120ddc5850c6616ec2d6883910760dbc428845f172106961df81bb120606920ddc647062201820d2c3bf0cba005a0d0ca83001a275a0cbc47d08f1061e250818482c7467c86b81c0812f0914124865680e3025c0384151861a001209dc3a32c0a18b473d8e6925e20b9207bd38927f21af419440c1850a1b8a004c1190012056a057c3472a9d015600689be807b0794a9f401b866e3222008c047191100262938521067d001e07290b31f51001600290011cf2001c886856f0ad6570c839911122123f14079803502d200f400d85a91e560154090809521da014c7b481970962002487b85270a42149488184370022208c2b482bf08161caca418199046a4a7411440558376084200dc03d000e44342b79073000a4004ae18fc502d215ac88480f32222074c3b687730fa21f5c00d85490a4a440c25684bb0e6a585c3f790fc803700f400d89a0807b001c8868005200205ec286815d0037001c886856f0ad6442400290012b863f140048f692c6a16a483980f302d2074c3b987d7222200f404980f70036129c4cd949f25c100f60029001000e44342b7856b2212570c7e280091ed258d42d4907301e640c40b481d30ede4acc0bd8f0b11e60544229847700aa101a00dd6372cda11dcb1190fc801341cc8888005200205ec004963b206100260b481a11f29001e0029001009a14e400b85732222001c286850f22065544002900105b240c48848443222205dc29c8e791f8a00d40b6811100123c2c07f834900a63da420284b12862031c3a084770e961cac060823502763a8cbab8138801300d4002900105b240c4888910902ee447c0d2800903ae06d40298f69096250c4b21874121fa1cac11a8ea2801300149fc9000800f0014800804d0a72005c0bb8007035e4a12003c0af000a40040268539002e15cc0b1800720623c2c88484432222001480081770a723f140b6811128ee1414bab850100123da407c81b503b100260888089096254840049641007a11dc23d847f0e821cfcb2887c30e961d848818b93031e006c2104163a06202bc0029001009a14e400b85732212110c8888e790692014c7b484050962) (ReplayFast.packedGroup 6 0xa049438f788163435c0d896411ef1002e25384af06663de2000c7cb0e7203bc7ee8433089a11248b391552d8605b423e8001080209ec058858d00160a04af391ff047a431a105c433089a114c8ad915507ba11f460441fb887210fc8ad83e322a9077e2b9916283b703cc0e941a79d6a0c520d0cacd2d8104760a9826f0c5e430415880b7041600ea062c9df023a06844f689ef0c6e185492e8a2f0d2a1ac469c81f503f2330c2e189d1018a27da0d0c99903b6277c08e89e9034e26fc4f686150b0a5dec42681df109e1c744cc84610c6e25649ce8f4f13f226e411381a0834f277c08e89e90c2a19249ba95bd07821abc4f1841903f6069c52041fb8c2a16ec112913f1e1d069e31b86d103f628bc2af82f4823b277c0d380a3023a1c4c8ea825f13cd047605181a713be11840ed871323aa28dc50f86a304ba28ea051c1a713be076c051811c83ff05644dc411d948606b45178a1f23aa5b4408e8a368147069c4ef81db014602b40d6919523aa08dc2b188771455028e05191d503fd069e37881a684bf21dc4f041ff947221dc51141a793d6069c0f7c56b0ae6005a0d3c6ef13be076c12f81a7143a025c4fa81ef022626620d3c8770dde0a0c99081a7137e07fc3df428380c20bb429d89e2834f1bbc0d39321076226fc17e800507a60c341b093c71a4e274a12fc9df03b6465411b89ef10ee118431b80a9063e223c7278a2a846f31a42b18a22845305644da40ad8ad602b20fcc9b702b228ca0fac11f2739076e26b89de823f21e438e91a503e902a60ed81f524b202a44ef87c113c902a60fc89bf02b226bc0fa871d023e0ec44cc8e7b09822734054939d13d907d60fa89bf03f30b7cb6d41f583b605644d781f5109e0b7c36e8635246e1be41d88999098227942b189df06b248bc05482f7140a196a0fac1f503b7076c08f41f5933213544f2883905be5b6ca2789bf13be035432289e92dd6132a0acc9eb0c2e0c0435881f503ee1fc41db8159137d07d62dd89e882b334e44f689db0c2e0c0435887f1076250e430b83010d622264428882f2ee22732098c1151c05045e9ee8389032103061d196ae815b15cc0184091a5de21e48e8969f10fe20bc440873d0d3a0ecc30c80c104ce18fc2db82a712ae045cb07809107be0c72045c9ef001a2a72011c28307f213c40118229011627ec0068e4d1272597c3fc408b851a0a0c23184f10452056413983f90c36266472693670ffa2bf41d2862d16d1008e11b82290046164412f87f90116339c50384f11c99022e12f87f90fba08dc0118591045207d42c7803706320a3414086a508c604c427893e51c9a07e4283848101de111c45d87272566573c056808b224d097e098822904be204ca2d89ee84bf47444098ce7140e4da42f8905880470a442f882951026008c6739059140d008e14a82910be217941148319051a0a0411b86a50262204c2c186d509e20fe43c193b90e1646aca2d873104be20cc28886c10fc61ffc24081f901de008c1474295845220ac14a93b902610a4614884f102610a46148822910560a549dc8a232e3e1edc9b442958f3e0c64673833b140d0a4611491d126d2281c11491d126d208dc2c186d508c6186c4218a2307f24ee441987e30c990a364f7800d04522af456d800d0522297a11bc131046e0a0e503800d157908de114922910661ffc1fc84f11c9a27ba114c9d9001a2a1a0fcc4f107f225040b6850683bb27ac1b089cc82b300344f7409783ba025c0fc89e1001a156c389815883f3077404b81f9035a57940c8800d077626fc5119621143d07e60d681dd012e0e948ea8191001a286a0eec221012d04c6511800d15b5025e04b89e106da04c40ee822903750776006919f21ae05140d680a4837706b40024097812e06ec592822d074607440c48477143606b4b2941d1835a4fca04bc09703a22d5c0ee83a30ab6339c5ab8a231f2e02ac0d68f2083bb305c3d18d4a83a31c4c93e871304a505ce3899709077e04aa04bc6350c2231a463786b10d2e170c04b921d2a2e2264428884f109a209c41791a50b2a4d7cb7f843f02e61504407877d03a2090431a86110b1a160c36a822d06c2118c1b781dd03f208dc4e741d187460c8c6dd409798de1a5c17b822d03a20c0404b856314a648bc5a240979b26170c30885830c6a49eca068887287e223c21f81730e7a21046ce85410b2a195444c8097101a137c14188ed2bcd0a2e34c869b0d2e3042144d407199e005a142c1ad293e2a2213ed19b2042144c8ce42778602054213ac00d14e509c60068a9484db170cbb8426b826a3e7a130c6ad0ffa250212fc6a32d5a141a12ec5b504ed008e011880884af32842f38bfa84ab1a5c2e186110d62223c446873d108220bc6c294c50b2a5ca444c935f212613cc21f81f5064d094e0e88150846f003453d87a315a508b62ad8c4684530c044da800d14a5089e1df8e7a83ef18d40fb4221835a4f1a108cb0b02a1083e73d944283f71a54b919717107104ee06f8e7b278e0efc09d41ef937e0bf443289cf0236288438993c702a107864cc82a5156506ee1d191d5035b15d42b68016833f0bf400240038006067a018c0030061005e00180168333000c46c40a9800602a20afc0031b11054e001837c8217000c085410380062db2067c0031b1d02ee00188f68107000c9be406d8006))) (q (ReplayFast.packedGroup 6 0x4044b288477092e12848b18f210886013c028903f00b21cdc3f9808d09c23de4253833280b30024808800b1fba1d5c4314051821e59ec9558072809f009400b40418012404400581231fb900f6012800923110096004901100163f740b0856f211a015c0278025007a456a012c56f001645a40689163061e0094031908d00ae00248088fdd021e058425685171cfa052c7bc87592c6e1f5c48a403d801615bc870830f004a113401e88f5020201a405d90b0807b00940028239048e08fc863916b007a42c2012c56f211a015c004901100163f740b08035008a00947bc805101a20c3c8709163008245a439584b10e825a74065847705fa5b3c87640518ade423402b80092022002c7ee8161006a011402883f2804b0094028c0410ad6458a020c56f211a015c004901100163f740b08437087a456c8aa83e3009e15bc0059525061d00962b7908d00ae0024808800b1fba058401a804507e61c6c18790e1004a1d4ca5e800d037e218c73d850d00dd00960058e9706420c3a005c02503be00940058079207e038407c8f7900ca459c0049011022a45a48c484b111be01ca005c06522ce110c0049011008a002c0b380411e4252ec3a98079207e04540284041801600948b380092022059c03c903f022a061c8aa80411ef214cc3ac8051a31201ca020c07900b200940048e97064252f40dc9405231201bc4f1400ba2ce00940be823500b60144790818722aa01fc23b804122d62614005915a80830924020912080ff06140124051846a00940be80af08ee11f48aa82b7009a01441a3807f22d502be02d9167088600248088079207e0454012817d22d2462409880730b9a1d648b587d701e2080cb0b915a80f3524c0124059804a524c02c915500ca459c21f800920221434012817d1d2e40fc08a91690a5e01cc3ac87d7026201e435e85732986333c8b1802d015e03fc1a1818502ea11dc73491b11ef20c840dc914d0a9e085c08e94b928425b9a057c02500ca459c2868009202240fc08a807302ce01648aa843f0ae6458c3a9817d008a3c84a5d823506e603c203cc02502fa3a5c109814480cb15bc0124059804a15bc0128059030e3c8202cc0090a5e459c28680252022524cb28903f08ee045403987590fae15cc8b1844301de5e642704049843e1c6a020c247048608f487690b1218e0a7c0574025802e06040049011211a45a474b8057004a143409f961d06ca00b4086903f0a46560ca72915b0eb221b43ea856b2a4a458c8aa84ad097500968b48017211a015c0c080092022423409f961d005a0094086903f2efa456c22e851710da560c2cc87592a4a458c3ea812522a9002606391672ab201048468057018e459c058817b00ca01e48ad804900b2458c21b95511e06056c0048fdd207e00b40e98775006a001c3b6847707e63de43e891bf046a45541ee847d083a3c842df8ebf08b645aa058c06500823c0c05840c78082022629c801680af03ac02b8f2080cb143403c8041211a01648b1857f01e614948ad8049086e02247ee803502d20394b4e806508ee1f6c06340e5808242340448fdd02d201642bf852522b615240bd91630a1a08d401d810501ca010402c857f241a02c2082c041211a02247ee816900b215fc292915b22c6143407280b1061e06f408090c881cb10dc03c8041211a076c3ba876d08ee1f44063c4bb2c9245541ed91be81130164020857f0a4e3a5c1b2405980820162004c17b0082423474b816f02d244840048fdc80f3010402c8041094e45a48b1857f095a0412020c0410232530a020c56f22ce15cc8b1844322d23f7402080791ef212c404481af001a40fc86180c708ee4fec9e3855c80f301047ee8e97069201e2044c0411fba05dc0ec80ff00f3430c07240418ade04dc28691670ae6458c2218fdd00be40fc08894772d86010479084a12ca204e44cc40418ade04dc28691670ae6458c2218fdd00be40fc08894772d8605b401a80ef0112593423b965122b6012409c80792242010402682052162558c8b54139a2d215cc8b1915b095a06d426589de8113017c81f8089026e3f7408887370e661d7c09c81b7031e4534b9c8e62827315bc8b3857322c6110c09b850d1fba05b4405854500be40fc3a58b9300f2232209bd3f905b215bc8b481b5036e55442b9903f1fba04448b3816d1ef2458c22180e9096250c4063874108ee1d2c09b800d0272277cb6181f3aca2132a09bc32f274201bc09b4105ac26456a078d1210476090486391df2161039602f903e80f3506c03c91f2819f0a0413b404da242090402690b08177090489040b1ab86438202cc56b002d015e74b80f301e203948b190ed1ef258dca5e862f091e0a5c1a782d525c1012e0258dc2809b448474b823b048a092486390ed22d60a4c016947c80833f7401b81f322424bb416b82412b62226c9c34001a2c63c840778183020a00048b58203019e02ec8ad915522ce11f4005d5b522d100063e591631e4203bc0268259000242c4105916727de506c80840019e42458c02682590016015c000400b8f961ce43a191631e4203bc02684330306456c020845322aa11f41ee83fd0b1a22c47ee967b001501068ad825900823f7402bc34726c101068b3874322c63c840778033030605b402c8041218e015c005d03f001602c202bc7390e863c848618057083e) (q (ReplayFast.packedGroup 6 0x9aa05fc1ad23aa019c1d2855b139a266405f8c47140e27c42f38a02817f06b4056855b0d52475405180bf01c65944265963701ba530419e845527d23ff206ec1ad23aa1aa42ad80ad014602fc06e89be81c706b48ea86a90ab602b405180bf137e4e0c06ec29d01870bf40dd40bf84de035426596510f124e0c103829d2a7e5c82033c1ad015a156c8ea83a900ce266403f83bb014a028c07180d503e65552052ca0702b226ca03fc30d018606ea033c1ad0ab61894354974b017e4754144808d00133ba4004807e80b328bc63485e713ed008e180822d18d20ee465e4015874600341d29131074a0e8c36c830d0de2040407f81ef0512005c0b8809716de10d4b058015087a0034774925504323b34779830d0046158c0f0864b1f9a04a409080590996598c943823504b23e2c05280dd14e6065c03341018746003407f8ae70ab60e8c00683a522620a24634858d16de005cb05801507f22ae207fc62523aa1aa4a9d82890ab602341d2800d02c503f62d08b6281f32bac1f08afc81ef26649e3855b14b62aec0958ae905ba2ab2079c3a1000103c6b4c849f0bb101f6197807c81df064409540eb88ae0012072c5b30b8625dc06840e1801a077206ccab115da297c3278ada81af031450040d1952a279c64080cb8196036443c8813191e0344648809b18ba5cfc63b95bd170e32341328c8a8197156c06540d181ae034443c884d01b20884592809f060232341b88c8a81b3323c45b86e681af09c44f340cb81963202068cc81234a2a5488083b518760edc5c3881301ae3174232944f0ac619a42ac818909fe034206bd1a5152a44041da8c3b076e2e1c13c83b10fea322c952846b0196279a068c00d13cd032e6268c8d01a2324454a80cb191e34e42dd8c8a81a331340688a95003e0034ade8c5d170e463cbbd8b25109e1ebc38e96a529f230ec09d8c8e81a32a5400f800d00de006462e8e7b231e2c92065cc81035a279c635800d019608843908b251122193c79a8c3b07625c22065c4f1252a516c0c48c3b152a4fcc00640c983060db49c895a30646127c12796570776534c17540c7876a26c205dc3ad000101c617189ee8063156c0068a9b0062003410d4031801a02bc37b8031017614fc06c817f154a29a436e8359075e01c205dc0af001a02ea018c0af001a00c405dca850d360d8437b871500022bdc1b383af11fa0d64538403188d6138c057800d27da05fc440883d00622a04530864b0b760552018c87f105e220441e800d0d621bdc8d68539006200cc0bb852f08220a1a058c4b72a0502be0068a98814300345548a7f15e217bc5694099a9ea4d5a004c1830011024e2b984a480f3110c09840679db60cd477d405b801a2732019c009001a435cb4c849f03b2019c07c81070aea0514019855b0002016c37886f300f23604046807e80f3003480c938b2bf2365a02dc033028a15d402d800d2d32127c03390d700f22a72046c00d2716066caf280fc80f300340028379074a0f240cd8a65208500ce0a28575001a0764b4c849f00ce002486b810701f2001403f80331f9e000489e8f771e2a15bc7a883af2f3a450c8a08281225212c422182c50342032423e8201048e08fc8969145236e42b2019c07f00660004bce899c806703e4046800500020eacbce839100660f2c7bd403380020ebc002810700660f2c8b74033800a091407c8053020e12c41e58fdf02d600cc221856f22e500ce01981971e0a01e48b6408d800a0004bce83cb1e4501fe0f8824c80f33604ab186290565016e2ba856f001a127cb4c81d9020e435c2ec80f900ce002402d814500fd016e00690d703b2041cb4c849f001203e40708067028a17643b8800d203200044d183ab2f3a49f4b9c962702ba035c21790b9029e0584087803503fa01e402d8d130b7a364203fc771001a156c80c8001134649549c5819b0de21bccb4897392c4e025c0ae814f085204d4220807880f70b245314009801a002203cd13b1eea401c248913480e31c54000406984ae33da011caed00462bca032c07b1336050c037406394f60d8456b405d821230c41da94ed1899016e0a3809880b3148cbbe40198032092a02bc0a100e1007e04d801e80a31b6c07b404f851630a2026c0df1db1012689491730d8e45da020d173202645bc820846922e900f695b8c9c804b09fc575400b81f206d4bb34009a83e0762000c0010012015c8464009800200247bc80e903bd0026000805d01c200948b380092022002c74b803d06d6024c81f91892cda5b0c20a403d80023c8407781de800300940049189007a00948b380092022002c7ee810f008256440248235009a00f402080590fe600948b380092022002c7ee810f2d8601cc3ac8017030615cc8b49163009e3de407c80011d4606c40d1404f804a459c0058fdd0012404447891b12eb6456a000ce9729660c848b58001048e0012024c03d008200948b380092022002c7ee810f02c200d40228048809b00f4020802522ce0024808800b1fba043c0b08035008a01240129167001240440058fdd02c20134b6192c4808300948b380092022002c7ee810f02c2018c221843f088e07ec8b1915522d603440cc912102961d6c3aa87ab0e92010497683ef0a7a0da2020c4972abd00f60128041007a002429789e2808300948b3800b1fba00f402096c30012) (ReplayFast.packedGroup 6 0x6340e380ed153e0a145bd8a750c661acc2dd86990c2a0bf46c340339f3e412c09a80331c0241446938440806700342e8969b209212b4078800314f100c6004800d035a4f5433a83c2804f06b401183a90001008e0d68009022e49f418681bb001206b408b8173001a49f41bc401d826a2bfa00ac097001206b400a93c704a6044c5474015801a066c0d680cd00c60db481b40098ab600a403280270012008c0d680150062311c0198289001a00745514033939a27d450d8a1f115622b412a80a88063009c00a8023009e019400484f10062273402b89f9076a0c6401989f880af009c4e680650bce276a018c0090062009c00a8065004602bc6cd80a0806300540328027004601a402b80af004e003453b80650bce00c202bc9cd00ba280a00ac05713ba015c1d281ad002a04240024057812e0e940328027004606b402b80af002a001404f830100fa2c9202bc3a500ca008c02b861b012e0e94032815900fa26e2032c0270115017619880a88063009c006800900622a7a019c2df0ce500ae2c286b300e900a60d68000804f00a40138221005600cc03f8159018226c2019c1ad006615bc2ad822100ba0e8c0e88f972c3a0c3a02ec05d005600a41108023013e06b40198027015a156c197806f0a9201940028301164a02045984065ac162dbc9358d8b033a30f202ec02b0052088401181ad004e156c0848005061a030402e8ca2805700a40d68027015a156c110800900460ed401580a5188e04240c68483000a020c1869059065a117c93a402b80520ed401985390442002401187d9164a32bc032802b045101960c68e1b16a900ce014855b0442002400b81cd006601941da818d01060dfc94891d111261eec91c83d70cd24a54084406580520884011809f00ca009c0d6801700ce156c9fd80ad065e01ac5988b2f010307b403ec3f90d4618d435885c32dae3d841e5809880d70c0400297770102096c2078c3d0b6a362c6184067835a5c240d981d080cb00cc011802701960022019c0290442008c019805782b22c92019c029044201fc01380ad0ab600cc2fc927500cd00ce0d682290ab654ec0ac80c7136600aeb6b81fe8053009c0d680ad0ab608840048023005228e44de8a0714461a8c1fc84f100fe019c18080d524ea06ec956806b2a7627ec13186ad04c21ff40968507034e14e49a34029805600a41108009004600cc59b8cbd199a02ac1118cd08067009c0d6855b04425c241d181d11f2e0eec0d98017061a59f4b0e8fbe805700a40d6855b194e0e8c00040298ab63154110800902f22cb2013c1ad0ab6088400480ef004e26640148a5f02f22af2014c0d9194d009e4cc8009035a03bc0cd855b0442008c0a48a4d15522a7c55183010c6a44542da8aaa8013009c015800900462bb40d680ef045631a42ad832f00522c9403e96d710bd00a631a81ad01de08ac18080052262005c29c80f7195e2b9a013c0090056008c2ad8c6914fa5cd44cc40098ab600ac0d6819103364f1c05680230512015c0468009014e1a0c0d6802b278e0a24053826f0c5a31a4011856f2cca5a6424f8033068600a4013840f02ee48842158215230214bc03282b0814f0a8c000408d835a4f1c1448c690056064402b808d026a09d2046c3c903363e7c49c822b1fbd015e02b8a3280cf031405240599f7203ea015cc890056016400689e480b306b4110855b2e120e8c0e88f970776064c0d9801700fe0c3458595ed1f7d015e02c89d0805718d40d6802b00ae01f402b855b18721f6467840578056088461c83b500461ac491b888f1116224c3c887af0e460ed402b80fd03c607e202bc1f7164500ae61c83b50046003401586b1246e223441789d104da28aa015c00d145d008e02b81ad00ce1894a9d82210ab6008c01580d9157900ae046802300ae06b40338221015a156c0d28c550056463c6324023811a008c02b8067044202b405980dd060206b48ea86252a76156c00290a3233e029c0719777038210d40cd802b1896135c62d40e3841a096c91940dd860206b48ea86252a76156c002919f01ba066c89881c1014f04fc1a680a681bb06b42ad86252a7600ac06e8c450c9e30ca06ed18f09060c7c65140b3811a008c02b81ad00ce1894a9d82210ab60c340598005017f04cc17d864f16f502ce0d6806704420842046c08d00ce0884591408d80ce088459681ad00ce1894a9d8221011a2c62058cb7b01470c340cf408d80ce08842ad8b1b00ae063401184f12e3e020e3908891103a4a4431a91cc8047019c1108b1f035a189405680672a76015c2ad8c470046033c8c78ca900562a8a011c057035a31a42ad8c4705ba1894033953b0c6a008a02bc08d133100ae0d686252a76156c35486d901aa192c93a80570996182c238965101064c9caa3802b089e54fc0af9721002e52dc1c68329238902360d691d500ce0884056855b0d52189436c807f014a028c06a864b24ea015c265860b00d611c4b288083264e551c015844f02be54fc00b80b32e422b1ca5b838f233e0e4c8e24067835a0a242ad86a923aa189403383a5017e003404680dd01c62ac456d8aed150e24e405840e3835a156c144806723aa0e9405f86a90c4a023400680dd151200760068635076a038c6348a7b019a0072071c00d14e600341da8135078e3f7a06ec00d188e2a7c53b8ab9031a)))) (q (q (ReplayFast.packedGroup 6 0x204c43f882f0d2a0094621800f031a017436586690cd6155c2f886e880bb06b400093ed11061da443c91d106ba0f341e581a91d62001409685eb053a0c5c1c1403d838a006a00fc01b003e00f41e281ad00af028c02a403d807a006a023c0d50c96132c2918046807b06b41dd802a802700f41808013003e020c01e80130762027c31a82630c2e13140fb87d90f7621341eb83d32a02196c0b78465088a1dd4a3286b10d6e01fa009c01f00260ddc1d88003001e3222009c6350762004c01e401f8046015a00dc01b003d009e0f7913c803f007c544401b8132008c00d4025835a009a00fc02501320174372887910262a4c0308a912e7e007c546406180ba0ddc033405d80360262012c02501310166070814e80ab017402a80590079015673d805480bb01540148023074201740d681a480bb0e8403083b129f221e48d2926d1711008e02e802280c306b40534059835a033a011c02300f6298a011c1ad002a0ec401180991532013c96080f314e5013e15d80a2809b016400a4019803200fa023c5ff0099008e01192de804b1a5454c4021894e12ccb099136803b01ac00a401b953a2664004c009003a006c0bf86d3152622fc4608a632e162a343258021152d006e05e800d0dee1ac434a83b11cf6013c43f882f008e006c0308025190501861e5811b1905011e00683b11cf60edc358970b008e09a45c44047801a13fc0c4804718be31b448c821d189d011e00683b11cf6013c43f882f0d2a00941e5811a804b003427f819509821b2c9a085b301a201b403a401d8012007429f8024803b002402380bc801302046428091279221e48d2869f0012003437b970b0a7e32b400e8c310c3e01841c283f1270a015a00ec91900390246634853f19710206642970b015e2a64852808103123184637821d18a2246418396db1715020673484ff017500260018009010214fc5494081955a009626c8d38801306b400186f700ea00241da8080801300940cd802b1c3241041e483590012413a03bc9771921018e031800080c320c498b8cc519a225344a48cb9199647ec0ab405180de000e04989db13d6014435880031112277a028c1ad13de02e4048400393d6024402b82ab035a000403b80df13de4c84a4f89e301ca018400180f100a209f205cd49f133102460488057035a000403b80df137e0004693819e812326fc02b828113b627ac06888a1012227a2058c695023e1b9204ec2fd171501ee1df801480cb06b40014015835a4c7c0d6973900c20194386801500de278c4ed89eb1ce245cc29d89e080cb06b4b9c8061002e06b405c973900c2019488b809d2d2e08cc03d409da22e06b4002899901725ce417e8b7b14d229b453588bd096a299a032d3f7002d0166035801680471af40118015077e0ef488b8064802b06b493e86bd002a008e0308016802b008c00a911680471a1405c8015013a06b401182bf093e08c403d4023835a001400a836d1cf60de200ac0b9035a005435e90fb032a016400280b12826508474e93932d92036c21782c9004615bc11740b1835a016400280b9133a030c011c1ad002a26fc01182110abe2c1202cc1ad0e061a1433a830d1dde52349f4921b1cf6349c01189cd0162568c02c40bb835a0792011c3bf1cf6003200ac1ad24fa1af400a83bf1521005635e8a910d7a008c73d8014817306b4b13409d813a4cd41cf4023835a008a059c0b91cf5029e0538150813b09e404e4009801203e2012c009004900fe004803e8163002409e40ad80125e72055c009172902a60048dd0814f002458740a58012331a050c0091881027e0048c868133002454d409780122902049c00913d902360048a44811700245c640858012318a041c009193902060048aae80ff00246bf407d801231c203bc009075501d6004855c80d701ac2b781ad25a61af4b4c80752d7e01dc9a2938880eb5a649b796be80d700242b781ad10f618042fa92d30d7a1b6c0db83bf03aa14bc1c094152d7e0d049089421004e489c2ae872f012501a60048c9880cf1af40d683c280b7016c539406595322a3c00481ad000a0194034806715c501a600481ad26422ddc033c1ad0d320bf43098a9125a64c845368a6714d61e74372832b110101960048a9b035a1ad429d80050db65ae417e83010c2613745368a59010a2a0432484930ced018e00483ae807b00f40048b2b00c62cb430986d111ce23ac591925b163a192c59380211651018e01e805700bb06b493e4057835a00aa027c84b27da2ca201ec1ad01462c02019c009007900c60048c948057002405d402780120eac0004023861a03aa00ec4f5286d005600689e280130054011809b00110056004855b002a06b400e80d70daa13c4011949f00fe26fc9e3811713b627ac4e689dd0632277c1338e7113d21acc34c84630bbe00aa011c015133100760628c46802b06b400e93c7002a07a200ec023002a00240d682110226062a00ac009035a00540138117012e49f40b9830d0512001400e8fe8804f00540d680270062066c066904e806300240d6800d293e4f1c12940278ab6009c018800c804f00242ad8015035a066c827818d009e4f1c14280b0802b156c00480150046009c0c58031835a4f1c004949f061a001405f96ba804f008c01380310c5a0024006819b035a0a2400a804f03de1bc4019404f801a) (q (ReplayFast.packedGroup 5 0x6c415c852f00ea11dc01893910192093c1648054806300141ab96251dce00c485c89a301ce3dda020c00709fe015418682c8806f0d9418d8016806300141e58f048007000c01189ef0006001c04980b103fd00a60128007035a018a010c0230052008400d4029803656f45d58029004e008c05281ad002a013400f8539006e00c4055808b10ca0bf42dd826700b6001403e808509321a6423289770d9203449978870806f00dcb5c8c6c806f184ca7386cf11025ae43cc8043171100a6013801b2b7a027c5c282651905009e00d8c85013601a401180292b7a009cade86130046119401b94e709e221fc43c88850ff6204c39196a3002a01341d88539013a1a7cb628002806f56f43098023197205345db402980460142013c95f195a258c1658bac8043005400c8002801700f400d81cb0ade14bc0ea85750ae614348ba9041202645cc020916f008a04540b3807300f21d543a98075256611dc0058fdf0a061f9c8b684a11e45002e2b9857522de15bc8b98ccf00025e2c1a69129009242d42278ffd006e09049bc8004800f019c00d800d00f6001c0388020800f002c03b801b00f6019c006800706da016436e8281057613040d68f77104a3c5401480272e4e0d641849466804f0aec006899b0a1a01ac0ea81411f9e017c80488630eb21d0c95c80268053019c02c8007001606b41b6801b001a0aec1408f77104a3c541399405073e48fc15182ad0cfa365c17582511cba0172005c077003601ec0038067001a0db4030800b005201c406a806c80c3006c03d8067001a001c1b6805900c201fc03881ad225101fe03b801b00f6001c033800d06da5bc4036c99b035a01ae00b85490a96054c15f406180ee006c03d8067001a001c13981b1073e00a403880d5133615bca0a402980ce008603080078036019c003871f06da016403b8377001a008401481b302fa050408681ad206e3ddc804808f031e1d8c3b287570e860dec89e85792282144c03940298042019c23780068043019c00381b9280e005a003c3b100ce016403f89cd003601ec1dd8055000e06e4035863900da1a6c0448086800f006c03f80770052019c1b6805906ee02040e1808d010601dc033836d00b206b400b907d004243d4003408d80ce0db402c808c810306dc0418081011b06b47bb4083835a40da040c1ad011e3f3c8048111031e1d8c3b287570e86218c1bd8513227a15e48a0402980ce02b4014407f80ce003400d4077835a019c1b68059228501b60fa809680d7290c960808c80cf06b40794061835a0164107405d9f724512007c025035a00ac00785b30b8601da007c083035a00ac30993ed10f2) (ReplayFast.packedGroup 4 0x6ac07383d6804f00bc00d806f000a0074018802700ea008400880331232184ca7388791026003c2e583b518c9003e004800f19a100c6017801b00de001400e854f004f00142b7917303de45bc2218fdf006a05b4017801b00de00740eb950f0a1a01d40108503025e45b425090431e46017c0d88ef50a5e404c0298ea3046a4ca2010cc73001201f2002c02f003601bc00b8539004200c42a4807503de543c01580270a9e054c00282bf079e51547ed4027804a07bc0699231058e53dc04a80b7024e00ec0818eb51e0900860328027004230f4b5c80a0806300bc00d806f00ea007c31780170a9207bca8780311dd20c3c0df8e4104de054c0859044806300bc00d8025003e01bc00b854900ea07bca87850d092a128405b80b502ca4e1401d8235078a011c08e8153000a0c14018805300820b1ca7b9469020604347ed90b9039e28a478b9328808307bc3414031837e0ba41a8839a805f006c0178017004607bc006803f0646001c2a48075003e00c41a98521039252f407a904528aa36d42ed8357041213ec2ce804a8063003400f854903de2894a5e80f51d5a4112017c1ef003600340eb80b30646007c0d3803109fe02a42fd854703d64064020807505a200ba018c023003600fc286800d0646075c05981a7003e07542b781ef00be))) (q (ReplayFast.packedGroup 3 0x41bb801b03de01bca87801d004a037c007852f00ea51ac0038919005648449c2862f1cde002c00880d1031a3f448284007878a153c00540018036000400e800503de003406f80152a1e003ca3580190016001c0084019803e39a461c4015807e006400a4007800e13fc02b401dab860012007c6db0d7a0d02000c0050052037c00086db0046006c03786bd006d00060148001000a07bc00783a1009e006c01f80552a1e51ac27f4005805e006c0378005003a0024010800f801e0282004c09f00123222010c02f000a006c0378027036e007403a8477004206e40d983b1039a14343e4818d0ece1eec7f78f9f1e82) (q (ReplayFast.packedGroup 2 0x51ac004801700ea00f42a480130c5e070c01e800704de4714174811d069a0d141598e8905fd002600e800106ee006c0378005004a037c0f7950f001e51ac0038009031a01d448c802b0c5e3fbc02281a30ade04fc016850d001648442158e6f03725084826904b1e8240dc823905101d200e40f3400b800a) (ReplayFast.packedGroup 0 0x606b400e800503de00041bb8025003601bc06f950f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h56 h64 h78 h91 h96 h106 h109 h110 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R Z7237 u64 64),(R u1 Z4 1)⟩,⟨Z891,(R (R Z4841 u78 78) u109 109),Z891,Z891⟩,⟨Z1738,(R Z5363 u106 106),Z1738,Z1738⟩,⟨(R u117 Z2744 117),Z6238,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3877,(R Z7445 u30 30),(R u68 Z173 68)⟩,⟨Z1076,(R (R Z4947 u15 15) u115 115),Z1076,Z1076⟩,⟨(R Z1945 u46 46),(R (R (R Z5482 u27 27) u91 91) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2936 121),Z6506,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4234 u115 115),Z7671,(R u68 Z372 68)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z5058 u27 27) u91 91),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2140,(R Z5708 u106 106),Z2140,Z2140⟩,⟨Z3237,(R Z6819 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z587 68),(R Z4611 u124 124),(R (R Z7816 u64 64) u111 111),(R u68 Z587 68)⟩,⟨(R Z1471 u30 30),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2507,(R (R Z5867 u115 115) u124 124),Z2507,Z2507⟩,⟨Z3498,(R Z7021 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R Z7292 u64 64),(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z4866 u78 78) u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1790,(R (R Z5394 u109 109) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2762 53),Z6306,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z3991 u27 27) u78 78) u91 91),Z7495,(R u65 Z218 65)⟩,⟨Z1115,(R Z4968 u15 15),Z1115,Z1115⟩,⟨(R u110 Z1968 110),Z5526,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2953 57),Z6610,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4330 u27 27) u91 91) u106 106),(R (R Z7696 u30 30) u64 64),(R u65 Z424 65)⟩,⟨(R Z1256 u27 27),(R (R Z5093 u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2219,(R Z5730 u109 109),Z2219,Z2219⟩,⟨Z3337,(R (R Z6847 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z653,(R (R Z4742 u15 15) u78 78),Z653,Z653⟩,⟨Z1531,(R Z5255 u124 124),Z1531,Z1531⟩,⟨Z2607,Z6022,Z2607,Z2607⟩,⟨Z3566,Z7070,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R Z7369 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4901 u78 78) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5429 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z6379,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4063 u15 15) u27 27) u91 91),(R Z7578 u30 30),(R Z280 u78 78)⟩,⟨Z1134,(R Z5003 u15 15),Z1134,Z1134⟩,⟨Z2010,(R Z5556 u124 124),Z2010,Z2010⟩,⟨Z3060,(R Z6702 u111 111),Z3060,Z3060⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4366 u27 27) u91 91),(R Z7726 u64 64),(R Z490 u106 106)⟩,⟨Z1317,(R Z5133 u115 115),Z1317,Z1317⟩,⟨(R Z2264 u48 48),(R Z5778 u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3385,(R Z6931 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z748,(R Z4772 u78 78),Z748,Z748⟩,⟨Z1599,(R Z5280 u115 115),Z1599,Z1599⟩,⟨Z2675,Z6094,Z2675,Z2675⟩,⟨Z3619,Z7109,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3839,Z7421,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z4921 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2916 57),(R Z6455 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z334,Z4122,(R Z7644 u30 30),Z334⟩,⟨Z1165,(R (R Z5026 u15 15) u124 124),Z1165,Z1165⟩,⟨(R Z2052 u48 48),(R Z5663 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6769 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4542 u124 124),(R Z7757 u30 30),(R u4 Z548 4)⟩,⟨(R u32 Z1407 32),Z5164,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2413,(R Z5814 u124 124),Z2413,Z2413⟩,⟨Z3443,Z6973,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2723 53),(R Z6158 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3675,Z7150,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R Z7247 u64 64),(R u1 Z10 1)⟩,⟨Z899,(R (R Z4849 u78 78) u106 106),Z899,Z899⟩,⟨Z1761,Z5371,Z1761,Z1761⟩,⟨(R u117 Z2749 117),(R Z6254 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3881,(R (R Z7450 u30 30) u111 111),(R u1 Z180 1)⟩,⟨Z1095,(R (R (R Z4952 u15 15) u27 27) u91 91),Z1095,Z1095⟩,⟨(R Z1950 u46 46),(R (R (R Z5487 u27 27) u91 91) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2940 121),(R Z6532 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4254 u27 27) u91 91),(R Z7677 u64 64),(R u68 Z379 68)⟩,⟨Z1211,Z5064,Z1211,Z1211⟩,⟨(R Z2159 u46 46),(R (R Z5714 u106 106) u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3258 u111 111),Z6827,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z599,(R Z4647 u109 109),(R Z7822 u64 64),Z599⟩,⟨Z1475,(R (R (R Z5217 u27 27) u91 91) u115 115),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5970,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,(R (R Z7035 u64 64) u111 111),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7304 u111 111),(R u65 Z30 65)⟩,⟨Z944,(R Z4875 u78 78),Z944,Z944⟩,⟨Z1813,(R Z5405 u124 124),Z1813,Z1813⟩,⟨(R u117 Z2786 117),Z6326,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z242,(R Z4003 u78 78),(R Z7512 u30 30),Z242⟩,⟨Z1119,(R Z4973 u15 15),Z1119,Z1119⟩,⟨Z1978,(R Z5532 u106 106),Z1978,Z1978⟩,⟨(R u121 Z2977 121),Z6630,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4339 u27 27) u91 91) u109 109),(R Z7704 u64 64),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z5751 u124 124),Z2230,Z2230⟩,⟨Z3352,(R Z6862 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4748 u15 15) u78 78) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5260 u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2611,Z6038,Z2611,Z2611⟩,⟨Z3585,Z7076,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R Z7382 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R Z4905 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z5445 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),Z6406,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z304,(R (R Z4082 u15 15) u106 106),(R Z7604 u64 64),Z304⟩,⟨Z1146,(R (R Z5009 u15 15) u124 124),Z1146,Z1146⟩,⟨(R Z2024 u111 111),(R Z5572 u115 115),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z3073 u64 64),Z6719,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4409 u124 124),(R Z7735 u30 30),(R (R Z514 u15 15) u27 27)⟩,⟨Z1329,(R Z5140 u109 109),Z1329,Z1329⟩,⟨(R u112 Z2273 112),(R (R Z5786 u106 106) u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3413,(R Z6936 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4781 u78 78) u124 124),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1603 u96 96),(R Z5286 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2681,Z6110,Z2681,Z2681⟩,⟨Z3635,Z7119,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3858,Z7425,(R u68 Z161 68)⟩,⟨(R u53 Z1039 53),(R Z4928 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1891 53),(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2921 57),Z6459,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4130 u27 27) u91 91),(R (R Z7649 u30 30) u111 111),(R u4 Z341 4)⟩,⟨Z1175,(R (R (R Z5033 u15 15) u109 109) u124 124),Z1175,Z1175⟩,⟨(R u112 Z2067 112),(R Z5672 u109 109),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6778 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4567 u106 106),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 Z557 4)⟩,⟨(R Z1418 u27 27),Z5182,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5827 u109 109),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3456,(R Z6981 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4808 u27 27) u78 78) u91 91) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R Z5322 u27 27) u91 91) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),Z6174,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,(R (R Z7171 u64 64) u111 111),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R (R Z7256 u30 30) u64 64),(R u1 Z14 1)⟩,⟨Z911,(R (R Z4854 u78 78) u115 115),Z911,Z911⟩,⟨Z1765,(R Z5376 u106 106),Z1765,Z1765⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6274,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u1 Z193 1),Z3885,Z7456,(R u1 Z193 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4957 u15 15) u27 27) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 Z1955 110),(R (R Z5498 u27 27) u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2945 121),(R Z6550 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4290,(R (R Z7686 u64 64) u111 111),(R u1 Z392 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5072,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2195,Z5719,Z2195,Z2195⟩,⟨(R Z3263 u111 111),Z6833,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z621 u15 15),Z4686,(R Z7834 u111 111),(R Z621 u15 15)⟩,⟨Z1481,(R Z5225 u106 106),Z1481,Z1481⟩,⟨Z2576,Z5986,Z2576,Z2576⟩,⟨Z3531,(R Z7043 u30 30),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R Z7342 u64 64),(R u65 Z34 65)⟩,⟨(R (R Z968 u91 91) u115 115),(R (R Z4881 u78 78) u109 109),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R Z1817 u115 115),(R (R Z5419 u27 27) u91 91),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2806,(R Z6346 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z251,(R Z4026 u78 78),(R (R Z7530 u30 30) u64 64),Z251⟩,⟨Z1124,(R Z4978 u15 15),Z1124,Z1124⟩,⟨Z1986,Z5541,Z1986,Z1986⟩,⟨(R u57 Z3000 57),(R Z6650 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z452,(R (R (R Z4350 u27 27) u91 91) u115 115),Z7713,Z452⟩,⟨Z1290,(R Z5105 u106 106),Z1290,Z1290⟩,⟨(R Z2238 u111 111),(R (R Z5758 u106 106) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3359,(R Z6883 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z733,(R Z4754 u78 78),Z733,Z733⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨Z2639,Z6054,Z2639,Z2639⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R Z7397 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4910 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 Z2871 56),Z6425,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z322,(R (R Z4092 u15 15) u109 109),Z7634,Z322⟩,⟨Z1154,(R (R (R Z5013 u15 15) u106 106) u109 109),Z1154,Z1154⟩,⟨(R Z2028 u111 111),(R Z5585 u124 124),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6738 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z523,(R Z4474 u106 106),(R (R Z7745 u30 30) u111 111),Z523⟩,⟨Z1335,(R Z5148 u106 106),Z1335,Z1335⟩,⟨(R Z2316 u46 46),(R (R Z5793 u109 109) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3420,Z6953,Z3420,Z3420⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4791 u78 78) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1623 32),(R Z5300 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z6125,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,⟨Z3642,(R Z7128 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3862,Z7432,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z4935 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2928 57),Z6470,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4178 u124 124),Z7654,(R u4 Z351 4)⟩,⟨Z1179,(R (R Z5044 u15 15) u124 124),Z1179,Z1179⟩,⟨(R u57 Z2089 57),(R (R Z5684 u109 109) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u110 Z3203 110),Z6788,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4582 u106 106),Z7789,(R u4 Z564 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5193 u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R u110 Z2494 110) 112),(R (R Z5835 u109 109) u124 124),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3471,Z6986,Z3471,Z3471⟩⟩,⟨⟨Z859,(R Z4814 u78 78),Z859,Z859⟩,⟨Z1712,(R Z5337 u124 124),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6202,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3690,Z7189,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7280 u111 111),(R u65 Z20 65)⟩,⟨Z916,(R (R Z4859 u78 78) u106 106),Z916,Z916⟩,⟨Z1782,(R Z5382 u109 109),Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R Z6292 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3984 u78 78),(R Z7478 u64 64),(R u65 Z208 65)⟩,⟨Z1108,(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),Z1108,Z1108⟩,⟨Z1963,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2949 57),Z6570,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4315 u27 27) u91 91),(R Z7691 u30 30),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5088 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2208,Z5724,Z2208,Z2208⟩,⟨Z3319,(R Z6842 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R (R Z7847 u64 64) u111 111),(R (R Z647 u78 78) u109 109)⟩,⟨Z1496,Z5249,Z1496,Z1496⟩,⟨Z2600,Z6002,Z2600,Z2600⟩,⟨Z3540,(R Z7058 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R Z7353 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R Z4893 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6358,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4039 u78 78) u124 124),Z7567,(R Z275 u78 78)⟩,⟨Z1128,(R (R Z4994 u15 15) u109 109),Z1128,Z1128⟩,⟨Z2003,(R (R Z5548 u106 106) u124 124),Z2003,Z2003⟩,⟨(R u57 Z3011 57),(R Z6670 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z462,(R (R Z4361 u27 27) u91 91),(R Z7720 u111 111),Z462⟩,⟨(R Z1311 u30 30),Z5127,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2242,(R (R Z5766 u106 106) u109 109),Z2242,Z2242⟩,⟨Z3376,(R Z6907 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z739,(R (R Z4765 u78 78) u124 124),Z739,Z739⟩,⟨Z1568,(R Z5275 u106 106),Z1568,Z1568⟩,⟨Z2669,Z6077,Z2669,Z2669⟩,⟨Z3613,(R Z7094 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3832,Z7406,(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R (R Z4916 u15 15) u115 115),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R (R Z5455 u27 27) u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2882 56),Z6449,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z329,(R Z4114 u15 15),(R Z7640 u111 111),Z329⟩,⟨Z1161,(R (R Z5019 u15 15) u106 106),Z1161,Z1161⟩,⟨(R u56 Z2036 56),Z5657,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6746,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z541,(R Z4514 u106 106),(R (R Z7751 u30 30) u111 111),Z541⟩,⟨Z1339,(R Z5157 u109 109),Z1339,Z1339⟩,⟨Z2321,(R Z5804 u124 124),Z2321,Z2321⟩,⟨Z3427,Z6964,Z3427,Z3427⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4798 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5311 u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z6138,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,⟨Z3649,(R (R Z7134 u30 30) u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3873,Z7438,(R u68 Z169 68)⟩,⟨(R u117 Z1064 117),(R Z4941 u15 15),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,(R (R (R Z5476 u27 27) u91 91) u115 115),Z1925,Z1925⟩,⟨(R u121 Z2932 121),(R Z6492 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4214 u106 106),Z7661,(R u68 Z365 68)⟩,⟨(R u32 Z1184 32),(R (R Z5054 u15 15) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z5696,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3232 u64 64),Z6798,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4600,Z7797,(R u68 Z580 68)⟩,⟨Z1459,Z5207,Z1459,Z1459⟩,⟨(R u112 Z2498 112),(R Z5856 u115 115),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3489,(R (R Z7000 u30 30) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z885,(R (R Z4823 u78 78) u124 124),Z885,Z885⟩,⟨Z1729,(R Z5355 u109 109),Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R Z6222 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,Z7220,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,Z7242,(R u1 Z7 1)⟩,⟨Z892,(R (R Z4846 u78 78) u124 124),Z892,Z892⟩,⟨Z1744,Z5364,Z1744,Z1744⟩,⟨(R u117 Z2745 117),Z6242,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3878,(R Z7446 u30 30),(R u68 Z174 68)⟩,⟨Z1077,(R (R Z4949 u15 15) u124 124),Z1077,Z1077⟩,⟨Z1947,(R (R (R (R Z5483 u27 27) u91 91) u109 109) u115 115),Z1947,Z1947⟩,⟨(R u121 Z2937 121),Z6514,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4242 u124 124),(R Z7672 u64 64),(R u68 Z373 68)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z5061,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2151,(R (R Z5709 u106 106) u109 109),Z2151,Z2151⟩,⟨Z3244,Z6820,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z589 68),(R Z4612 u124 124),(R Z7817 u64 64),(R u68 Z589 68)⟩,⟨(R Z1472 u30 30),(R (R Z5213 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5954,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R Z7026 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z7295,(R u65 Z26 65)⟩,⟨Z940,(R (R Z4867 u78 78) u106 106),Z940,Z940⟩,⟨Z1792,(R Z5395 u109 109),Z1792,Z1792⟩,⟨(R u53 Z2763 53),(R Z6310 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z3992 u27 27) u78 78) u91 91),(R Z7502 u30 30),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z4969 u15 15) u106 106),Z1116,Z1116⟩,⟨(R u110 Z1970 110),(R Z5529 u124 124),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2954 57),(R Z6618 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4333 u27 27) u91 91),Z7699,(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2223,(R Z5731 u109 109),Z2223,Z2223⟩,⟨Z3339,(R Z6855 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z654,(R (R (R Z4743 u15 15) u78 78) u109 109),Z654,Z654⟩,⟨Z1533,Z5257,Z1533,Z1533⟩,⟨Z2608,(R Z6026 u64 64),Z2608,Z2608⟩,⟨Z3568,Z7071,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,Z7371,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4902 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5430 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),Z6394,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,(R (R (R Z4064 u15 15) u27 27) u91 91),Z7586,Z281⟩,⟨Z1135,(R (R Z5004 u15 15) u109 109),Z1135,Z1135⟩,⟨Z2013,Z5557,Z2013,Z2013⟩,⟨Z3061,(R (R Z6706 u64 64) u111 111),Z3061,Z3061⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4367 u27 27) u91 91),(R (R Z7731 u64 64) u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1325,Z5137,Z1325,Z1325⟩,⟨Z2266,(R (R (R Z5780 u106 106) u115 115) u124 124),Z2266,Z2266⟩,⟨Z3386,Z6932,Z3386,Z3386⟩⟩,⟨⟨(R Z753 u111 111),(R Z4773 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5282 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u56 Z2677 56),(R Z6098 u64 64),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3840,(R Z7422 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z5462 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2917 57),(R Z6456 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4124,(R Z7645 u30 30),(R u4 Z335 4)⟩,⟨Z1169,(R Z5027 u15 15),Z1169,Z1169⟩,⟨(R u112 Z2058 112),(R (R Z5664 u106 106) u109 109),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6774,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4543 u124 124),(R (R Z7758 u30 30) u64 64),(R u4 Z551 4)⟩,⟨Z1409,(R (R Z5169 u109 109) u124 124),Z1409,Z1409⟩,⟨Z2415,(R Z5815 u124 124),Z2415,Z2415⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),(R (R Z5318 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R Z7151 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R Z7250 u30 30),(R u1 Z11 1)⟩,⟨Z901,(R Z4850 u78 78),Z901,Z901⟩,⟨(R Z1762 u106 106),Z5372,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),Z6262,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3882,(R Z7451 u30 30),(R u1 Z181 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z4954 u15 15) u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1951,(R (R (R Z5494 u27 27) u91 91) u115 115),Z1951,Z1951⟩,⟨(R u121 Z2942 121),(R Z6538 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z384,Z4258,(R Z7679 u111 111),Z384⟩,⟨(R Z1229 u96 96),(R Z5065 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2161 u46 46),(R Z5715 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3259,(R Z6828 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z605,(R Z4674 u115 115),(R Z7824 u111 111),Z605⟩,⟨Z1476,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3527,(R Z7036 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7306 u64 64),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),(R (R Z4877 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1814 u115 115),Z5407,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2787 117),Z6330,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,(R (R Z4009 u78 78) u106 106),Z7514,Z248⟩,⟨Z1121,(R (R Z4974 u15 15) u115 115),Z1121,Z1121⟩,⟨Z1981,(R Z5534 u109 109),Z1981,Z1981⟩,⟨(R u121 Z2979 121),Z6634,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z436,(R (R (R Z4340 u27 27) u91 91) u109 109),Z7710,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5100 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R (R Z5753 u106 106) u109 109),Z2235,Z2235⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4749 u15 15) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5263 u115 115),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2623,Z6042,Z2623,Z2623⟩,⟨Z3586,Z7077,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R Z7387 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4906 u15 15) u27 27) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5446 u27 27) u91 91) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2848 117),(R Z6410 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4083 u15 15) u106 106),(R Z7622 u64 64),(R Z306 u15 15)⟩,⟨Z1151,(R Z5010 u15 15),Z1151,Z1151⟩,⟨(R Z2025 u111 111),(R Z5574 u124 124),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z3074 u64 64),Z6725,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4410 u124 124),(R Z7736 u30 30),(R Z515 u15 15)⟩,⟨Z1330,(R Z5143 u115 115),Z1330,Z1330⟩,⟨(R u112 Z2275 112),(R (R Z5787 u106 106) u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3415,Z6938,Z3415,Z3415⟩⟩,⟨⟨(R Z757 u111 111),(R Z4782 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1611 32),(R (R Z5289 u109 109) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u56 Z2683 56),Z6114,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3637,Z7123,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3859,Z7428,(R u68 Z162 68)⟩,⟨(R u53 Z1041 53),(R (R Z4929 u15 15) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1900 117),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),Z6462,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4131 u27 27) u91 91),(R Z7650 u30 30),(R u4 Z345 4)⟩,⟨Z1176,(R (R Z5034 u15 15) u109 109),Z1176,Z1176⟩,⟨(R Z2079 u120 120),(R Z5677 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u110 Z3196 110),Z6781,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4578 u106 106) u124 124),(R (R Z7768 u30 30) u64 64),(R u4 Z560 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5184 u115 115) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R (R (R Z5829 u109 109) u115 115) u124 124),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3458,(R Z6982 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),Z6182,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R Z7172 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7264 u64 64),(R u1 Z15 1)⟩,⟨Z913,(R (R Z4856 u78 78) u124 124),Z913,Z913⟩,⟨Z1771,(R (R Z5379 u106 106) u124 124),Z1771,Z1771⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6282 u111 111),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,(R Z7458 u111 111),(R u65 Z202 65)⟩,⟨Z1103,(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),Z1103,Z1103⟩,⟨Z1957,(R (R (R (R Z5500 u27 27) u91 91) u115 115) u124 124),Z1957,Z1957⟩,⟨Z2946,(R Z6562 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z395 1),(R Z4302 u124 124),(R Z7687 u64 64),(R u1 Z395 1)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5077,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2196,(R Z5720 u115 115),Z2196,Z2196⟩,⟨(R u112 Z3293 112),Z6834,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z637,(R Z4702 u115 115),(R Z7836 u64 64),Z637⟩,⟨Z1485,(R Z5230 u115 115),Z1485,Z1485⟩,⟨Z2581,(R Z5990 u30 30),Z2581,Z2581⟩,⟨Z3533,Z7046,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,(R Z7343 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z4882 u78 78) u109 109),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1818,(R (R Z5420 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6348 u64 64),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z254,(R (R Z4031 u78 78) u115 115),Z7533,Z254⟩,⟨Z1125,(R Z4991 u15 15),Z1125,Z1125⟩,⟨Z1995,(R Z5542 u106 106),Z1995,Z1995⟩,⟨(R u57 Z3001 57),Z6654,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z453,(R (R (R Z4357 u27 27) u91 91) u124 124),(R Z7715 u111 111),Z453⟩,⟨Z1296,(R Z5107 u109 109),Z1296,Z1296⟩,⟨Z2239,(R Z5760 u106 106),Z2239,Z2239⟩,⟨Z3372,Z6886,Z3372,Z3372⟩⟩,⟨⟨Z734,(R Z4756 u78 78),Z734,Z734⟩,⟨(R u32 Z1555 32),(R Z5268 u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,(R Z6062 u30 30),Z2666,Z2666⟩,⟨Z3594,(R Z7085 u30 30),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,Z7398,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R (R Z4911 u15 15) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R Z5452 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 Z2878 56),Z6430,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z323,(R (R Z4104 u15 15) u115 115),Z7635,Z323⟩,⟨Z1157,(R (R Z5015 u15 15) u106 106),Z1157,Z1157⟩,⟨(R Z2029 u111 111),(R Z5653 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6740,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z526,Z4490,(R Z7746 u30 30),Z526⟩,⟨Z1336,(R (R Z5149 u106 106) u109 109),Z1336,Z1336⟩,⟨(R Z2318 u46 46),(R Z5794 u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3422,(R Z6958 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4793 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5301,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z6126,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3644,(R Z7129 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3863,(R Z7433 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2929 57),Z6486,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4194 u27 27) u91 91),Z7655,(R u4 Z352 4)⟩,⟨Z1180,(R Z5046 u15 15),Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R Z5686 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u110 Z3204 110),(R Z6790 u111 111),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4586 u106 106),(R Z7790 u64 64),(R u4 Z566 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5196,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z5836 u109 109) u124 124),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3472,(R Z6989 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z864,(R Z4815 u78 78),Z864,Z864⟩,⟨Z1723,Z5352,Z1723,Z1723⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,Z7191,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7282 u64 64),(R u65 Z21 65)⟩,⟨Z917,(R (R Z4862 u78 78) u106 106),Z917,Z917⟩,⟨Z1787,Z5384,Z1787,Z1787⟩,⟨(R u53 Z2759 53),Z6294,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3987 u78 78),(R Z7482 u64 64),(R u65 Z212 65)⟩,⟨Z1110,(R (R (R Z4964 u15 15) u27 27) u91 91),Z1110,Z1110⟩,⟨(R u110 Z1964 110),(R (R (R Z5507 u27 27) u91 91) u124 124),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u57 Z2950 57),Z6578,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4322 u27 27) u91 91),(R Z7692 u30 30),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R (R Z5090 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,(R Z5726 u109 109),Z2210,Z2210⟩,⟨Z3321,(R Z6843 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4739 u15 15) u78 78),(R Z7848 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1497,(R Z5250 u109 109),Z1497,Z1497⟩,⟨Z2601,Z6006,Z2601,Z2601⟩,⟨Z3553,Z7063,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R Z7356 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5425 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z6362 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4047 u78 78),(R Z7568 u30 30),(R Z276 u78 78)⟩,⟨Z1129,(R (R Z4999 u15 15) u124 124),Z1129,Z1129⟩,⟨Z2004,(R Z5549 u106 106),Z2004,Z2004⟩,⟨(R u57 Z3013 57),(R Z6678 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,(R (R Z4362 u27 27) u91 91),Z7721,Z464⟩,⟨(R Z1313 u30 30),(R Z5128 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2245,(R (R Z5767 u106 106) u109 109),Z2245,Z2245⟩,⟨Z3378,Z6910,Z3378,Z3378⟩⟩,⟨⟨Z742,(R Z4766 u78 78),Z742,Z742⟩,⟨Z1593,(R Z5276 u106 106),Z1593,Z1593⟩,⟨(R u56 Z2671 56),Z6078,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,(R Z7097 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,Z7409,(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R (R Z4918 u15 15) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6450,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z330,(R Z4116 u15 15),Z7641,Z330⟩,⟨Z1162,(R (R Z5020 u15 15) u106 106),Z1162,Z1162⟩,⟨(R u56 Z2040 56),(R Z5658 u115 115),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4520,(R (R Z7753 u30 30) u64 64),(R Z543 u91 91)⟩,⟨Z1340,(R Z5160 u115 115),Z1340,Z1340⟩,⟨(R u112 (R u110 Z2388 110) 112),Z5806,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3428,Z6965,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5313 u27 27) u91 91),Z1659,Z1659⟩,⟨(R (R Z2718 u120 120) u124 124),Z6142,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3651,(R Z7135 u30 30),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3874,Z7439,(R u68 Z170 68)⟩,⟨(R u117 Z1065 117),(R (R Z4942 u15 15) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1928,Z1928⟩,⟨(R u121 Z2933 121),(R Z6494 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4220,Z7665,(R u68 Z366 68)⟩,⟨(R u56 Z1186 56),(R (R Z5055 u15 15) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2125 121),(R (R Z5699 u115 115) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3233 u64 64),(R Z6805 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4603 u115 115),Z7801,(R u68 Z581 68)⟩,⟨Z1464,(R (R Z5208 u27 27) u91 91),Z1464,Z1464⟩,⟨(R u112 Z2499 112),(R Z5860 u124 124),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3493,(R Z7008 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z4825 u78 78),Z887,Z887⟩,⟨Z1734,Z5357,Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z6226,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3710,Z7227,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,Z7243,(R u1 Z8 1)⟩,⟨Z895,(R Z4847 u78 78),Z895,Z895⟩,⟨Z1750,(R Z5365 u109 109),Z1750,Z1750⟩,⟨(R u117 Z2747 117),Z6246,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,Z3879,(R Z7447 u30 30),Z175⟩,⟨Z1082,(R Z4950 u15 15),Z1082,Z1082⟩,⟨(R Z1948 u46 46),(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2938 121),Z6526,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4243 u124 124),(R Z7675 u111 111),(R u68 Z377 68)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5062,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z2152,(R Z5711 u106 106),Z2152,Z2152⟩,⟨Z3246,Z6821,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z590 68),(R Z4626 u109 109),Z7818,(R u68 Z590 68)⟩,⟨Z1473,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5958,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3503,(R Z7028 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7297 u30 30),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),(R (R Z4868 u78 78) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1796,(R Z5396 u109 109),Z1796,Z1796⟩,⟨(R u117 Z2784 117),Z6318,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z3994 u78 78),Z7506,Z225⟩,⟨Z1117,(R Z4970 u15 15),Z1117,Z1117⟩,⟨Z1973,Z5530,Z1973,Z1973⟩,⟨(R u57 Z2955 57),Z6622,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4334 u27 27) u91 91),Z7700,(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R (R Z5096 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨Z3341,Z6857,Z3341,Z3341⟩⟩,⟨⟨Z657,(R (R Z4745 u15 15) u78 78),Z657,Z657⟩,⟨Z1535,(R Z5258 u106 106),Z1535,Z1535⟩,⟨Z2609,Z6030,Z2609,Z2609⟩,⟨Z3570,(R Z7072 u30 30),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,Z7375,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4903 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5443 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z6398 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4080 u15 15),(R Z7587 u64 64),(R Z302 u15 15)⟩,⟨Z1137,(R Z5006 u15 15),Z1137,Z1137⟩,⟨Z2016,(R (R Z5563 u109 109) u124 124),Z2016,Z2016⟩,⟨Z3062,(R Z6710 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4382 u106 106),(R Z7732 u64 64),(R (R Z492 u78 78) u106 106)⟩,⟨Z1326,(R Z5138 u106 106),Z1326,Z1326⟩,⟨(R Z2267 u48 48),(R (R Z5781 u106 106) u115 115),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3390,Z6934,Z3390,Z3390⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4774 u78 78) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5283,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u56 Z2678 56),(R Z6100 u64 64),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3632,(R Z7117 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3841,Z7423,(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R Z4923 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1885 53),(R (R Z5463 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2918 57),Z6457,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4126,(R Z7646 u30 30),(R u4 Z339 4)⟩,⟨Z1173,(R Z5028 u15 15),Z1173,Z1173⟩,⟨(R u112 Z2061 112),(R (R Z5669 u106 106) u124 124),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6776 u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4565 u106 106),(R (R Z7760 u30 30) u111 111),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R Z5170 u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2418,(R (R Z5823 u109 109) u115 115),Z2418,Z2418⟩,⟨Z3446,(R Z6979 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z6166 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3679,(R Z7162 u64 64),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7252 u30 30),(R u1 Z12 1)⟩,⟨Z905,(R (R Z4851 u78 78) u109 109),Z905,Z905⟩,⟨(R Z1763 u106 106),(R Z5373 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2752 117),Z6266,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3883,(R (R Z7452 u30 30) u64 64),(R u1 Z182 1)⟩,⟨Z1099,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1099,Z1099⟩,⟨(R u110 Z1952 110),(R (R (R Z5496 u27 27) u91 91) u124 124),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2943 121),(R Z6542 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z387,Z4266,(R Z7681 u64 64),Z387⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5070 u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2189,(R Z5716 u106 106),Z2189,Z2189⟩,⟨(R Z3260 u111 111),(R Z6829 u30 30),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z609,(R Z4682 u124 124),(R (R Z7831 u64 64) u111 111),Z609⟩,⟨Z1478,(R (R Z5220 u27 27) u91 91),Z1478,Z1478⟩,⟨Z2560,Z5978,Z2560,Z2560⟩,⟨Z3528,Z7038,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7333 u30 30),(R u65 Z32 65)⟩,⟨(R Z966 u115 115),(R (R (R Z4878 u78 78) u109 109) u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R Z1815 u115 115),(R (R Z5409 u115 115) u124 124),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2788 117),(R Z6338 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z249,(R (R Z4011 u78 78) u106 106),(R Z7521 u64 64),Z249⟩,⟨Z1122,(R (R Z4976 u15 15) u124 124),Z1122,Z1122⟩,⟨Z1982,(R Z5539 u124 124),Z1982,Z1982⟩,⟨(R u121 Z2981 121),(R Z6642 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,(R (R Z4346 u27 27) u91 91),(R Z7711 u64 64),Z440⟩,⟨(R Z1282 u91 91),(R (R Z5101 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R Z5755 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3355,(R Z6877 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4750 u15 15) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5265 u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2634,Z6046,Z2634,Z2634⟩,⟨Z3589,(R Z7079 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R Z7391 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4907 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R Z5448 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2865 56),Z6418,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4084 u15 15) u106 106),(R (R Z7631 u64 64) u111 111),(R Z307 u15 15)⟩,⟨Z1152,(R Z5011 u15 15),Z1152,Z1152⟩,⟨Z2026,Z5576,Z2026,Z2026⟩,⟨(R Z3075 u64 64),Z6734,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4411 u124 124),(R (R Z7740 u30 30) u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨Z1331,(R Z5145 u124 124),Z1331,Z1331⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5790 u109 109),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3417,Z6940,Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R (R Z4784 u27 27) u78 78) u91 91),Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z5291 u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u56 Z2684 56),Z6118,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3639,Z7126,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3860,Z7429,(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R (R Z4932 u15 15) u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),(R (R (R (R Z5468 u27 27) u91 91) u106 106) u115 115),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),Z6465,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4151 u106 106),(R (R Z7651 u30 30) u64 64),(R u4 Z346 4)⟩,⟨Z1177,(R (R Z5035 u15 15) u109 109),Z1177,Z1177⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u110 Z3198 110),(R Z6783 u30 30),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4579 u106 106) u124 124),(R Z7775 u64 64),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5190 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R (R Z5830 u109 109) u115 115),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3469,Z6983,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R Z5325 u27 27) u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),Z6190,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,Z7181,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3735,Z7272,(R u1 Z17 1)⟩,⟨Z914,(R Z4857 u78 78),Z914,Z914⟩,⟨Z1773,(R Z5380 u106 106),Z1773,Z1773⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6286,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3975 u15 15) u78 78),(R Z7460 u64 64),(R u65 Z206 65)⟩,⟨Z1104,(R (R (R Z4960 u15 15) u27 27) u91 91),Z1104,Z1104⟩,⟨(R u110 Z1959 110),(R (R (R Z5501 u27 27) u91 91) u115 115),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2947 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4303 u124 124),(R Z7688 u30 30),(R u1 Z398 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5080 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2198,(R Z5722 u124 124),Z2198,Z2198⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6838 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z639,(R Z4721 u124 124),(R (R Z7841 u64 64) u111 111),Z639⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨Z2582,Z5994,Z2582,Z2582⟩,⟨Z3534,(R Z7052 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3783,Z7344,(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,(R (R Z4889 u78 78) u115 115),Z970,Z970⟩,⟨(R u4 Z1822 4),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6350,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z264,(R (R Z4037 u78 78) u124 124),(R Z7538 u64 64),Z264⟩,⟨Z1126,(R (R Z4992 u15 15) u106 106),Z1126,Z1126⟩,⟨Z1998,(R (R Z5543 u106 106) u109 109),Z1998,Z1998⟩,⟨(R u57 Z3002 57),(R Z6662 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z459,(R (R (R Z4358 u27 27) u91 91) u124 124),Z7716,Z459⟩,⟨Z1302,(R Z5112 u124 124),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R (R (R Z5763 u106 106) u109 109) u115 115),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3373,(R Z6900 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z736,(R (R Z4758 u78 78) u106 106),Z736,Z736⟩,⟨(R u32 Z1557 32),(R (R Z5269 u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u56 Z2667 56),Z6070,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3595,Z7087,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3830,(R Z7401 u30 30),(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),(R Z4912 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R Z5453 u27 27) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u56 Z2880 56) u64 64),Z6442,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z327,(R (R Z4110 u15 15) u124 124),Z7637,Z327⟩,⟨Z1158,(R (R (R Z5016 u15 15) u106 106) u115 115),Z1158,Z1158⟩,⟨Z2030,Z5654,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6743,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z532,(R Z4502 u124 124),(R (R Z7747 u30 30) u64 64),Z532⟩,⟨Z1337,(R (R Z5154 u106 106) u124 124),Z1337,Z1337⟩,⟨(R Z2319 u46 46),(R Z5795 u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3424,Z6960,Z3424,Z3424⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4794 u78 78) u115 115),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5302,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z6129 u30 30),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3645,(R Z7131 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3866,(R Z7434 u30 30),(R u68 Z167 68)⟩,⟨(R u117 Z1059 117),(R Z4938 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u109 109),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2930 121),(R Z6489 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,(R Z7657 u111 111),(R u4 Z353 4)⟩,⟨Z1181,(R (R (R Z5048 u15 15) u115 115) u124 124),Z1181,Z1181⟩,⟨(R u57 Z2100 57),(R Z5693 u115 115),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3206,(R Z6792 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z574 68),(R Z4588 u106 106),(R (R Z7795 u64 64) u111 111),(R u68 Z574 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5199,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R (R Z5854 u115 115) u124 124),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3475,Z6990,Z3475,Z3475⟩⟩,⟨⟨Z879,(R (R Z4816 u78 78) u106 106),Z879,Z879⟩,⟨Z1724,(R Z5353 u106 106),Z1724,Z1724⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,Z7195,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7286 u64 64),(R u65 Z22 65)⟩,⟨Z924,(R (R (R Z4863 u78 78) u106 106) u115 115),Z924,Z924⟩,⟨Z1788,(R Z5385 u115 115),Z1788,Z1788⟩,⟨(R u53 Z2760 53),Z6298,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z3989 u27 27) u78 78) u91 91),(R (R Z7487 u64 64) u111 111),(R u65 Z213 65)⟩,⟨Z1113,(R (R (R Z4965 u15 15) u27 27) u91 91),Z1113,Z1113⟩,⟨(R u110 Z1965 110),(R (R Z5508 u27 27) u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2951 57),Z6602,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4328 u27 27) u91 91),(R (R Z7694 u30 30) u111 111),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),(R (R Z5091 u27 27) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R (R Z5727 u109 109) u115 115),Z2215,Z2215⟩,⟨Z3331,(R (R Z6845 u30 30) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4740 u15 15) u78 78),(R (R Z7852 u64 64) u111 111),(R (R Z649 u78 78) u109 109)⟩,⟨Z1498,Z5252,Z1498,Z1498⟩,⟨Z2602,Z6010,Z2602,Z2602⟩,⟨Z3559,(R Z7065 u111 111),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R (R Z7359 u30 30) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4896 u78 78) u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5426 u27 27) u91 91) u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),Z6370,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z277,(R Z4053 u15 15),Z7576,Z277⟩,⟨Z1130,(R Z5001 u15 15),Z1130,Z1130⟩,⟨Z2007,(R Z5550 u106 106),Z2007,Z2007⟩,⟨(R u121 Z3037 121),Z6682,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4363 u27 27) u91 91),(R Z7722 u64 64),(R Z487 u78 78)⟩,⟨(R Z1314 u30 30),Z5129,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2256,(R (R Z5774 u106 106) u115 115),Z2256,Z2256⟩,⟨Z3382,(R Z6914 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z743,(R Z4767 u78 78),Z743,Z743⟩,⟨Z1594,(R Z5277 u109 109),Z1594,Z1594⟩,⟨(R u56 Z2672 56),Z6082,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,Z7107,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,Z7412,(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z4919 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,(R (R Z5458 u27 27) u91 91),Z1865,Z1865⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z6453 u30 30),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z332,(R Z4118 u15 15),(R Z7642 u64 64),Z332⟩,⟨Z1163,(R (R Z5021 u15 15) u109 109),Z1163,Z1163⟩,⟨(R u56 Z2042 56),(R Z5660 u124 124),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6754 u30 30),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4535 u115 115),(R Z7754 u30 30),(R Z544 u91 91)⟩,⟨Z1394,(R Z5162 u124 124),Z1394,Z1394⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R (R Z5808 u115 115) u124 124),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,⟨Z3430,(R Z6970 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5315 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),Z6146,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3671,(R (R Z7136 u30 30) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3875,(R Z7443 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1067 117),(R (R Z4944 u15 15) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R (R Z5479 u27 27) u91 91),Z1937,Z1937⟩,⟨(R u121 Z2934 121),Z6498,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4222 u109 109),(R Z7666 u64 64),(R u68 Z367 68)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z5056 u15 15),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5705 u124 124),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z3234 u64 64),(R Z6808 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4604 u115 115),Z7806,(R u68 Z583 68)⟩,⟨(R Z1469 u30 30),(R (R Z5210 u27 27) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 Z2500 112),(R Z5861 u124 124),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3495,(R Z7015 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z888,(R Z4838 u78 78),Z888,Z888⟩,⟨Z1735,Z5361,Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R Z6230 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3712,(R Z7228 u30 30),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,Z7246,(R u1 Z9 1)⟩,⟨Z897,(R Z4848 u78 78),Z897,Z897⟩,⟨(R Z1760 u106 106),(R Z5370 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2748 117),Z6250,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3880,(R Z7448 u30 30),(R u1 Z176 1)⟩,⟨Z1088,(R Z4951 u15 15),Z1088,Z1088⟩,⟨(R Z1949 u46 46),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6530 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4246,Z7676,(R u68 Z378 68)⟩,⟨Z1209,(R Z5063 u106 106),Z1209,Z1209⟩,⟨(R Z2157 u46 46),(R (R Z5712 u106 106) u115 115),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3255,Z6823,Z3255,Z3255⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4638 u109 109) u124 124),Z7821,(R u68 Z592 68)⟩,⟨Z1474,(R (R Z5216 u27 27) u91 91),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5962,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3505,(R Z7030 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7302,(R u65 Z29 65)⟩,⟨(R Z942 u27 27),(R Z4874 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1802,(R Z5403 u115 115),Z1802,Z1802⟩,⟨(R u117 Z2785 117),Z6322,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4001 u78 78),(R Z7511 u64 64),Z228⟩,⟨Z1118,(R (R Z4971 u15 15) u109 109),Z1118,Z1118⟩,⟨Z1977,Z5531,Z1977,Z1977⟩,⟨(R u57 Z2956 57),(R Z6626 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4337 u27 27) u91 91) u109 109),Z7703,(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5097 u27 27) u91 91) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,(R Z5750 u124 124),Z2225,Z2225⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R (R Z4746 u15 15) u78 78) u115 115),Z663,Z663⟩,⟨Z1544,Z5259,Z1544,Z1544⟩,⟨Z2610,Z6034,Z2610,Z2610⟩,⟨Z3581,Z7074,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,(R Z7376 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R Z4904 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),Z6402,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4081 u15 15) u106 106),(R (R Z7596 u30 30) u64 64),(R Z303 u15 15)⟩,⟨Z1143,(R (R Z5007 u15 15) u115 115),Z1143,Z1143⟩,⟨Z2022,(R Z5564 u109 109),Z2022,Z2022⟩,⟨Z3072,Z6716,Z3072,Z3072⟩⟩,⟨⟨Z493,Z4398,(R Z7733 u30 30),Z493⟩,⟨Z1328,Z5139,Z1328,Z1328⟩,⟨(R Z2268 u48 48),(R (R Z5782 u106 106) u115 115),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3412,Z6935,Z3412,Z3412⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4779 u78 78) u115 115),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5284,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u56 Z2679 56),Z6102,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3633,(R Z7118 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R Z7424 u30 30),(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4926 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2920 57),Z6458,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4129 u27 27) u91 91),(R Z7647 u30 30),(R u4 Z340 4)⟩,⟨Z1174,(R (R Z5030 u15 15) u109 109),Z1174,Z1174⟩,⟨(R u112 Z2065 112),(R Z5671 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6777,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4566 u106 106),(R (R Z7762 u30 30) u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1413 32),(R Z5171 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5825 u109 109) u124 124),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3451,Z6980,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5321 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),(R Z6168 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,(R Z7166 u64 64),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R (R Z7254 u30 30) u111 111),(R u1 Z13 1)⟩,⟨Z908,(R Z4853 u78 78),Z908,Z908⟩,⟨(R Z1764 u106 106),(R (R Z5374 u106 106) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2753,Z6270,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3884,Z7455,(R u1 Z186 1)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,(R (R Z5497 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u121 Z2944 121),(R Z6546 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R Z7685 u111 111),(R u1 Z389 1)⟩,⟨(R Z1231 u120 120),Z5071,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2194,(R Z5717 u109 109),Z2194,Z2194⟩,⟨(R Z3261 u111 111),Z6830,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4683 u124 124),(R Z7832 u64 64),(R Z620 u15 15)⟩,⟨Z1479,(R (R Z5221 u27 27) u91 91),Z1479,Z1479⟩,⟨Z2573,Z5982,Z2573,Z2573⟩,⟨Z3530,Z7042,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,Z7334,(R u65 Z33 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R (R Z4880 u78 78) u109 109) u124 124),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z1816 u115 115),(R Z5416 u124 124),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2789 117),Z6342,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z250,(R Z4016 u78 78),(R Z7526 u30 30),Z250⟩,⟨Z1123,(R Z4977 u15 15),Z1123,Z1123⟩,⟨Z1984,Z5540,Z1984,Z1984⟩,⟨Z2999,Z6646,Z2999,Z2999⟩⟩,⟨⟨Z447,(R (R (R Z4349 u27 27) u91 91) u115 115),Z7712,Z447⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R (R Z5756 u106 106) u115 115),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3357,(R (R Z6882 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z732,(R (R (R Z4753 u27 27) u78 78) u91 91),Z732,Z732⟩,⟨(R (R Z1552 u78 78) u96 96),Z5266,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2635,Z6050,Z2635,Z2635⟩,⟨Z3591,(R Z7081 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R (R Z7396 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4909 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5449 u27 27) u91 91) u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2869 56),Z6422,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z316,(R Z4088 u15 15),(R Z7633 u30 30),Z316⟩,⟨Z1153,(R (R Z5012 u15 15) u106 106),Z1153,Z1153⟩,⟨(R Z2027 u111 111),(R (R Z5578 u115 115) u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3078 u64 64),Z6736,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z520,Z4414,(R Z7743 u30 30),Z520⟩,⟨Z1334,Z5147,Z1334,Z1334⟩,⟨Z2310,(R (R Z5791 u109 109) u115 115),Z2310,Z2310⟩,⟨Z3418,(R Z6945 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4789 u78 78) u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1614 32),(R Z5298 u115 115),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2690,Z6122,Z2690,Z2690⟩,⟨Z3641,(R Z7127 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3861,(R Z7431 u111 111),(R u68 Z164 68)⟩,⟨(R u117 Z1053 117),(R (R Z4934 u15 15) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2927 57),Z6466,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4166,Z7653,(R u4 Z347 4)⟩,⟨Z1178,(R (R Z5042 u15 15) u115 115),Z1178,Z1178⟩,⟨(R u57 Z2086 57),Z5679,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u110 Z3200 110),Z6787,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4581 u106 106),(R Z7786 u64 64),(R u4 Z563 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5191 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R (R Z5831 u109 109) u115 115),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3470,Z6985,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R (R Z5326 u27 27) u91 91),Z1706,Z1706⟩,⟨(R u53 Z2732 53),(R Z6194 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3689,(R Z7187 u64 64),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R Z7275 u111 111),(R u1 Z18 1)⟩,⟨Z915,(R Z4858 u78 78),Z915,Z915⟩,⟨Z1776,(R Z5381 u106 106),Z1776,Z1776⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6290 u64 64),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3982 u78 78),(R Z7467 u64 64),(R u65 Z207 65)⟩,⟨Z1105,(R (R (R (R Z4961 u15 15) u27 27) u91 91) u115 115),Z1105,Z1105⟩,⟨(R u110 Z1961 110),(R (R (R Z5502 u27 27) u91 91) u115 115),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2948 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4314 u27 27) u91 91),(R Z7689 u30 30),(R u1 Z404 1)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨Z3317,(R Z6839 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u78 78),(R Z4722 u124 124),(R Z7842 u64 64),(R Z646 u78 78)⟩,⟨Z1495,(R Z5248 u106 106),Z1495,Z1495⟩,⟨Z2585,Z5998,Z2585,Z2585⟩,⟨Z3536,Z7056,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3784,(R Z7352 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4891 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R (R Z5422 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6354,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z270,(R (R Z4038 u78 78) u124 124),(R Z7566 u64 64),Z270⟩,⟨Z1127,(R Z4993 u15 15),Z1127,Z1127⟩,⟨Z2001,(R Z5545 u106 106),Z2001,Z2001⟩,⟨(R u57 Z3010 57),Z6666,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z461,(R (R (R Z4359 u27 27) u91 91) u124 124),(R Z7717 u64 64),Z461⟩,⟨(R Z1310 u30 30),Z5114,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2241 u111 111),(R (R (R Z5765 u106 106) u109 109) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3375,Z6904,Z3375,Z3375⟩⟩,⟨⟨Z737,(R (R Z4760 u78 78) u109 109),Z737,Z737⟩,⟨(R u32 Z1562 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2668,Z6074,Z2668,Z2668⟩,⟨Z3596,Z7093,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3831,Z7405,(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),(R (R Z4913 u15 15) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z6446 u64 64),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z328,(R (R Z4112 u15 15) u124 124),Z7638,Z328⟩,⟨Z1160,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1160,Z1160⟩,⟨(R u56 Z2033 56),(R Z5655 u109 109),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6745 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4506,(R Z7749 u30 30),(R Z540 u91 91)⟩,⟨Z1338,(R Z5156 u106 106),Z1338,Z1338⟩,⟨(R Z2320 u46 46),(R Z5802 u115 115),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3425,(R Z6961 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z4796 u78 78) u124 124),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5310 u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z6130 u30 30),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,⟨Z3647,(R Z7132 u30 30),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3868,Z7435,(R u68 Z168 68)⟩,⟨(R u117 Z1062 117),(R Z4940 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R (R Z5475 u27 27) u91 91),Z1924,Z1924⟩,⟨(R u121 Z2931 121),(R Z6490 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4210,(R Z7659 u64 64),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5049 u15 15) u115 115),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z5695 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3211,Z6795,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z577 68),Z4599,(R Z7796 u64 64),(R u68 Z577 68)⟩,⟨Z1447,Z5206,Z1447,Z1447⟩,⟨(R u112 Z2497 112),(R Z5855 u115 115),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3488,(R Z6991 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z882,(R (R Z4818 u78 78) u109 109),Z882,Z882⟩,⟨Z1726,Z5354,Z1726,Z1726⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,(R Z7201 u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,(R (R Z7291 u64 64) u111 111),(R u65 Z24 65)⟩,⟨Z930,(R (R (R Z4865 u78 78) u106 106) u124 124),Z930,Z930⟩,⟨Z1789,Z5389,Z1789,Z1789⟩,⟨(R u53 Z2761 53),Z6302,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7488 u64 64),(R u65 Z214 65)⟩,⟨Z1114,(R Z4967 u15 15),Z1114,Z1114⟩,⟨Z1966,(R Z5524 u109 109),Z1966,Z1966⟩,⟨(R u57 Z2952 57),Z6606,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4329 u27 27) u91 91) u106 106),(R Z7695 u30 30),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5092 u27 27) u91 91) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2217,(R (R Z5729 u109 109) u124 124),Z2217,Z2217⟩,⟨Z3333,(R Z6846 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4741 u15 15) u78 78) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1499,(R Z5253 u115 115),Z1499,Z1499⟩,⟨Z2606,(R Z6018 u111 111),Z2606,Z2606⟩,⟨Z3563,(R Z7067 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3791,(R (R Z7361 u30 30) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4897 u78 78) u115 115),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),Z6377,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4061 u15 15) u27 27) u91 91),(R Z7577 u64 64),(R Z279 u78 78)⟩,⟨Z1132,(R (R Z5002 u15 15) u106 106),Z1132,Z1132⟩,⟨Z2009,(R Z5551 u109 109),Z2009,Z2009⟩,⟨(R (R (R Z3050 u91 91) u115 115) u124 124),(R Z6686 u64 64),(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R (R Z3050 u91 91) u115 115) u124 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4365 u27 27) u91 91),(R Z7724 u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R Z5130 u109 109),Z1316,Z1316⟩,⟨Z2258,(R (R Z5776 u106 106) u124 124),Z2258,Z2258⟩,⟨Z3384,(R Z6916 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z745,(R (R (R Z4769 u27 27) u78 78) u91 91),Z745,Z745⟩,⟨Z1595,Z5279,Z1595,Z1595⟩,⟨(R u56 Z2673 56),(R Z6090 u111 111),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3617,(R Z7108 u30 30),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3837,(R Z7413 u30 30),(R u4 Z155 4)⟩,⟨Z1023,(R Z4920 u15 15),Z1023,Z1023⟩,⟨Z1871,(R (R (R Z5459 u27 27) u91 91) u115 115),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R Z6454 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z333,(R Z4120 u15 15),(R Z7643 u30 30),Z333⟩,⟨Z1164,(R Z5023 u15 15),Z1164,Z1164⟩,⟨(R u56 Z2046 56),Z5662,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3158,Z6767,Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z4541 u124 124),(R (R Z7756 u30 30) u111 111),Z546⟩,⟨(R u32 Z1405 32),Z5163,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2412,(R Z5809 u115 115),Z2412,Z2412⟩,⟨Z3441,(R Z6972 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1666 1),(R (R Z5316 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2722 53),Z6150,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,(R Z7144 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3876,(R Z7444 u30 30),(R u68 Z172 68)⟩,⟨(R u117 Z1069 117),(R Z4946 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1940,(R (R Z5480 u27 27) u91 91),Z1940,Z1940⟩,⟨(R u121 Z2935 121),Z6502,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4230,(R Z7670 u111 111),(R u68 Z371 68)⟩,⟨(R u32 Z1196 32),Z5057,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2138,(R Z5706 u124 124),Z2138,Z2138⟩,⟨(R Z3235 u64 64),Z6818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4609 u124 124),Z7810,(R u68 Z586 68)⟩,⟨(R Z1470 u30 30),(R (R Z5211 u27 27) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z5866 u115 115) u124 124),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3496,Z7017,Z3496,Z3496⟩⟩,⟨⟨Z890,(R (R Z4839 u78 78) u106 106),Z890,Z890⟩,⟨Z1736,Z5362,Z1736,Z1736⟩,⟨(R u117 Z2743 117),Z6234,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3713,Z7229,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
