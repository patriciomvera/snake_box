import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s15805 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17181409403) (lf 155655) (lf 155655)) (node (lf 104465417232526) (lf 87967239110688) (lf 104465417232526) (lf 104465417232526)) (lf 135255433986214) (lf 17046683655)) (node (node (lf 42334217707533) (lf 7305586271203111387150) (lf 42334217707533) (lf 42334217707533)) (node (lf 855787295844221082) (lf 140750777450566) (lf 855787295844221082) (lf 855787295844221082)) (lf 208915598884980) (lf 1144001175227039774)) (node (node (lf 118208171532435) (lf 6789122476433113088020) (lf 118208171532435) (lf 118208171532435)) (lf 1646665) (lf 3309881) (lf 1035923580129165358)) (node (node (lf 1318945) (lf 87971265642528) (lf 1318945) (lf 1318945)) (lf 52232775720983) (lf 3359091) (lf 126452159529036))) (node (node (node (lf 1597603) (lf 792718206208180236) (lf 1597603) (lf 1597603)) (node (lf 12148170915) (lf 990888686185218086) (lf 12148170915) (lf 12148170915)) (lf 7449927727) (lf 139646432886812)) (node (node (lf 1140973581) (lf 990879888481452046) (lf 1140973581) (lf 1140973581)) (node (lf 34638576148511) (lf 120959567265862) (lf 34638576148511) (lf 34638576148511)) (lf 3416479) (lf 126454441230366)) (node (node (lf 10268893333) (lf 140750106034196) (lf 10268893333) (lf 10268893333)) (lf 6107537483) (lf 3260741) (lf 102261292744758)) (node (node (lf 98967120789636) (lf 140749837647928) (lf 98967120789636) (lf 98967120789636)) (lf 1549287205854838808) (lf 3408255) (lf 1144027563506499662))) (node (node (node (lf 1368199) (lf 7231862344203410636812) (lf 1368199) (lf 1368199)) (node (lf 103915996881045) (lf 1153022671488221232) (lf 103915996881045) (lf 103915996881045)) (lf 811059) (lf 8322236444)) (node (node (lf 792721505079378060) (lf 972880883135217678) (lf 792721505079378060) (lf 792721505079378060)) (lf 4228325409) (lf 3211543) (lf 113258019799084)) (node (node (lf 102265185853578) (lf 846764700942467094) (lf 102265185853578) (lf 102265185853578)) (lf 5839167571) (lf 3375445) (lf 117656066375734)) (node (node (lf 3825606697) (lf 120960775831640) (lf 3825606697) (lf 3825606697)) (lf 52232909938719) (lf 1144001175226662919) (lf 8322318426))) (node (node (node (lf 1384581) (lf 7969849200743446724620) (lf 1384581) (lf 1384581)) (node (lf 101716906541208) (lf 882808893406216248) (lf 101716906541208) (lf 101716906541208)) (lf 16443416757) (lf 927828389891850270)) (node (node (lf 117110136283283) (lf 1153049057485979662) (lf 117110136283283) (lf 117110136283283)) (lf 109964384813188) (lf 3227941) (lf 837765194913890350)) (node (node (lf 52231030431767) (lf 140750106050582) (lf 52231030431767) (lf 52231030431767)) (lf 121510330785941) (lf 3514795) (lf 12482986042)) (node (node (lf 24741897609229) (lf 990893083829141536) (lf 24741897609229) (lf 24741897609229)) (lf 17181671584) (lf 13825531982) (lf 103364831240224)))) (node (node (node (node (lf 548875) (lf 5903624713299868942348) (lf 548875) (lf 548875)) (node (lf 3288719405) (lf 120957017243680) (lf 3288719405) (lf 3288719405)) (lf 15638257865) (lf 10603446300)) (node (node (lf 9664831620) (lf 8559964868217642598414) (lf 9664831620) (lf 9664831620)) (node (lf 12685099188) (lf 140751985410136) (lf 12685099188) (lf 12685099188)) (lf 2089087) (lf 927828392979054622)) (node (node (lf 963857191877664902) (lf 846767999343181844) (lf 963857191877664902) (lf 963857191877664902)) (lf 5973286981) (lf 3473723) (lf 12080037940)) (node (node (lf 10805829777) (lf 1044923084815794208) (lf 10805829777) (lf 10805829777)) (lf 119311441748119) (lf 3449251) (lf 116562057658446))) (node (node (node (lf 303109) (lf 972862191303327756) (lf 303109) (lf 303109)) (node (lf 1482805) (lf 891816091453014054) (lf 1482805) (lf 1482805)) (lf 1908913) (lf 963883575726948380)) (node (node (lf 2214731789) (lf 7305658328797149446158) (lf 2214731789) (lf 2214731789)) (node (lf 69823216672815) (lf 1044953867785797712) (lf 69823216672815) (lf 69823216672815)) (lf 3178761) (lf 1144001175227432990)) (node (node (lf 10805780629) (lf 1153025968144105492) (lf 10805780629) (lf 10805780629)) (lf 1495237412451287052) (lf 3211591) (lf 113254932774966)) (node (node (lf 783718705347707014) (lf 14765490330) (lf 783718705347707014) (lf 783718705347707014)) (lf 14564384921) (lf 3539327) (lf 126458065109076))) (node (node (node (lf 204817) (lf 990888684440387596) (lf 204817) (lf 204817)) (node (lf 9002857885867424759956) (lf 103365904941104) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2007251) (lf 1015836)) (node (node (lf 10403094675) (lf 855762000834707470) (lf 10403094675) (lf 10403094675)) (lf 175926021586976) (lf 3326231) (lf 1144031961552699436)) (node (node (lf 156132798865420) (lf 1153009475603660822) (lf 156132798865420) (lf 156132798865420)) (lf 14295916739) (lf 3211609) (lf 819254)) (node (node (lf 11879653543) (lf 127558114033768) (lf 11879653543) (lf 11879653543)) (lf 69825364418639) (lf 954862082686615559) (lf 17046683738))) (node (node (node (lf 1384601) (lf 76972122832908) (lf 1384601) (lf 1384601)) (node (lf 12416516248) (lf 103366441812024) (lf 12416516248) (lf 12416516248)) (lf 8523800631) (lf 10603642910)) (node (node (lf 7822230218758660702340) (lf 990874391325884436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 98530627489893313900199942) (lf 3309863) (lf 11677564974)) (node (node (lf 88521357615247) (lf 891795195900248086) (lf 88521357615247) (lf 88521357615247)) (lf 134704738771093) (lf 3408231) (lf 139650460008506)) (node (node (lf 1433647) (lf 972880884343177248) (lf 1433647) (lf 1433647)) (lf 811075) (lf 14362386518) (lf 140749300326448)))) (node (node (node (node (lf 1204357) (lf 666609716033650700) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 8560081973902582349860) (lf 11879702673) (lf 11879702673)) (lf 909387) (lf 11677319196)) (node (node (lf 81605370723245044590043142) (lf 120956614983694) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 4228341815) (lf 140753059151976) (lf 4228341815) (lf 4228341815)) (lf 14093884496544365527102) (lf 117658348077086)) (node (node (lf 3825410071) (lf 7969822183543728963604) (lf 3825410071) (lf 3825410071)) (lf 7047159881) (lf 3375425) (lf 117659824472116)) (node (node (lf 12013838499) (lf 140748629688358) (lf 12013838499) (lf 12013838499)) (lf 118211661586583) (lf 3391869) (lf 9371909873022863589454))) (node (node (node (lf 1351813) (lf 140747824267276) (lf 1351813) (lf 1351813)) (node (lf 101716973740197) (lf 990896382766727206) (lf 101716973740197) (lf 101716973740197)) (lf 974965) (lf 14227767324)) (node (node (lf 5436088337) (lf 990888684574605326) (lf 5436088337) (lf 5436088337)) (lf 140200551866543) (lf 3293449) (lf 113254932594732)) (node (node (lf 14563942553) (lf 103364429004822) (lf 14563942553) (lf 14563942553)) (lf 52232238784527) (lf 3375437) (lf 8322121782)) (node (node (lf 1384489) (lf 104463940173886) (lf 1384489) (lf 1384489)) (lf 12765696389844703002698) (lf 86870478733342) (lf 14362034262))) (node (node (node (lf 598041) (lf 990893082486964236) (lf 598041) (lf 598041)) (node (lf 34638441930791) (lf 1153025970023153712) (lf 34638441930791) (lf 34638441930791)) (lf 1728691) (lf 86867458752542)) (node (node (lf 12013723795) (lf 1153030365788028942) (lf 12013723795) (lf 12013723795)) (lf 13356277955) (lf 3490077) (lf 17046683692)) (node (node (lf 18144022421519) (lf 792716004097916950) (lf 18144022421519) (lf 18144022421519)) (lf 963886882651390098) (lf 3359067) (lf 139646433460278)) (node (node (lf 12416524453) (lf 846768000148488224) (lf 12416524453) (lf 12416524453)) (lf 12913288357382309134366) (lf 442373) (lf 15436054630))) (node (node (node (lf 1138699) (lf 140746884366348) (lf 1138699) (lf 1138699)) (node (lf 1414197357364863026) (lf 990910677626060856) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 17114783959) (lf 102265185058846)) (node (node (lf 47832447049751) (lf 828747003764080660) (lf 47832447049751) (lf 47832447049751)) (lf 127008023060679) (lf 3408175) (lf 927837189072076846)) (node (node (lf 105014166282383) (lf 1044917583902130198) (lf 105014166282383) (lf 105014166282383)) (lf 9003002018649834406084) (lf 3359083) (lf 1144027563506122828)) (node (node (lf 34637770711055) (lf 140750106132512) (lf 34637770711055) (lf 34637770711055)) (lf 13134604253569890156580) (lf 1089636) (lf 107764756799556)))) (node (node (node (node (lf 1335435) (lf 675616916227932172) (lf 1335435) (lf 1335435)) (node (lf 3959873587) (lf 855787294299766820) (lf 3959873587) (lf 3959873587)) (lf 614443) (lf 6040240156)) (node (node (lf 7600770206283894702214) (lf 6789122473134578204686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228309023) (lf 972885277557784644) (lf 4228309023) (lf 4228309023)) (lf 17181958334) (lf 86869740830750)) (node (node (lf 5972893717) (lf 972880883537870868) (lf 5972893717) (lf 5972893717)) (lf 14564270277) (lf 3424579) (lf 139650057355316)) (node (node (lf 88253503491431971867082756) (lf 140749300777008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1108004270019068054) (lf 3506557) (lf 126457662455886))) (node (node (node (lf 319495) (lf 720652911562194956) (lf 319495) (lf 319495)) (node (lf 103916265447589) (lf 846777896827027504) (lf 103916265447589) (lf 103916265447589)) (lf 974947) (lf 117656066375708)) (node (node (lf 11879456911) (lf 7010591488410552565774) (lf 11879456911) (lf 11879456911)) (lf 139650796044462) (lf 3260687) (lf 139646432886828)) (node (node (lf 102815008776331) (lf 140747824349206) (lf 102815008776331) (lf 102815008776331)) (lf 13893157006) (lf 3211601) (lf 13825065014)) (node (node (lf 7046766631) (lf 120959567872070) (lf 7046766631) (lf 7046766631)) (lf 12765696389844703002698) (lf 1035914784774340638) (lf 14362312790))) (node (node (node (lf 1384583) (lf 103363489021964) (lf 1384583) (lf 1384583)) (node (lf 93696104730988573316399126) (lf 1153040263674527792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8389566549) (lf 783713204902936606)) (node (node (lf 1220629) (lf 1153040261392826382) (lf 1220629) (lf 1220629)) (lf 55531042086981) (lf 3211553) (lf 95663551856686)) (node (node (lf 52229017165839) (lf 855787293360242710) (lf 52229017165839) (lf 52229017165839)) (lf 12544308436063486623812) (lf 3490139) (lf 113262180548666)) (node (node (lf 15637881001) (lf 1153018272367902752) (lf 15637881001) (lf 15637881001)) (lf 17248755873) (lf 12482723847) (lf 103363623280654))) (node (node (node (lf 10403045515) (lf 6124994650483552600078) (lf 10403045515) (lf 10403045515)) (node (lf 105016045559987) (lf 104466221875262) (lf 105016045559987) (lf 105016045559987)) (lf 1040507) (lf 963857187447865374)) (node (node (lf 84023517546408279848181766) (lf 120956615032852) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 7896134315035445444742) (lf 3375413) (lf 1035923578652672046)) (node (node (lf 105014031999119) (lf 828750302701617184) (lf 105014031999119) (lf 105014031999119)) (lf 9003002017000365523092) (lf 3506539) (lf 737356)) (node (node (lf 105015240155279) (lf 855771896439357472) (lf 105015240155279) (lf 105015240155279)) (lf 128108608413863) (lf 1015813) (lf 14765490275))))) (node (node (node (node (node (lf 548871) (lf 5903597691702104670220) (lf 548871) (lf 548871)) (node (lf 104465350049934) (lf 1044923081460154400) (lf 104465350049934) (lf 104465350049934)) (lf 1908841) (lf 927828389891653660)) (node (node (lf 42334217805837) (lf 7969669057857863204878) (lf 42334217805837) (lf 42334217805837)) (node (lf 104466222637210) (lf 17181409360) (lf 104466222637210) (lf 104466222637210)) (lf 208915598884980) (lf 927828390697353246)) (node (node (lf 711652314142883974) (lf 846764700808249364) (lf 711652314142883974) (lf 711652314142883974)) (lf 5436416071) (lf 3359035) (lf 11677958190)) (node (node (lf 2214846493) (lf 972865490777735200) (lf 2214846493) (lf 2214846493)) (lf 48934106488855) (lf 3424627) (lf 1015884))) (node (node (node (lf 7158066364012550996100) (lf 828747003227209740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 792724800190939174) (lf 12148170899) (lf 12148170899)) (lf 8523735119) (lf 12482723868)) (node (node (lf 2214731791) (lf 8560009904213916385294) (lf 2214731791) (lf 2214731791)) (node (lf 69823216705591) (lf 140750776565830) (lf 69823216705591) (lf 69823216705591)) (lf 3514795) (lf 1035914784036143134)) (node (node (lf 10805780631) (lf 855765298430066708) (lf 10805780631) (lf 10805780631)) (lf 6107553867) (lf 3293509) (lf 12482723894)) (node (node (lf 1368103) (lf 104466222366782) (lf 1368103) (lf 1368103)) (lf 1549287205720621080) (lf 3441023) (lf 117661971955796))) (node (node (node (lf 1630343) (lf 738667311011233804) (lf 1630343) (lf 1630343)) (node (lf 134702322458773) (lf 103365904826416) (lf 134702322458773) (lf 134702322458773)) (lf 679987) (lf 139646433181724)) (node (node (lf 1204243) (lf 103363623239694) (lf 1204243) (lf 1204243)) (lf 4228259873) (lf 3227927) (lf 117653784674348)) (node (node (lf 102264984453258) (lf 7969714098252183502870) (lf 102264984453258) (lf 102264984453258)) (lf 6107603027) (lf 3424597) (lf 126450683035702)) (node (node (lf 7046832169) (lf 118757591335000) (lf 7046832169) (lf 7046832169)) (lf 69825364451407) (lf 5100634119) (lf 15435874394))) (node (node (node (lf 1253521) (lf 990896381021896716) (lf 1253521) (lf 1253521)) (node (lf 12416614568) (lf 103366441697336) (lf 12416614568) (lf 12416614568)) (lf 2023543) (lf 963857187447685150)) (node (node (lf 117110136316053) (lf 5903633724897170210836) (lf 117110136316053) (lf 117110136316053)) (lf 954873085387358340) (lf 3326245) (lf 102266258800686)) (node (node (lf 52231030431759) (lf 990896381692985366) (lf 52231030431759) (lf 52231030431759)) (lf 121510599237829) (lf 3375461) (lf 102262903619642)) (node (node (lf 26941055082509) (lf 1153022670414479392) (lf 26941055082509) (lf 26941055082509)) (lf 17181638816) (lf 963886877416013908) (lf 103365099675684)))) (node (node (node (node (lf 286739) (lf 6051198665889813790732) (lf 286739) (lf 286739)) (node (lf 3288703017) (lf 1044923081460269088) (lf 3288703017) (lf 3288703017)) (lf 15638257833) (lf 1144001175226662940)) (node (node (lf 43433863667727) (lf 1153003977508569102) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548474) (lf 14765490270) (lf 1548474) (lf 1548474)) (lf 14093884496544902529118) (lf 9371873817837565493278)) (node (node (lf 1253401) (lf 990888684977258516) (lf 1253401) (lf 1253401)) (lf 7047028805) (lf 3506491) (lf 113261777895476)) (node (node (lf 88521290481808) (lf 140748227035168) (lf 88521290481808) (lf 88521290481808)) (lf 135804250415303) (lf 3187075) (lf 9371900865823608832078))) (node (node (node (lf 565253) (lf 120956614967308) (lf 565253) (lf 565253)) (node (lf 31339638464533) (lf 103365233737766) (lf 31339638464533) (lf 31339638464533)) (lf 2105521) (lf 113255738097692)) (node (node (lf 3288473613) (lf 990883187016384526) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672799) (lf 14764720208) (lf 69823216672799) (lf 69823216672799)) (lf 3211529) (lf 95661135872044)) (node (node (lf 12416393365) (lf 120956211937300) (lf 12416393365) (lf 12416393365)) (lf 1695823) (lf 3227975) (lf 6040420406)) (node (node (lf 1035920284480454790) (lf 12617728094) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14564368585) (lf 1089543) (lf 14228095060))) (node (node (node (lf 335889) (lf 1153018271025725452) (lf 335889) (lf 335889)) (node (lf 9002839869819446395028) (lf 140750106263600) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2007219) (lf 17046683676)) (node (node (lf 12013707411) (lf 1153025967741452302) (lf 12013707411) (lf 12013707411)) (lf 1597507) (lf 3375389) (lf 8322236460)) (node (node (lf 156132597465100) (lf 738672808569372694) (lf 156132597465100) (lf 156132597465100)) (lf 14295916691) (lf 3227993) (lf 15435874358)) (node (node (lf 12416524455) (lf 17181671578) (lf 12416524455) (lf 12416524455)) (lf 52232641437727) (lf 12080685108) (lf 139646433460314))) (node (node (node (lf 1646745) (lf 140746884251660) (lf 1646745) (lf 1646745)) (node (lf 101716906541208) (lf 140750106329144) (lf 101716906541208) (lf 101716906541208)) (lf 7986798679) (lf 86869740535838)) (node (node (lf 954862087049461892) (lf 1153003977911222292) (lf 954862087049461892) (lf 954862087049461892)) (lf 98531217785703672605851654) (lf 3375405) (lf 95665833738286)) (node (node (lf 105014166282395) (lf 82469680971798) (lf 105014166282395) (lf 105014166282395)) (lf 134705007206597) (lf 3424615) (lf 1144016568390221882)) (node (node (lf 34637904994343) (lf 120958896832544) (lf 34637904994343) (lf 34637904994343)) (lf 811043) (lf 737285) (lf 140749300523056)))) (node (node (node (node (lf 1138823) (lf 693636815382560780) (lf 1138823) (lf 1138823)) (node (lf 97318457376912) (lf 846777896021721124) (lf 97318457376912) (lf 97318457376912)) (lf 909355) (lf 12080021532)) (node (node (lf 113810124972175) (lf 84671925567502) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341807) (lf 990899682912272446) (lf 4228341807) (lf 4228341807)) (lf 115457101795695841518534718) (lf 963857189998084126)) (node (node (lf 5972893719) (lf 990893083023835156) (lf 5972893719) (lf 5972893719)) (lf 13490512069) (lf 3408193) (lf 12080332852)) (node (node (lf 12013854883) (lf 103365905432624) (lf 12013854883) (lf 12013854883)) (lf 135804116066455) (lf 3416479) (lf 13825163342))) (node (node (node (lf 1613957) (lf 6493974566855176880140) (lf 1613957) (lf 1613957)) (node (lf 101716973740181) (lf 855775194974240806) (lf 101716973740181) (lf 101716973740181)) (lf 958563) (lf 1144030862041055260)) (node (node (lf 5436219409) (lf 792711606051405838) (lf 5436219409) (lf 5436219409)) (lf 140200551866527) (lf 3326217) (lf 6040240172)) (node (node (lf 14564139161) (lf 855768601662570518) (lf 14564139161) (lf 14564139161)) (lf 52232104501263) (lf 3457357) (lf 139646433067062)) (node (node (lf 2751782949) (lf 140750240301118) (lf 2751782949) (lf 2751782949)) (lf 1558312547588464722) (lf 927828393717252126) (lf 117656066408534))) (node (node (node (lf 79791760605869320014184452) (lf 103363488907276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638441930775) (lf 1153029268558086192) (lf 34638441930775) (lf 34638441930775)) (lf 135256306499762) (lf 86869740453918)) (node (node (lf 14161207443) (lf 120955809169422) (lf 14161207443) (lf 14161207443)) (lf 14161600707) (lf 3522845) (lf 139646433460268)) (node (node (lf 34636831121431) (lf 1153018271696814102) (lf 34636831121431) (lf 34636831121431)) (lf 1744981) (lf 3391835) (lf 12482871354)) (node (node (lf 15637749925) (lf 792721500716531744) (lf 15637749925) (lf 15637749925)) (lf 17248788697) (lf 1089590) (lf 1144040757646032998))) (node (node (node (lf 1006739467) (lf 990873291411587086) (lf 1006739467) (lf 1006739467)) (node (lf 1414197357364863018) (lf 1153040264211398712) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 16577781975) (lf 837756400431480862)) (node (node (lf 84022336846697872777953286) (lf 103364428988436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 118211393151171) (lf 3457327) (lf 963865983809404974)) (node (node (lf 87421577519247) (lf 140747555454998) (lf 87421577519247) (lf 87421577519247)) (lf 8117540287063797563540) (lf 3391851) (lf 117653784674380)) (node (node (lf 91277957943850287122169894) (lf 855771895499833376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 108203214782563847118798918) (lf 819207) (lf 108864268427334)))) (node (node (node (node (lf 1597579) (lf 1153003977374351372) (lf 1597579) (lf 1597579)) (node (lf 3959840803) (lf 103365099634724) (lf 3959840803) (lf 3959840803)) (lf 13355992208999971373098) (lf 126450682740764)) (node (node (lf 7600842263877932630150) (lf 846764700405596174) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8523341879) (lf 1044942872669454404) (lf 8523341879) (lf 8523341879)) (lf 17114775742) (lf 1144001175227154462)) (node (node (lf 3825475609) (lf 120958896734228) (lf 3825475609) (lf 3825475609)) (lf 15638012101) (lf 3178821) (lf 102259682132022)) (node (node (lf 88255274414891845003001860) (lf 103366442303544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1108004270018969750) (lf 3539325) (lf 1035941172315209806))) (node (node (node (lf 581639) (lf 990879888347234316) (lf 581639) (lf 581639)) (node (lf 103916265447573) (lf 7231952435987167510576) (lf 103916265447573) (lf 103916265447573)) (lf 974931) (lf 1144031961552699420)) (node (node (lf 10805715085) (lf 1153022669206519822) (lf 10805715085) (lf 10805715085)) (lf 139650796044446) (lf 3195157) (lf 12482723884)) (node (node (lf 837756402512576650) (lf 6125039690877872898070) (lf 837756402512576650) (lf 837756402512576650)) (lf 12396576851988690042896) (lf 3244369) (lf 113258019799094)) (node (node (lf 3288670245) (lf 14765211728) (lf 3288670245) (lf 3288670245)) (lf 1810644) (lf 10604290078) (lf 139652339056726))) (node (node (node (lf 1646727) (lf 1044938477039058956) (lf 1646727) (lf 1646727)) (node (lf 3825655861) (lf 140752253747248) (lf 3825655861) (lf 3825655861)) (lf 8389566517) (lf 98966650126366)) (node (node (lf 83417800140907063963435012) (lf 120955809284110) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97926090784102505085681668) (lf 3277089) (lf 1035923578652377134)) (node (node (lf 52231030448159) (lf 103364159995926) (lf 52231030448159) (lf 52231030448159)) (lf 12544308434414017740820) (lf 3539291) (lf 927843786141843514)) (node (node (lf 3154485291) (lf 846777895753285664) (lf 3154485291) (lf 3154485291)) (lf 17181671640) (lf 6711508999) (lf 103364025933844))) (node (node (node (lf 1155085) (lf 6493929531958414721038) (lf 1155085) (lf 1155085)) (node (lf 105016045559963) (lf 140750240579646) (lf 105016045559963) (lf 105016045559963)) (lf 1007707) (lf 86867459014686)) (node (node (lf 84023517546408279781031942) (lf 84672328220692) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8486430125394151096454) (lf 3424565) (lf 11677679662)) (node (node (lf 720663361889681550) (lf 103364831690784) (lf 720663361889681550) (lf 720663361889681550)) (lf 9003002018649834291348) (lf 3539307) (lf 8322236492)) (node (node (lf 105015105872015) (lf 1153025968949411872) (lf 105015105872015) (lf 105015105872015)) (lf 135805189808295) (lf 1089660) (lf 12617277534))))) (node (node (node (node (node (lf 155659) (lf 639588118269378572) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 972865486751203360) (lf 1450033) (lf 1450033)) (lf 13282128667113555558440) (lf 86867458637852)) (node (node (lf 79174300680324) (lf 990874390923231246) (lf 79174300680324) (lf 79174300680324)) (node (lf 103366643826842) (lf 120960776110168) (lf 103366643826842) (lf 103366643826842)) (lf 25502392442) (lf 8486430102297896402974)) (node (node (lf 7895918115861830975622) (lf 720657309608706068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5973286983) (lf 3391803) (lf 139649654702126)) (node (node (lf 10625473221738958618640) (lf 120957017735200) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 52232641372183) (lf 3473779) (lf 17046683724))) (node (node (node (lf 106501) (lf 103364428922892) (lf 106501) (lf 106501)) (node (lf 12550824099) (lf 8560081975002093977638) (lf 12550824099) (lf 12550824099)) (lf 8523735087) (lf 622620)) (node (node (lf 3288473615) (lf 1153009475066789902) (lf 3288473615) (lf 3288473615)) (node (lf 69823216705583) (lf 120959567380550) (lf 69823216705583) (lf 69823216705583)) (lf 3547567) (lf 10604216350)) (node (node (lf 12416393367) (lf 7969849205141493235732) (lf 12416393367) (lf 12416393367)) (lf 44535388872717) (lf 3342661) (lf 102262903357494)) (node (node (lf 56628540203047) (lf 12617728080) (lf 56628540203047) (lf 56628540203047)) (lf 14564384981) (lf 3473791) (lf 14227816532))) (node (node (node (lf 204807) (lf 846767998806310924) (lf 204807) (lf 204807)) (node (lf 6936804533563976614036) (lf 972880885416919088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 111830139851395718072385586) (lf 819228)) (node (node (lf 1543675923) (lf 140750105985038) (lf 1543675923) (lf 1543675923)) (lf 3825606689) (lf 3277079) (lf 14362001452)) (node (node (lf 18143888187405) (lf 990879889018322966) (lf 18143888187405) (lf 18143888187405)) (lf 6107619411) (lf 3473749) (lf 737334)) (node (node (lf 7046897705) (lf 140751985131608) (lf 7046897705) (lf 7046897705)) (lf 52232909873183) (lf 1089580) (lf 126452159529050))) (node (node (node (lf 1384593) (lf 855760901323079692) (lf 1384593) (lf 1384593)) (node (lf 12416614552) (lf 972880885953790008) (lf 12416614552) (lf 12416614552)) (lf 8523800679) (lf 86867458834462)) (node (node (lf 810731505810817156) (lf 846759203250028564) (lf 810731505810817156) (lf 810731505810817156)) (lf 1630279) (lf 3227943) (lf 837765196524503086)) (node (node (lf 10551960982613844549654) (lf 1153025968278323222) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 121510599237781) (lf 3424613) (lf 126456320278586)) (node (node (lf 1351106279510458380) (lf 882808891795603488) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 827491) (lf 14228168788) (lf 103365233893414)))) (node (node (node (node (lf 77978150488493595035746308) (lf 846758103201513484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215841098488869093392) (lf 140748226543648) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128108541313192) (lf 360476)) (node (node (lf 81604190059559036492267526) (lf 720660612304338958) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1548468) (lf 17181671612) (lf 1548468) (lf 1548468)) (lf 14093884496544902529086) (lf 116558836432926)) (node (node (lf 1677910037) (lf 1153018271562596372) (lf 1677910037) (lf 1677910037)) (lf 5973352521) (lf 3522875) (lf 116560312827956)) (node (node (lf 2617548835) (lf 120957286170660) (lf 2617548835) (lf 2617548835)) (lf 119311441649815) (lf 3219847) (lf 117661569302606))) (node (node (node (lf 1155205) (lf 84671791349772) (lf 1155205) (lf 1155205)) (node (lf 11363716797751741530148) (lf 972880884745830438) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 17248886961) (lf 13825064988)) (node (node (lf 5435957261) (lf 747675609777618958) (lf 5435957261) (lf 5435957261)) (node (lf 69823216607263) (lf 17180639312) (lf 69823216607263) (lf 69823216607263)) (lf 3227913) (lf 1035923578652311596)) (node (node (lf 14563877013) (lf 140747421237268) (lf 14563877013) (lf 14563877013)) (lf 52232238784583) (lf 3260743) (lf 126450682921014)) (node (node (lf 1035923583082487942) (lf 17181409434) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14564368537) (lf 1105948) (lf 139652204838996))) (node (node (node (lf 598033) (lf 846777894411108364) (lf 598033) (lf 598033)) (node (lf 9002857884217955877012) (lf 990896383437815856) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 2023635) (lf 139646433460252)) (node (node (lf 14161191059) (lf 1153029266276384782) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 3391773) (lf 139646433181740)) (node (node (lf 1279039888305586188) (lf 747680007824130070) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14430134467) (lf 3277145) (lf 1015862)) (node (node (lf 15637749927) (lf 17181130846) (lf 15637749927) (lf 15637749927)) (lf 69825364418591) (lf 12080021511) (lf 1015908))) (node (node (node (lf 1646761) (lf 972854491634925580) (lf 1646761) (lf 1646761)) (node (lf 1531963) (lf 990896383974686776) (lf 1531963) (lf 1531963)) (lf 7986667575) (lf 1144001175226859550)) (node (node (lf 954862087250813060) (lf 747682210471264276) (lf 954862087250813060) (lf 954862087250813060)) (lf 98531217821732469624815622) (lf 3391789) (lf 927837186790375470)) (node (node (lf 88521357582479) (lf 972859989193064470) (lf 88521357582479) (lf 88521357582479)) (lf 121510330671253) (lf 3457383) (lf 963883575726948428)) (node (node (lf 26941189316623) (lf 103364831199264) (lf 26941189316623) (lf 26941189316623)) (lf 57731139018789) (lf 1089626) (lf 103366441852984)))) (node (node (node (node (lf 1204359) (lf 846759202713157644) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 7231952429390097743908) (lf 1466419) (lf 1466419)) (lf 811083) (lf 113254932594716)) (node (node (lf 113811198828687) (lf 140747824283662) (lf 113811198828687) (lf 113811198828687)) (node (lf 8523341883) (lf 120959030509630) (lf 8523341883) (lf 8523341883)) (lf 17181958390) (lf 9371909846634584522782)) (node (node (lf 2214797333) (lf 855787293226024980) (lf 2214797333) (lf 2214797333)) (lf 14564270279) (lf 3522881) (lf 98964368736308)) (node (node (lf 55528357437477) (lf 120958091477040) (lf 55528357437477) (lf 55528357437477)) (lf 1108004270019068102) (lf 3441021) (lf 113258019897422))) (node (node (node (lf 122887) (lf 846764700271378444) (lf 122887) (lf 122887)) (node (lf 103915996995749) (lf 1153030367398641702) (lf 103915996995749) (lf 103915996995749)) (lf 958547) (lf 117653784674332)) (node (node (lf 9731956877) (lf 1153018271159943182) (lf 9731956877) (lf 9731956877)) (lf 140200551768223) (lf 3162383) (lf 442412)) (node (node (lf 7969822190145161576596) (lf 120956615049238) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1695942) (lf 3490125) (lf 113255738097718)) (node (node (lf 3288670247) (lf 120959433654340) (lf 3288670247) (lf 3288670247)) (lf 1558312547588464714) (lf 954849991347306526) (lf 1144031961552732246))) (node (node (node (lf 1187975) (lf 972880883000999948) (lf 1187975) (lf 1187975)) (node (lf 31339772698647) (lf 1153030368069730352) (lf 31339772698647) (lf 31339772698647)) (lf 2007157) (lf 1144001175226777630)) (node (node (lf 12013756563) (lf 140747018469390) (lf 12013756563) (lf 12013756563)) (lf 115462010077379) (lf 3522847) (lf 95662612332590)) (node (node (lf 52229017165847) (lf 846777895082197014) (lf 52229017165847) (lf 52229017165847)) (lf 46734814781461) (lf 3440987) (lf 1144016568389828666)) (node (node (lf 12416589993) (lf 990888685782564896) (lf 12416589993) (lf 12416589993)) (lf 14832836769) (lf 442375) (lf 17046683772))) (node (node (node (lf 9597722763) (lf 1153002877996924942) (lf 9597722763) (lf 9597722763)) (node (lf 1414197357163462698) (lf 140749837156408) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 139654554501334) (lf 9371783745845017919518)) (node (node (lf 84023517438318590189256710) (lf 84672328106004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 127008023044291) (lf 3178801) (lf 117659421818926)) (node (node (lf 105014032031895) (lf 747685509408800800) (lf 105014032031895) (lf 105014032031895)) (lf 9003002018649834406036) (lf 3441003) (lf 14362001484)) (node (node (lf 105015240155303) (lf 7969849211738563002400) (lf 105015240155303) (lf 105015240155303)) (lf 108203214782563297027211302) (lf 15436128358) (lf 12617277520)))) (node (node (node (node (lf 1335443) (lf 720660612170121228) (lf 1335443) (lf 1335443)) (node (lf 3959840787) (lf 140750106165284) (lf 3959840787) (lf 3959840787)) (lf 8523735143) (lf 442396)) (node (node (lf 7600842271574581174406) (lf 720654011073822734) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8523341871) (lf 8560262135479863541828) (lf 8523341871) (lf 8523341871)) (lf 2105599) (lf 10604019742)) (node (node (lf 5972959257) (lf 103364025892884) (lf 5972959257) (lf 5972959257)) (lf 15638143177) (lf 3195205) (lf 927843783054671926)) (node (node (lf 92370051022980) (lf 120958628347960) (lf 92370051022980) (lf 92370051022980)) (lf 1777753) (lf 3359103) (lf 13825441870))) (node (node (node (lf 1171591) (lf 720652912501719052) (lf 1171591) (lf 1171591)) (node (lf 101716973625493) (lf 990893084902883376) (lf 101716973625493) (lf 101716973625493)) (lf 974899) (lf 126450683035676)) (node (node (lf 11879456909) (lf 855787292823371790) (lf 11879456909) (lf 11879456909)) (lf 139650795946142) (lf 3326229) (lf 8322121772)) (node (node (lf 86871821664394) (lf 6493974572352735019030) (lf 86871821664394) (lf 86871821664394)) (lf 1513254010252492816) (lf 3260753) (lf 14227767350)) (node (node (lf 3825541157) (lf 10335535184) (lf 3825541157) (lf 3825541157)) (lf 52232909938767) (lf 10604306462) (lf 1144031961553010774))) (node (node (node (lf 1187973) (lf 140750105968652) (lf 1187973) (lf 1187973)) (node (lf 31339772813353) (lf 140749300285488) (lf 31339772813353) (lf 31339772813353)) (lf 7852564565) (lf 837756396002263070)) (node (node (lf 83418980732527781374738436) (lf 1044913185855619086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97926681079912863791333380) (lf 3178789) (lf 11677384750)) (node (node (lf 34636696838159) (lf 972880883672088598) (lf 34636696838159) (lf 34636696838159)) (lf 119311307530389) (lf 3277151) (lf 117660227125306)) (node (node (lf 3959791659) (lf 7010591498306157215776) (lf 3959791659) (lf 3959791659)) (lf 14765719712) (lf 622597) (lf 103364160151574))) (node (node (node (lf 15944059559947) (lf 6789077437138304417806) (lf 15944059559947) (lf 15944059559947)) (node (lf 103916399648923) (lf 120959433932868) (lf 103916399648923) (lf 103916399648923)) (lf 1007675) (lf 10603823134)) (node (node (lf 118207768879251) (lf 1044919785878257684) (lf 118207768879251) (lf 118207768879251)) (lf 8486466154191170060422) (lf 3408183) (lf 95665833852974)) (node (node (lf 855771900802187414) (lf 855771900465889312) (lf 855771900802187414) (lf 855771900802187414)) (lf 1761367) (lf 3285391) (lf 139646433181772)) (node (node (lf 104465417232550) (lf 882793494203629600) (lf 104465417232550) (lf 104465417232550)) (lf 135255501365446) (lf 1015815) (lf 127555966140515))))) (node (node (node (node (node (lf 286731) (lf 990869992742436876) (lf 286731) (lf 286731)) (node (lf 26941189365801) (lf 8560262115688654241824) (lf 26941189365801) (lf 26941189365801)) (lf 1621353597059530792) (lf 1035914782559158300)) (node (node (lf 9463480452) (lf 675618015739559950) (lf 9463480452) (lf 9463480452)) (node (lf 104466155454618) (lf 118759873036376) (lf 104466155454618) (lf 104466155454618)) (lf 208915598884980) (lf 113260301500446)) (node (node (lf 963853893275631750) (lf 7969714097152671875092) (lf 963853893275631750) (lf 963853893275631750)) (lf 5436416069) (lf 3440955) (lf 1144009971320455214)) (node (node (lf 10805829785) (lf 87971265757216) (lf 10805829785) (lf 10805829785)) (lf 119311441748167) (lf 3252619) (lf 139646433460300))) (node (node (node (lf 172037) (lf 84671791235084) (lf 172037) (lf 172037)) (node (lf 12550824083) (lf 8560118003799113007142) (lf 12550824083) (lf 12550824083)) (lf 2105577) (lf 8322121756)) (node (node (lf 5435957263) (lf 1153011674090078222) (lf 5435957263) (lf 5435957263)) (node (lf 69823216705567) (lf 140750776680518) (lf 69823216705567) (lf 69823216705567)) (lf 3383707) (lf 139648580960286)) (node (node (lf 14563877015) (lf 990896381558767636) (lf 14563877015) (lf 14563877015)) (lf 1495239061920104516) (lf 3162439) (lf 1144016568389681206)) (node (node (lf 88858040197222780681601030) (lf 118759873527896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14564384969) (lf 3506559) (lf 14227898452))) (node (node (node (lf 598023) (lf 792710505600253964) (lf 598023) (lf 598023)) (node (lf 9002857885867424759972) (lf 120958896963632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2023669) (lf 15435874332)) (node (node (lf 10134659219) (lf 990896381156114446) (lf 10134659219) (lf 10134659219)) (lf 175926021652528) (lf 3293463) (lf 117656066375724)) (node (node (lf 156132798865428) (lf 8560009908611962896406) (lf 156132798865428) (lf 156132798865428)) (lf 14430150867) (lf 3178841) (lf 8322236470)) (node (node (lf 11342766245) (lf 14765211742) (lf 11342766245) (lf 11342766245)) (lf 69825364451359) (lf 11678031918) (lf 1015898))) (node (node (node (lf 1646737) (lf 1153025967607234572) (lf 1646737) (lf 1646737)) (node (lf 101716906541208) (lf 120958897029176) (lf 101716906541208) (lf 101716906541208)) (lf 8523800663) (lf 1035914782559354910)) (node (node (lf 954846693886673028) (lf 7969669061156398088212) (lf 954846693886673028) (lf 954846693886673028)) (lf 56630687948871) (lf 3260711) (lf 1035923578652557358)) (node (node (lf 88521357615255) (lf 882787996645490710) (lf 88521357615255) (lf 88521357615255)) (lf 119311307415701) (lf 3457381) (lf 12483264570)) (node (node (lf 1351104630041640972) (lf 103364831084576) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 843875) (lf 14227767303) (lf 103365904982064)))) (node (node (node (node (lf 1138821) (lf 7010429357724455305228) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 6789194542823244169252) (lf 11879702697) (lf 11879702697)) (lf 909411) (lf 95661135872028)) (node (node (lf 81605370651179753903570950) (lf 855768601125699598) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1564735) (lf 17181409374) (lf 1564735) (lf 1564735)) (lf 14093884496544902398014) (lf 963857187716382750)) (node (node (lf 2214797335) (lf 846777894947979284) (lf 2214797335) (lf 2214797335)) (lf 7047094345) (lf 3350935) (lf 963869282344288308)) (node (node (lf 11208532131) (lf 120957420388390) (lf 11208532131) (lf 11208532131)) (lf 135804250415255) (lf 3375485) (lf 963883578277150798))) (node (node (node (lf 1220741) (lf 1044919785341386764) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741530132) (lf 140750106181670) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 17181769904) (lf 1144027563506122780)) (node (node (lf 3288604689) (lf 1153012773601722382) (lf 3288604689) (lf 3288604689)) (node (lf 105015911243935) (lf 120960775340120) (lf 105015911243935) (lf 105015911243935)) (lf 3260681) (lf 95665833492524)) (node (node (lf 12416458905) (lf 720660612841209878) (lf 12416458905) (lf 12416458905)) (lf 44535523106831) (lf 3342663) (lf 622646)) (node (node (lf 1035923583015338118) (lf 120959031001150) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 977398781112287384) (lf 783713205641134110) (lf 117654455795798))) (node (node (node (lf 335897) (lf 7231952416195958210572) (lf 335897) (lf 335897)) (node (lf 9002857885867424645268) (lf 855780692532379696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2023603) (lf 927828389891768350)) (node (node (lf 10403111059) (lf 990900779202691086) (lf 10403111059) (lf 10403111059)) (lf 97322144410151951708749891) (lf 3473693) (lf 1015852)) (node (node (lf 1302559) (lf 1153012774138593302) (lf 1302559) (lf 1302559)) (lf 14430134419) (lf 3342681) (lf 17046683702)) (node (node (lf 11879653541) (lf 140753058873448) (lf 11879653541) (lf 11879653541)) (lf 69825364353055) (lf 116557158711350) (lf 17046683748))) (node (node (node (lf 7379454317793767374980) (lf 120955675066380) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104751532957909034) (lf 1153025970560024632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 17114783975) (lf 7896044219945569435678)) (node (node (lf 1237015) (lf 792718206745051156) (lf 1237015) (lf 1237015)) (lf 118211393167559) (lf 3457325) (lf 113261375242286)) (node (node (lf 105014166282391) (lf 120956346155030) (lf 105014166282391) (lf 105014166282391)) (lf 134704470204565) (lf 3309929) (lf 1035941170838618188)) (node (node (lf 34637904994319) (lf 1044938478381236256) (lf 34637904994319) (lf 34637904994319)) (lf 13134604255219359170628) (lf 8322236423) (lf 104466221916222)))) (node (node (node (node (lf 1204363) (lf 990874390789013516) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 8560118002699601379364) (lf 3691421747) (lf 3691421747)) (lf 811051) (lf 117653515976732)) (node (node (lf 6420178585566483398790) (lf 6493974567954688507918) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228309039) (lf 140750239809598) (lf 4228309039) (lf 4228309039)) (lf 140754603131070) (lf 10603937822)) (node (node (lf 3825410069) (lf 103364025778196) (lf 3825410069) (lf 3825410069)) (lf 15638012103) (lf 3547567) (lf 12080611380)) (node (node (lf 55528894341157) (lf 96767358779440) (lf 55528894341157) (lf 55528894341157)) (lf 972895731106496662) (lf 3473789) (lf 1144027563506221134))) (node (node (node (lf 188423) (lf 7010483400919983849484) (lf 188423) (lf 188423)) (node (lf 103915996995733) (lf 140748629196838) (lf 103915996995733) (lf 103915996995733)) (lf 958515) (lf 14362001436)) (node (node (lf 10805715087) (lf 846777894545326094) (lf 10805715087) (lf 10805715087)) (lf 105015844126878) (lf 3244303) (lf 8321941548)) (node (node (lf 102815008776339) (lf 84672462438422) (lf 102815008776339) (lf 102815008776339)) (lf 1695886) (lf 3178833) (lf 1035941170838618166)) (node (node (lf 3825541159) (lf 140750642954308) (lf 3825541159) (lf 3825541159)) (lf 1558312547387064394) (lf 963857190736281630) (lf 126458199326806))) (node (node (node (lf 1253511) (lf 120958896668684) (lf 1253511) (lf 1253511)) (node (lf 34638307581975) (lf 140749300170800) (lf 34638307581975) (lf 34638307581975)) (lf 8389566565) (lf 7600842271570151194654)) (node (node (lf 7748434236364146507923) (lf 972855591146553358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1613893) (lf 3178785) (lf 927837185984872494)) (node (node (lf 34636831121423) (lf 7010591492808599076886) (lf 34636831121423) (lf 34636831121423)) (lf 48933972254741) (lf 3473755) (lf 7896134307331279798330)) (node (node (lf 15637815465) (lf 792721501656055840) (lf 15637815465) (lf 15637815465)) (lf 17248788641) (lf 12483338298) (lf 103363489062924))) (node (node (node (lf 10403029131) (lf 693636815516778510) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532957909034) (lf 120959031279678) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1024123) (lf 927828389892030494)) (node (node (lf 84023517546404981246148614) (lf 972862191840198676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 127008023109831) (lf 3244337) (lf 963865986091106350)) (node (node (lf 105014032031887) (lf 792721505682587680) (lf 105014032031887) (lf 105014032031887)) (lf 9002984002601856041108) (lf 3457387) (lf 1144031961552699468)) (node (node (lf 97318524477583) (lf 990896382364074016) (lf 97318524477583) (lf 97318524477583)) (lf 135805324288167) (lf 15435874311) (lf 118759873077336)))) (node (node (node (node (lf 1597587) (lf 747682209934393356) (lf 1597587) (lf 1597587)) (node (lf 12550840499) (lf 6789194543922755797030) (lf 12550840499) (lf 12550840499)) (lf 7449927759) (lf 8321941532)) (node (node (lf 1187857) (lf 7969714093854136991758) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 1153040265016705092) (lf 8523341855) (lf 8523341855)) (lf 3162371) (lf 86869740912670)) (node (node (lf 5973155865) (lf 1044938477575929876) (lf 5973155865) (lf 5973155865)) (lf 5302231115) (lf 3227973) (lf 102260621656118)) (node (node (lf 810740302977712260) (lf 101165405290552) (lf 810740302977712260) (lf 810740302977712260)) (lf 12691760790363645214744) (lf 3383707) (lf 139651802185806))) (node (node (node (lf 1237127) (lf 846766899294666764) (lf 1237127) (lf 1237127)) (node (lf 134702591025301) (lf 8560118009296671146032) (lf 134702591025301) (lf 134702591025301)) (lf 811091) (lf 737308)) (node (node (lf 11879587985) (lf 103363623125006) (lf 11879587985) (lf 11879587985)) (lf 4228325425) (lf 3162391) (lf 1035941170838618156)) (node (node (lf 102265185853586) (lf 6789122477532624715798) (lf 102265185853586) (lf 102265185853586)) (lf 1513254010118275088) (lf 3342673) (lf 14362001462)) (node (node (lf 7046766629) (lf 17181130832) (lf 7046766629) (lf 7046766629)) (lf 69825364451415) (lf 1144001175226662917) (lf 819290))) (node (node (node (lf 1253509) (lf 855760900383555596) (lf 1253509) (lf 1253509)) (node (lf 11511025036863824265240) (lf 855787295641944120) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7852433461) (lf 86866519310366)) (node (node (lf 83418980840614172431630340) (lf 140747018584078) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 97926681115941660810297348) (lf 3195173) (lf 95665833558062)) (node (node (lf 52228882882575) (lf 103364160110614) (lf 52228882882575) (lf 52228882882575)) (lf 121510330785989) (lf 3318163) (lf 963872583160873018)) (node (node (lf 3959808043) (lf 7969822190140798730272) (lf 3959808043) (lf 3959808043)) (lf 140752254075040) (lf 13825515598) (lf 12617728099))) (node (node (node (lf 42333143932939) (lf 846759202847375374) (lf 42333143932939) (lf 42333143932939)) (node (lf 104466222637234) (lf 140750643232836) (lf 104466222637234) (lf 104466222637234)) (lf 208915598884980) (lf 86869740716062)) (node (node (lf 118208171548823) (lf 140747824332820) (lf 118208171548823) (lf 118208171548823)) (lf 8486466157489772093574) (lf 3424567) (lf 126455514972206)) (node (node (lf 855771900802154638) (lf 882793498230161440) (lf 855771900802154638) (lf 855771900802154638)) (lf 52232775721031) (lf 3482023) (lf 15435874380)) (node (node (lf 96768768655502) (lf 972865486348484640) (lf 96768768655502) (lf 96768768655502)) (lf 127558852591782) (lf 17046741118) (lf 17181409379))))))
set_option maxRecDepth 524288 in
private def p15805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac16d42df80560b7a07bc03701ed03d601b80f481f700dc07d40f9806e03e2079c03701e5037e01380de811b00d4046408f806a023a048c0350121069e01c81a681bb009c06e42eb80760baa176c03b05d90ba601d82e8891f11e424744ed8b2613b2266c593099914662cf85188a4315f429044e78afa139a25cc57d097114b62be853c8a5715f4296451f8b0e147a272c58709c9130e2c384c28a2f161c29544d58a2e1352269c51709a513462b084d08acb15fc2bb42cf8b120b3a27dc58909f5150e2c485428a4b16242b2450f8a1e14922a7c50f0a9d14fe287853e8a5f143c297455f8abe15ba274c55f09d114762c6851c801b162c00644458b0a111228cc5810889106e2bd841a896715d420d42cf8a320b3a029c4b300a512c62588052895712ac02944a98952014a5a6c4930aa716842c9855307612b3623c8acc84ef11f413b427188fa09c2242c4770909124e23c8492876b11ec1da43b188f60ec21d9c47b07650ede23d83b687e30f941f845a3807e168a576c04315d92c0e2118b0295d3071c5744aeb839a2baa571c02f15c506a602081a8835701040d541af808206ba17ec04305f90bee02182fa85f3010c17c42ff80860bfa0d6c04103590676018819c956f010455b4087805a021a075c02f01d5039e01780e681cb00bc072409b807a026a2bcc02f0af1041601f8104820f00fc0834109807e042204ec03d0139025e01e8096813300f404c4089805a0222074c02f01d1040e01f810281db00bc076419f8062067a0d0c03103410b8601982e085c700cc171449f88ee2d32006c49f00192d461a6834f00452d3e4f88a6b058a292a5a6c47b08f21f2a5a5c043072d2d26212841d0e012d1e1a38376924f218c493814513ed2d160a2882a90df24ac0a2886e9687004c00a813c8a0711dc281448188ee12022b9c4770ae52d0622b848289df15fc2774a3585ce28d2577c1df15e9120e23b8482891b0d141df83b289031204577848c95730efc245482592f6051441245039572140a1c3c38708a52cfe2d48b0a967b07e414345678afe159a1f9c41d07e512b62c384ad00a52c9e19e8b2700a52cb60298b2d03312cee092806e9673151c25fc58b097d2cde0978b2e8977163425d4b35818a03d22d1c127020513fe2d1858909fd160e2c485830889152e2c3854a896b162c25a4b25966a2c943d94b35877e0f243ca4b33852a0a6c3924b3182622cbe05f806e965b137c25544fd8a0a13f2595c3a3095f014c257854c964f2c9c2564b298a962c9e2c3853a89c3161c2704559826601ba0a0c467077e0d141d985590ac2142c2d382730826124a09fc141002e04fa592c3c30f1d121e22c8486877309cc28683b886f706ec0cc437386e611241bd450d8a1a145c2ad427588fa09d22cec5170a1915b62bf856c84df11f410c82a104dd12362ce850308f2123421e826e96472b242c74af588fa0a4457a4af787ce2bda590c465083a122a582c39b16092c7e0ea826a859308241644b1d863601ba58dc4af00a514062af850096230e945884b198562126258bc3f9081915de2bb841a962b11c424a459188ee119c24744a18942164257fc47b06422bfa589c095066d2c461a38398961f0ac413f844f093515462cf8550960b11ec1da83b308222c12248c47909212b3621184908a2716442c98512894f11a4247439b88ee16742d084a70942163c2a98acc8697033c09e434986920d2c0114397873611341cb4b0d884a11e423482a9091911fe23c847f15f22c2e23c8465083a12321fac3e707e9125e15884968ae3129c2b8841a8947128c2ac4515878611e4585847f0b1e129c2a8859d0a292c2e1e18323084611e4218843509162b1c1d84b098b26154a563cac70aa52c1e00f813c8ad715ac2d14b058876122a581c4670792122a580c5970a6715fc2994aff8b4212842a9859d094e163c23f8435076124a623c848c90cf27ec494814510cd2bf604a8afb855e080257ccaef0b3915ae2c4856a95ef0b9c1fa4af5843209da245c47909152bce2ce859f0a612bc62a88aef8b3e163a279c57f09e512be2be84ae95db0b4417d424f8062071c0c7819e848b0914225824e940f01040e481f50351033625d858d09b1032e06680cb08a5280e10f827e93ff280c503830f13fd280e188830d14052bae1fc831715c12ba60c7819c95cf04cc18e8ae495c301045704ae58082072c0374ae381920392570c1ab00420bf256fc12f03152b76021831700dd2b6e11c826095b3032411e80e495af09ec09d4085805a021226fc58d09bd2b560e38041031e06aa569c1f5008207240d645278b16149a568c477159e0ed41388551086e2ae2567c4770a06142c25384a30b1e1564566c3b3086a121a13ac27508860eda565c4870b1e129c281858104de105c2224579818e03aa0f3c1e708320ca229ac5350836128c2bc4ac98b3e140a563c4a10b412b1610f824c8a2b11e42118323091610ec1d844a5894a14520b2c0f102c92b0e23c8ac2957b11e455e4ac3891e10c42404ac184e210dc2404abd957a129c2c78483086210dc2478271157f1684282c5930a092af623c85030b3a09c421e848e83cf020c0f34abb88f2154455cc4a70ae7163c23f4265883616842c9857284c709940348262956f08940d54ab588f60d0c1d84ab38b3e1672558c0830291) (ReplayFast.packedGroup 6 0x9c210ac1d904c1064e1b28bae800300dc000888a821312bc1cf4047861a0cb41748517067500060008039115e099c45d803b11a2011c1fd810917c2093c45385cd17f608ac0728874821300ec4688039115e011c1fc88e10002090c133824f117604244534047807222bc01d88d1008e06ac00e8193042a0e445708106842b00ec4688039115e011c56a88a70002090c13388bb0212238418b840c821317cc46685cd06de08ac43a40ef824e2f2a023c039115e2b544538039115e072c45d8069000217341158875008b031c0724001848600e401d88d101de11840008391042a087c0228b150baa176430085f708d20a8c12c84ff1615011601d88d100022db4121846107222ffc45281091196175414d86008003090c1148353000201141c980e3008e21d42a484bb01bd0e4e1c9824308c200e4457803b0b022342023c24306a601140238127074623621c9c24300da01ac03384610725090e01d88d10bce090c59788cc8487090c43a803b11a216ac1c688d9007222bc1ab854f0b92093c453822b04ce22ea2a7c35706fa000402280470452037c169c4bd0a9e0e7a121c5e7007623441698039115e15e412188a7165e23342f988e1039a2c5a597c2d105c5179e01d88d10b560e3446c837d007222bc03682f1062e0c4c56a81ab11c22334453801d07da179c1ab887517b20f8a2f3c003008a011c1cf82df0a4215322d5c03b11a216ac46c8b2f00d60c4c08388cd018e179c43a4b2f8b562364597810702460f8a597c01f018e2cbc43a45e786ae179a597c5e706ae0b8c46645ab807623440938315075d1606083801f17c20fec17e4109824605bc084810301a20e421c9c039115e00ec4688393035600740c98391020d0e4e01c88af0076234401f83fb17c2041c2d582f100dd0b4e16988a5024600e4457803b11a200fc2c083fb17c2041c08182f102de232c1c98b7f11760afc45a85ab165d160601c88af007623442c0801f003a03440d5839100da0bf22c0c123007222bc01d88d1020e040c1c8816f0326232c0d583938392072c45a82bf11750b4e01c88af007623445ff83910b020fec5f082d308a50e461c8839308a52ffe01c88af17fe064c6008bb71175300616282c1116a281c4654bff8392072c45a82c51175160601c88af007623442c088cd15aa2bac45388e10be70fb42f94ae180d601a45704bfd818e04840834bfb8242049443a822b11752fe6112827e97ef04a40724bf5825a2b8a5f9c12f04d52da61a183c316d12e7e2398347173d2fc61d884a30b4e2c0a5f7c21708da14625f6c2f708e60e5255cc46715712fae14d892897d3061c1d483e297cf15c427544458aca11125f2c5670aad183e14d860e97c7113c142456b956624a207ec01d002e03f42b54be181a60344229407580ea02d40424bdf816e05a40c54bdd86ca2f625edc357018a037a5ecc12901cd099e09281cb04cd2f5e01280ad09512f5609780b716390c6e18d82e0899314bc2644969807600dc4b4472785260a5c393400b81e6002c0d34375888e11341ba4bd3856a12622b0c12f0ac1097e06785a280930124025825e97a3140412f40d581aa01dc13e8142979f031406e4bcd838e06a25e5c38d020d2f2606480e6978f01dc0424bc585e60b8a5e1c36501cd2afe55f8276963b00cc58e4bc1861a02c45934bbf8572025415d4bbd88c20d241bb4bbb80d601b41344bb380ca2eca5dcc06500c609aa5dbc12504d115ae5a8839887e71194585856b07e52ed6227845107312ece03182688b030c4c2c04bb183f202e41094baf825a03b25d6caf909090536041814c975702ec0444ba9824604225d3c07902790d460df8b1a85a70b4c1a84ba586420ca25d1c55109952b0e14f85a70b322b0a1dcc1df07712e86041814a973f11842294b9d81060ca25cdc47305ee0ff2155c2ab094d2e6620c8276887b12442478413087a09da5cbc2ad172b10942484b938562126a5c8c2d907e12e3e13e8452971b2b1c1da4b8b8242040a5c4c21f050907ce0d281f28503087c1404b878736123a137c1dd04dd2e1610c8270959f2b3c1384b83824e042226ac4d50ab52e061a3837496ff04bc1344b7d843e09225b7c27b027d25b61e78b6e91af25b40a888d696f7048c0814b7984f60aea5bbc21f08a52dd625185a7091d2dce1a18b6896e30c942cc84d102912dbe14f8acc96db11bc24a4abb95760ec4208848315f2122a5b4c45915b62aec1d885a116d1145e28b853a96d72acc1d88b698822122a5b3caf9090506460c8819e96cb0b4417c4b63868e0dc25b0c1cd03512d7e095826096bb020c41e4b5b85b6143c029458b85b2162a5acc079012d2d5e0678b55824a040a5a9c01f05f52cde06580e48b17162c2bf4b358b422c242bf4adb8942121a56cc0f715af12fc2544ac180f202622cfc59f156b2bc4241459f868a164e19083b08b1b0c8c1d8458b86b2150c2aa4589819e040a2c3c32107690fbe16c83ee8b0b02e404e458185a20bf22bfc32115690ee623e83b88afb11dc5654275864209d20a0c47d0281121e23b84868af711dc5604577806e2cd21f9c3e707e515d60ea8b36891b11e4246437b80520dea253c479094d15be0958ad88ac3074456d453d80ee2b5a139c47d04e50fbe1f283ee81b7009c06d419b8052066a0ccc02903310b7601582dc85b7)) (q (ReplayFast.packedGroup 6 0x1a941e38b350f051f3614d87448f7f11a43a247a788ce31523a4c29b0e9915ce3a484610f4e111c2b98489187e12522b9c7cd08aa1f3c2b98469053611843d38551156624a42088c270f7d123621183c30915101e1df8c05091907860f0832884cf099c2034be58afe2f9422e4acd879e2b32631c8df02a225ca2a9c3210aa5318619184230aa52fae2348bea8a9f0bbc19c44e58366153a005c4c309ca002a62fc0730119317652c890d06ae294a5c8c12915c529be1618a6e8b1b0d141de858c88ef0d1423b40fd80ae03f222ec45d1721137623284dc87df11741f74bd5807a2f52504cadd00de00f419c435180520d42437c86f14110a861a182a0875f0c641d741f583ea27d224dc31f09352c8e5918aee85e7127458a42a185420bca621c2f71885316e16882e0973314145848b9886ff044c1bf4b9997320ec259acb3509252b5e1fe83c315ad31660ec8392971b0ff41e18b8c8f670f343d945a992522c2c211879a8a1716742d4850b09460d141df849308220ec262bc39908e62bb25cec347074a0e5c1cc844708e62bb41bb4af9868e2be220ac347074a105257cc3a517d9140e1908b9c87fb108c1e1849285e3102423982f107f9105e1ce83e2882b11cc1cc408b81160f3c464436f95f22d02179c21908f6105c20a836e84df140c13742d585e60b521b7c36f04ed305e0e681ac882f0a8410c8416888b11e41f3841d0889137620e83f483e7076c10481f2843b2acc27541218242305a10dc29d18a5066610e821b001a13740cc4c55877e2dca629c42512512b5e563858c93ef2a2453f8357124127d60e4821293cb2a3c462815f12c11a2e463896302a227da29acad701e9126e29a868a856b0ad424d458b8686162a492c83513ce0c944f2486190c227d40a2892498a30b144cd4c4f83b608240f24c3f987e12743c287c9186311642418acb9862163a23bc477052208642368aca989b0c442a64c4b850e0a0c10f828c947b0a4c51e4c4987da0b72623c30f0959311610f8c1c88030104021840089cf069c27384c49887025419c429385262932620c2bf058a27da61fc49d0fa91d4661e875085270b044ea42738526077c1394c3d85222e1209ac3a9026930c62a88c3098770edc505c41904e5141e03b814288fb05ac0c544158a0e0edc20a8582882f11f42aa855b0b06167420b8276928f0c6417148a39416228c0af894683cb020c0f249eb80d2018c10948579236215c0a289ea913f250c0af889e9137226c4a0815f13d930e6450894502be282261bcc3712be056443f4c3782aa0544461487b82b221ea61ac71704b61d32619cadf00ca2dfa618c343185f0c841db4b0780362c1a616c06700d6062a615c71904b61d3a17ac04305ea008a614c0bf0315309e1a183b6984b1f243cf83bd0f7508961128b67050d308e134824a984301a40e580e70495307e14f83cd0b213076157828698370a7c1e3848e95730a7c1e3849088370c8420d85650b3a155c13a455395720d141df8552983301dc043409381260ce260bc0c702092bd62348ab3159224a42098af4982b11a439e4c1380620184017805f04d20912608c3c71609303e241858f15920a542348af508260992604c58f082630225b3c019003a04f241fc083107d09965b38928825711e4132409182ae0242066c115019903a609580e8978304745e04bcd86222f3207ec05f01f92e2e0638b8a8b1711742c5438382260e0a5eac1d917a92f6e0898bda859f0fa41674c01824e3002264c0e1099122ee0e688ba84670c641194577821a15da2b7c02f0add30360948bc8800300d40004b6586262d92576c31315d92ba60188ae88f2f0254101426587ce0994585422384461e5a605c145121d037608c80dc98132b2413b4c0787860ed2602cac7092515660ea85589807073c0cf4c01871e041a5ffc30d016612a25e6c1c5023e12b23dac0bd178d1e5e11080228d2b00840ce44fd831e2f3212cc21904b213f413b468b863e0c9a1e5c3cb0d2a1a2c1de869a87970f2c3c883c50f690f2e1e583c10f2d2fee094818a8123028c25b829d01212f3e1b9837108c22b8a5e5c0b715812f0e05d8bc6977b0c1c166832d0bed2d660868bce965f039c5cf80e48a9b2c6c2a683a0965b229c19a4b17859a182a570c32d0c1523860348065031523360c681a691970c5403742159636136c0c2413382660852264c017002a004400e8bbc85db132417644ab85da12ac16f48bb87f206aa457c133063a0eba453c2d106260b8a43ac4710935182e18182e88c0b01cc050808e8c03033c08345f7870a0ba22f9c1d315b9179e19d853b0a6e147c25a82db0012023a2e6c0c90b991766008801500dd08fe007801300dd032e06580e684670d8c17140e981d208cc11f84528a5305dc5ac44df8c0618141e1860a895714742944383870603d21a8c18d007212ac25884df09d2066410481a685a700a4089803706220d4206ec2d301b917360968bc28b93006404b40cd830a033406e45ab80560c2458d457986ca15e22c0c10d018a03ca2bcc121018e039a023c2cd008d153e0c68b2c8a2f075413444ff898a03d2257c12302de062a1fdc12901d90dfe07a8b39073d011e1bf8046808b04840224085802e02121d1c10f01e90e4e18e840c86df10641db42678abe12c2130c71304b61d12121c5a10a0a) (ReplayFast.packedGroup 6 0xc2416d426582260444538422f822603d2104c59d0b3612120cbcb850a1a30ba030c00f007e2cea02fc2530b01017622c8ab5184d00c60158325060e2d6a007c03108b6003a018c2a1001f172c030805f04d617c4214800f0b8e171400780310412065c02e8a0e840b0514410403388f6106a017c081158900b622b859e801f003c2fd802f0bca11642e284830b3612942ca84fb08f2017c03085d304d211a4607829b0bae0994150840f0b9610a410b822f058e160c1028355005a00c40198a15109e078c51d402f801e00bc01985ed0bf614542ef83790bd20d1c1d28af906ee17d4223845508fe0e54241828f05ca165c2c7856d0aa2137460881a30f2e16ea1bcc467068a0efc55d84570be10ad601b8ad88543087c201400f8542003c2ff4011832e20fa007c00f0b7600bc0198bd3056a111c226801106f109be2238376801f09bc0a7800f08b70a2c609426f829e003c2eb85cb0ba617ec22d826f0b8910a62e5825b0ba5101661b889a801f003c5c98379805e00cc223844d06f100461e98376801f0ac40178033001e112c008845106ed004622783d3092d003e008800f027a0a1a150c2a10bfd0fb608d891085430fb41508011001e050a150c3ed093a0a842e7805f00222c545e981070bc616d407889388543175c2e98b1517a617a42dd846d0bf6116415085ec87db17fc5c98b0f089e100c146436992d20da44b58039129a2ba44a5840510320c942e185db03c60fb44a8842912e1101601a8075110d0da64b3835d8626316a176cbaf0102032a151c35d06d2114a026c2ed0aed012e026804b0abe101213bc2a308d2086413b44e789ce03ca2c5c0b90b1517ce0ec8b1c8bab0c3419d8b29073d17461b68c0c8b1707e4294457f825e2c7a23ec12f08f915f605b8ade8ae704bc6144571807a0104101456b85320a4433a4567967a0a2a2b2c0b717f5158e13d828880bb018402e821288730c8c21c44f18246062a07fc08101fe09aa209c4130b4113b627684f08aab2aac46d832f1549151646a83331545150e5568aa7065e237a200c46f080114c618a83348a4b00c42f94513862a03bc1c6801f05f1144614e8bad18a5142e2c78ab3092b0a6c5854493858629ea240c043119511060d284410ad21414577446b94fa246c1ab8a84825710740ee812a854f0a9c55e44139612118213bc3bf068a142c5cc82770b42104c249444188d6125221fc295077e119c1a283b10a16282a21cc3c5076910ce21f8433087211042be4437852a12042888437157d14464948431090110f625185a70ab6167414a843c87df074c0ce42c9884a0b241f78511086215aa24dc321093513962688598849b0204126824903a22dfa259c96102a2231224dc3b517462ac224ac41f15ed11861918c0688bb2dd41da4445884a0a742494419888610ec21a829504ca3024241440381020184018802f00be308a0e3c1c718410ff601c84e487e3110c1d843ef8906144c16440ff8892111c1d480ff07310dbe0b48bca86b715445b54343958e123218fc29f0536199216cc29b094d0b3e14e8b9483c31b7415186e2812710640f040818ae602041b7809284cf0a6c585876481270c7c04082cf0ae611840498267078e2d043468acb0cf9099e167831f0126020423082670d1a2dcc234866884cf0b3c18f857308c2115460d8ab90556104c60a85d50ba2099c3974093863e0b3c16c829d043610945868b0b0922119c1e187390892174c3a580930e7d0b6618f808108c20b64193c73d18621cba16cc31f059e11a414d84a707fa2c2c49483bf0822020423083270f4630c416c4327810215cc2308449064e171c37786ff01272fb417b8b9b07520e9c049840b14110c9e5a0858f0aa2309c3c48c430f510c7e04082cf08aa0c7c3c984230906163c55987cd0f7e24a218fc4610f4a02042b984550906165c2c7856715660c7c37d877907de100c1938b130d2d0c9e14f8c1f16161ec45cd87c2863f2c343a242cf859e1f240408461059e1eb422a848315961e1216cc7790f4e1dd2040c0810faa0b3e2238199893a1252040c1990e060204154874c81031f1c23087ab03321c0c212831f0d9e11843d5834303321c0c21287cf08f217f42fc857307ca11543c182d90642159425985710a8a149429882cf06b211741f78ba5064e0464188819501022c9a18fc34307860c8c59a874c859f0d0c16c835a83330664352857f078e1f1a0ccc7830aaa15cc23087ab05b2150c3b387cf08f217f42fc83e5045211542bf84450f3a108c18f8571096615942b185310a120fc41f78649037e126c1948277065a020c03f8443059e0662222c57f0f0611843d585430ece1f3c22a80950f8e0d0c19083bf0f721d3419c846904320bdc22287d08aff1e0c2b984610f561f3c2fe85f908aa099c3e345559666150e3a487cf08c215cc22a87c70f561e0c16c85fd0bf2099c1e383c30d4a1e7415780950672229c1dd8a9284cf0c841a182d908f20f945f2857f0b16155c2aa85670a6615942a183ef06520c9c20e835b037e0c3c056811904cd1f3e36786490f9e020c3c147cf8e921b3c0ed870303ba1d9c20984190f8e11843d583430f9e2d341dd8862969b0abc3a686a508d20f1c5a64b35876211a460247cf8d9e076c38181dd0ece11843d587c7082601d4044821104021d3414782af08d2))) (q (q (ReplayFast.packedGroup 6 0x24dc44bc15b1265124e2498a4a911731444c940f384a603ca444ca9702a625ca427c381108f03141bf468b909e211c34548878226047c49f4371889a0dc2440c46708d2185a43ec41d06f521de090840490b324b443881451419202e40589448cdb19b445042c3930e23ec0a2882c85270a4c4f08293058628f2427c84f02a60544463484f92c6055c442481b911607b44a7431d863a10ba108c20f042201ba2cac4690b2920260bf827b02f51eb61cd82d88f47206c4a445f198721e8c4b7815111b50136181804c8bbf216448644f58bbe13d40aa87ac8a8b21dc2a28c6285470a8c225880887db04541f642c9853a0b22042c0bb010903de08680f6886f04542f841d383a610da018c0ad00611e8e0aa815911091e5e4dd833111210a86150884f14a11c9e3d187968c572a5c53a82bf14b917160f0872703c21c121e4c87d0b8a18ac1e4863490fb18ec32183bd0c5d21ee612887b07860efc3c6487b8f260f243d8485f930a271c0aa893490b7216c4c54085810a2f622edc85f154115160ac81551115150e2ed85450a8521e605380b3116917de2fb88a290ef2524506815f1149206640c849890e702ac0568a5686ab0d544f8486382e20cda412c98b104a23fa40dc81b028a23aa2ebc32d0bad18a63cd83230f8917f62fe862910f6254242fc33311a5216e49c81551399209e47a8827130112ce25989f090b305144254841908227ca1d7c367075d08161028976909f27641608a40904b0514418481983f2161204cc017013113de0fd84f686f320644c2437786f20ddc4128a4c846b312c1454191846a0642424c7bf0279211e4a2815d1141210642f81451245208603a83368bef17dc4108888800b0444002483f907e2752408c81113dd20be47e8145105d209e0a28826907f21240a2890a907309ec145483394ce0afc523482583e22882411c2230491001612a80048a6304b45e442fd8a620bf22fcc0370bf120860aa88dc8f4f088412542c3858629b23cbc7970f4e283c0df8a3e90332d1447c4205840a23ba40bc823028a23c2408c85b028a247a404c2a3046e20222e5c1d70b95202e40b814511d1073e0e785ca86f30de41bb42ff862a0bfa404c12d166d201e12d87388cdb21cc0a28806869b0d3432e82950cd9201609386008f9f00ec01c803511511a3634687ce8bf300ec2fc45ed836206b42f642fd85fa0cd23cbc7a70f2d200e01c803712751a36057868c8f9f1a3405980ab10711b8601b86e08f9b009c014802510151efe03c83368ef300dc3bc47ad82b221da3d5c15302aa26c23d3c1c3037607043d18a168f2f1e5c3d1c24f0bd91e5e0de81c514211de601c803510f11d2602081c900dd1c8645c815310f91b8601a888487db174c1f645cb807a172a34ac1cf03aa0912346c68d015202c4423468d906602b44e940a381461a3405680a710051a3641c80a11139028e05480b101462012314c15102aa22ca2ffc1cf03aa092a2fec897127a057c4eb45f5822a17d22fdc043062601ba2fcc035110103de06280f68bef05640a889708beb046408689428be3043c08e88e682f305e45c545ed8bda17c40e181b5144d17c62f68a1f037228fa2f6c1b7038a070451245eb831e281a2f4c1c5188d17960fb81c90351178e41288f2800b07b4002445b8666116a2efc88d125e057c4c345dd86060cb422d45db8a860cc419688d087670d141e083b28bb30c440e2854c8baf0c0c2fb45d38232047408f89008b9f01e410044378d2a0c6a1adc35b086d10fe21e843e8b9702e403745c98b92204405888088b9302b405489048b8f137c1e383cf0c5517161df83c30c51170e42c891d028a27b22ddc161127113fe0158029004a210227bc5c9035108fe11f85d9028513d649b81511125139e39081a50dc108ae50c8a5f04562452270cae90495125e48e822b143510ee24b84378b1e12121bdc1dd086d096612c838507e902360e981d90495001e05284f709ea138425a837b000e0232218c11307422ce4117400b886210ec27f4005836a002c25b808d000a001c2734443839e091a138c44304e109ce104827287ef0fdc56a41e789de14cc04181e68a0b0a5449485a10a0a12842bd456b8bf21774012802b0ad617aa2dac2b30931165614d8ad68b07061c0c4806e8aeb1214578858c8ad70c842428b01065112060d681af00da008417d400f801e120217ac00f05e9088e00782228ab3003c2ac455f801e2d4229ec00f0ae90d2600783488a57003c5724407801e2b9a154c00f15b9008e007802280df003c03742a5884a101a0f0c1e105520a9439144ff956a0eca079c11101e50bb609682ec87fb00a41fe440788ce101a0e3c081038d0d3614d856a81b7043406d41b38366233216ac34d05a913ee0508c5e896302045be44a581022dda123c081048d0926040824886d300dc1b4435183760d42045c2ad01150a4e6208292892f0a6c57a447b801e0c740eb8b3081b7031406d44798102093a22dc15f021a03141c282e909fd09f6145828d04fa092e040824a854704b415182ec85d312e4295808f00120ba21c1c0c50705115601280ad096110a616582e28837033c0ba853c881f087c5cf4403812a0abc101437983de07b45184377916222ac0f588c686ab24840a2885c858f006c00f814285430a844fd82bf13c50a861628a6e84d7) (ReplayFast.packedGroup 6 0xc6011843f0a9a30641eb828d0d5d008e1eb821d0a9a3064346826307760d4c1e9804515c603241b6856900d2015c085847300620cac16a81430272100c01181ad051a08741be814f17f205dc24f8441061a0e7c594833c82871efc0a14031843a01142b4847308c6113c2a68ae300d20f4c1cb83bb06da10fc60c826306a614342ab829105960b1c0d5828d15c6042c034804504fe05dc3bc819f142621345308a63147206ec018455b88d2164a2a6c4270a9903ae1a380ea8a9b0f5c2a64193808a064c5fb8b53072d1536358821d0d72156c1e98b9b012a098c2f6828d0bc601142b4817d089e15322adc6b90d6210fc13185f504c60f4c358821d008a15a40be844f0e4e0a342a6c68d087e08741be82850572269c0fd855b1116153235cc6b1087e05ec02282c304c60cdc2c688168d630a341eb8075087e098c19b899b0b1a2292357c5c304c6163413a45f5902e163416145db8b1a266a2e9c845121205144e84437872e0e6423982fa861f10dc18744ed86622c9a1a7c4ed12e9035e1a7822701ad16d622384490731165649a8891132a00144c74431887e08741be814f0b1a2aac4958aaf12de03141868430884b1094386459388ca1d2a148c26118560a442bd458d8b1a09822c8c25305690e1e1c5838686230c442ed458d8af60f0c615457b900e1c2a188c32d0662233a187c5f51142044c471430b861e0c44554830b153109be1a3826f162115d647b8145105113b64768145103d0c3e186830e87db0fb42e984ec8ad32c44075455b823a221a2a6c835100627fc012854c8aaf008400e82fb00d60392286cb1108e62e7417d806b15c5129e253894089db277c08b811b120d0c3e183830f153913ae10084fc86230c241888a9a893f127c522447788ee27a2273c4e7120604644f444e7823a045448c444194c6256c5218441117d129e47281451029127e532895d1182001451644918d6e1ac435c85150d6511de48c814510a911060028a2a887f0bcc10e40fd808a064c1cc40ed861a0422075c0ed01d62ebc07e443d857e2652219c5b50065109612d873c884328dc53a88df000a25ca1f8c43d0d990abe48989e1028a214213ac84d1816276a121c37904f6249a10ec3f1032d076e24f86d30f961f4c3c3870706420f9c0ed84210485065e01982750866208410e87d5032e2c4c37b86df0d5e1bac37e829b01060efc432421d851e0abc3ea81970dee1b7c37586fd077e0d142c984a6832f109421f81970f06110410e443f887e1b2a220c7c7077e1ee221fc6c70aa61af221ec0830ef910ce13a8b130866065c21e835b0a221bd221ec6fb032e1442219c275162609de38286d1090a165c2778276832f119c0cb4413853a0a6c36c4403855e2bf4201828d041e2adc13f43f1877a00ca13ac03304ea0ef615983b9893a12621a1c29b0dbd07ce14b842103e50a461a1846084ef313c3c2427584ee0a4413a87d4852309dc14883b90aea1eea1dcc791090a0d142c78551185e1dc2148c2770a2a0d6c3c642778f8e1f243c987b1175a2c0a13acb250f3a09d43a0841305b109d6191834517e109ce61f878a83bb07740f284eb0aa22b2413a4259987a1cca121cbe7189d082621183230786090a0cbc4690e7d050614a8140806700cc3b3820904b209cc1dd819684e70964104849d0932218c24e8499032e0f8c19b836500ea05dc14585e2841300cc3ea87c70f7209dc3a64033852212745e98033093a2db43b28499051e1c8c3a986e3084213b435d4197893a126443183e08067127424c828f16da2f4c139843300660ee421a82090dd2065c37d420984122bba1dcc47709062c8c37d40338e5e1d1436e80330e950a461dc876907721eec3a787c90f0a0a4424843b9877a1d741dc829b0e450ee61dc8760877b1dac14a83b908761d121dcc3bf0b210d6e23383bf03bf0d141ad403383be1084019425987e212740cc8bd309322db4231825907721d7c3ad86e50e4a1d9420f82e7034a0fd43b1856887731ee414783b90a1a1e74220874c84b312745e982590eba09ce13986f484b3127424c828f0332118c5b68bd3087a09643b287590b1a107c1738557094615b42cc83f51682139a12cc25906460ef45684259887e086412c8ace887f09cc36b443d8ec21e4c37d874508821f0a12cc7390dde1e6457781df0842069412c43f18af60fc42ad87bc87e31f1c1f8875f0eb60d142ca872487e31f1c592843f0f1e108c1918243887a0fc4121443f964a10fa2bdc57b0ed21d8437883bf18c21eb438e457b8af60824314cc3d0e9d15ee3148271852a08242bd8af104e118a63c986290f611bc628a87568b230e6c2c8462988ce22e2286c6df0dfa1bc42868c3c87731e6c31487c50e020d141de83b88ed71cfc3a8c2091879156e3d0876b0f9616342ad859d0ea11d8e584858d0ec522e621185048a1b14342c648b1852e1084276427184e230ea2c9cac70b251426544896107022a3a276cc4f09da07ca12cc5090ada096240bc81712f112461a2819684870a541218490888b2bf4201804104210876222821d189d22ae4e383650585125e24b8a68914b22944f640a586ca2a32002c0a5000922a60f781f11445229653482c51491228e4be8161125d228621b85f5120d227612d8668901b009c012880c9137226c4c348939362055c449489b8f56)) (q (ReplayFast.packedGroup 6 0x2acc0a0817703e6145413881e083e71d0c359887d0e3d0786589871c83bb1d14138872282ef10ec1334141890a163c55981e116161d940a0843b0b25052e3ea80d9090a1b442c78599159213445d082590ea903ae00880050102065c1dd8b4701b20d1c252840f08c603ac3ea8177162607cc265814b0f06020c0ee41f38aa22acc2d4829b0e8e118439d41dd8d961adc360832105362e320bbcb4903ba16940bb84f30d7a1e0437581f30e61077610d8beb0dbd05de2d284ef0d9e313c38140eb800a065c1a384a508c6103c06c84850b1e166455984d101d6086c0bb829b03ba2c4c248814b01061ca428a872a83bb0a6c36e4177890a1664268858f15662c2c494842302822c4c35f8ba10edd0506242858f1566086c37f40eb81b212142cc84d102ee052a008c1dd0d4a00440ee820b07760d1c34b84850a2a163c3438ab317da0504350841d08ca2c2c282828f0ce203ac143420b83ba1a9a075c21f01d507760ee80110776082c15587c68417121414f83470b1e15445598c1112da2c2c3c98bed0f8507763e483bb0022077410587870f42060c1e2898713fa2804137813d064a01dc41e420b890a163c2a884390f3d077600883bb028207743c38183130225fc1928821103907760c1898112fe1e145b88484828309bc424401180220eea082c075010e022427a801700c60412090c7bd07821f2a008c011027e0a2c4d5887b051604fc1958821134a178c4d3812107f607740a084850b1e154410583bf07021944206867a841719bc20c848083bb19d434d86810caa16fc2e0892503ba082c5e0401182920042149c195079505260ca814883431a4c1df8698832b053434883bf0d2d05361e383cd0f6105260a487bd0f960f04354401187c6004414982ad054a16842508485029a01d40438089002e018c08284f50341053615682a50b42128424284cd16120b0c06c8361032a108c22883b50ef61b2c0c1814c854b0a9403a80870112005c0318c4b020a0a3c27a833f091d0a9616189ab06c20a340ca84a50846118c245429387c60044195882105860d840cac2c302420da44d5828d046e090411d84a509fe118c149849b032a0a943bd86cb03062d720cac6530d3e19fc041883d108621b4434819517810a961b484f5054a2cf44cf8987137a270c4cb81c117810a4e242858f15660524247808b851e312a008cc19002221ec60c8553027a0fc4215829301160686344869318c21a62045c07903422dbc2e782a50f2a022c37e4293890a163c2a88ab3160a0a4c3418b030d1d0a4e03c8b9703422dbc2e786ed16061bca0d0c8770b8500465b38849019213240678553051a06841f880110aae11ac1df8692802312142c78551052630441e687730f5e1b0c008870e8aa70324264828d0b850fc60a486a90f7a1f2c1e08552829312142c785990aa21344353818302920fc41d986c915621dda0a0c6990d260504339402d8d3a19f401686908937154c35442ad8d4e1e143e4849b0da10a9638182ad054a1ee22a9c5530f0d155e3bd87c10e2a004436545538f961b4c24dc183093515361df86368a1b1ce461e875888af0f042cf84570c890ed61d98439076a0c843b642ab8faa1e0c1e38321076a128c2d382ab0e99141e39a8bed0e8509be06480cf04dd03ae225844f01d62d1a24fc619077e185a14cc2990c760f043214299878e0f3431a416585320592240c679185e1a3a235c3c70f65114634c86930aa619fa220c441113e05640aa88828883235c502440d81062052199c2bb06650fee4bd815512610f6e44d88a30f56225a199c5e300ea0cca19fc4670d210cce199833f02b6058c446433f9126261a199c33312fa05644474333912627e2149c26301ca29a45308a65121e298c4aa830706ae213a141cc3f0c6509be1d2826e841b05b45c541ab864a0cfa0d4c01500ae039a0c9c06f05e206aa0bbc6d101061e12080c4fd0f4e06a2003c007041903f618d842e81cb227432d4023881a10ba002c263051a008c002833302de059c1414023804600140728167051226b2072c21d004600140808045051226b42838354800b0a341498005066608741ea839706ba09bc1dd40058666087401183fb01ca0a3400240e5874a0f6a002c333043a0fec1d28b9101fa0ccc1fd821d074a0e5c0c380e5018600542b4847300462c54002814f03260bbc10882b902ed064e1fd835317220df40c983010bb62a1c1bf895e8667008c1f0821d00461102002c28d066600140b384508527008c546400586660874011845102d605a41498189030e053c1ea8397085e080419b82a908160012228c023135911061f1843f874a0eea199c28d087d00164b088c514d6292c54780050af628bc1998481150110fe0118b4e8863245c429814513cd109619888d8880704442c843998aea260a148c82f131105de2e28a7a82870c1c54f40fd97c60a42075c0eb01f9008e215828d02ee050c0b38b91004608741ec826305aa0e5c5338431084a0bbc5e2846a852720cc53b4143828605dc0118293051a215a149cbf507b9050e0bb8bc302ee008c0a1856304c60a4a0a1c023087e2084131814311490b562da8b8082ef0a340bb429187321144142419f8b2a26720bbc0231351050e2c68a6680630c942ea40238a9a08741dd83d3004600c40a18173066d050e1cb835d04dd) (ReplayFast.packedGroup 6 0xf441508091095a035409e81b101fe114a0ecc17303b106ae0ee80fd14b20f544ec800912a615e4486811514ae02c40e98a5d030a135c29381ab074a0e9c1c68a55065a2c5c570842914a507761be81ab81fa29640cac00912a6049c300899881fb00244a9839d00222664047c0cf02ce2dea004ca57011e002452d83e30b9a2662047c00913b202c452d810f03a61fac3f4890d018a023c42585df030a033426b84d909b612fc25d852d0746160406d834108da085c22f85190a8200441ce8359060e06aa047cc19133100264cc8a5b01fa22d4047800914a6295c1ea85d114ba2964486815f07020c3442340fd94b6295c07e8a55060605a405b8bfb121a031404783d5027e297452c838506fe0584525827b14a103f60048a5305a203f2047c35314b63034486800914a6295c1ea8a5d14b20c3404788b510f2116c4538a54811f2cb41b7400985ae07840048c5d07aa296a004c1e1121a043452b81dd03ca002403a884b10e6296c1ea8a5d032a2962004ca5703ca077418388b510f20cec29d85370a3e12d416d8009011e057c52e41e586560dbc45a833114b9078652e8c0d06a6295c0ee830703b622d443c815f0662179a0eec3251786212a0edc0c902d22e9a0e8cc0103a1074e0e9895302aa29720eccb8b00ea177a0e9c18103a6004452d41d3824e053c2c4899883a30e242294195870217520bbc1d90551047e08f85d882cb07fc15e415985862dbc2e1414b87ae0f541cb81498866065a0a0cbe10b4504ae00883de824b00fc5a5410980220f72082c5c5134503ae448898502b2271a045c0a7065e0ba200dc3bb021200441d5808b01d62db458c801b066e0bfc2a18603028219da075c08b005a1a9a045c10900220eac5c1808b09322c6400d84f516de101200dcb6d0036019405c8022811703ac008836517060414045812a81d703ac0084109802204fc1d583ad024a05245b68499056e0844084414985760d344d94125827e2e0c1ed84f505760adc0fc8b6d021310bc1458c59169d03ae5c1885a805b1a5c01683bf0d21006e04e809700360bf2060c31d0045026654b89fb02aa2592049c269096101861d983c100c1022e0458b7906a9022e42c87a302c2219a043c3c700d70f0c344406789462b0a005c3c7053e002c5c3406189aa0592008c1dd00220eea014c29d0c1d0046008835f0052018432580eb0c91018632588810296189c320863906420efc22e829b0c3d00e630383c70c7900be234861c805307741dd808700220d7c014802f032e00e43e387d516661d9c104874d0f3a30f45f6859d167e1f4201cc03900c21d1421d876080c3065c13887230a2a12143ac858f17da2acc0bb4039890a163c56486290ed100be35286a70ce209c434b402980220db40438029051a001413180e51336306413a402980220d7c1b68087094a118c01c8197081e0b5c0148c4500ce01ac0458b4912521b3c2d2878309de14cc62785030df900a61f18197081e0df41a982d7183200bc41c806100ce01ac014808b853a0d0a014cb4910c2210449485a50d9e1e0c27785330106079c40788370a0600a4049811901621bf42f781e5040e03b2035c4850b2e163c2998ab300d6022c209850304360a6c36a408b84360a6c355406b8b1e2acc2cb853318a62c2c37c86ad0a061b9a033c27703b50186207821f16262e740b9842b018100e6033840f05ae026401c8061013212142c78ab301162c2c35040618d3219fc329866b0d460c84041829b06522bcc585403986ba2c1c0358396805f139c01784b10862203423b81d303a22b545dd8bb3061a0e7c40885d300c2151c01c81b9094e12fc07685770b91019e16b81090132065403382c281331a04354869b090a026432a4109894a2c1c23a835d043e0c6c17083ff17761382051c663077e199204cc08316022e92043c3bb029e00441b68087027e053c1458332810f00441b5836d03c20f8c0a782590292082c5ce809900cf021c044801b00ce0b8204cc37d18960d4c2f1882707320a3413c830d081e0e440518b3d03f60814346834f007206d40848bb301322d52084c39907da0422051c399104e0c3405180c1085a083c5698291176e0d3c3e783ed037204262b58108818303040ff8ad504962eec092852a8293312c41082c30bc609e40a481f307220cd20a4c14f029109660a782bd1895082e0a7810505260b0a0f0c01106da053c583835303c2082c5ce806b8b1201ac170420b829e212406781f386ba0e5a0f0cc19029e2c1c5b383e303c22d9421584270d1a0b84033806b00da0c045608589033a0c3c2fc84410bee17f43e681c3165507861ae8334824311ac09040118022077624e83e282af055c4ab41418d0a198432b88b10c9d041660c8104802300443248141002207741dd834701d703ac30e8bed0536191c5d68b0a83bb004432541418022077432686270c8218e41a28321077e05020eec0110c96052e0a5854d0c7d052e312863f15fe0b6430e41418762128c2d382d90c3d04ae312863f0c6e115c30440eb8c7e14543164011802200141dd8081032e2d1c1a380eb029605040958bed0ece1f1c104879c82571e0c59987670f8e0c843e8812b0d9d05060088197077600140408b4701d6052c0a08197068e2fb40028081168e052c0ee84850b1e2b245598beb084614320a0c4850b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x2841988030808f04ac02380a50255011e29889ac8077011c544803b100a26b2023c047082d00ee1be804b008e27c454183e301620e341d28a8100760c0c0288921004e045402f80530a5e015a02fc04707c60e9c09381b1002a017c02383e304be26b202fc04713e20144490811507c60e3454083a515060df40a7805f135a0d540ba80bd0925017e025804713e203bc26b852700af2c5c3058a7f0596251a028c04707c60e941c782ec8097011c1958a8f15060f8c196804a809f152c1d0404d87aa2a32025c5131501011e04789ac807f2edc0328ade801f29ac0de800f143900f60588a82801f29ac0db8ae9145d000e541885d015a04bc05f8003152205dc02c8057150229fc5448325008e2a3a001c52115062174056803f03aa000c50e800f15120b4c5db896080072174541803f03aa00f40258002807b00f4540404b847a2d7a01ec4b91506217409789ad007a30a40a781690c0a231201ec32b065e0dbc46240038a4202b4490831506262a2453f89f702320c9413580030b562ba40dc8a2e801f0c0418a8319150229fc1668325189100361a381dc80131fd40f387e1016200343f881f90fba00241f4803d0fae012c3fd800f0fb603140a280cd030a0d4c26b85270bae229c3f9400f801e1f7a025c1f90fba079c3f081550ff500f63ef803d016a2f1a01ec7df03ce1f840fc87dd0fb2054400787db0ff200f43fb87f5001a1fc40fc87dd06c6229c3f9804b070a1fea007c03d001e1fda025c3e907ce013201ec03d03ce1f8201ec39d0302066a006c3e907ca00340f987f70612047416e82df0fb60d4c3fc87f5064a1f5c0428010801b01fc02587f7001a1f6c3ef800f8b9a1fe2006c02b0a1e003c3f0804f00961fdc28d84bf0a4e07e43ee803700120fac1f483e7018a0034038857706fa0144029807d007a1f643f380730fae02f402f87ed00aa1fd418a87f3065e0baa02fc1f90fba06f40db805f0fc61f942f587ee80a3003c02887e080fb07e43ee804f0aee0df401b800900a600f43f3807d0fde162c3ef407d817207e43ee8581018a03cc12b87ed0fca07dc20384fd0ffa06fc3f1403d838206d40e181bb0fda1f943fe87e30266063c23c88af07ee08c401e8452809f07e43ee8037001205440a987df0fb21fbc2c587e7015e014c0da81c303761f943fe80d50fc5012e0f2800f80fe01f41a9800f0fee0d5c3ed812917921f7a007c07f0a1e146c01581f90fba00dc00483eb07d2003c04f80bf016e02ec02987e70fb21f5c02781c1037601cc3f287ed0fc6003407480c50fb5003e3fa813100fe146c293802b03f21f7400787f3177a1fea007c50f0a4607e43ee803700120f9c1f28315001e06c402980a701661f643f385cb00961ff203fc3070fe901f628784bd0a3a14e428d802b03f21f7401b83eb07d208143ed80c516b200343ef82070fae01cc03f807d0fb20dbc195833b0fe9081e5e187de840b081406487de840b08143fb8bdd0ff108163fd851d0a9207e43ee800907020e7a0fcc1f9011e1f7a0fcc19b03e71fe41e987fe83cf1fe41eb87fe83cb0e740cdc0110ff10476184811c8087075c021411d87d20f941ab82de81df02c40c2405181621fd2027c1b503721f9c02b87fc8013013c3f0810f0fba04543ed80c702361fb408e87f700a2042c1f483e707ca2ff400480ef06fa0d4c1b387f309561fc2027c051009e0fa41f287df011e1f7408681110fb61fb4606819b06a6138c287811305be1fdc1b387f083370fac1f28b910ade08a40cd87e2835329e44ac815f1179069e2278237166d06960d384e908a90186030861c832727ac6144183848619b40b1886e808b01142b4413b85ee0cd2092c3d707a60422009c0130305006e009801a8127004c0c9406f8026160a02dc0131045016600985f280af004c23d405580261562021c01316390106009855e807f004c29e403d80260d2200ac06f0027005402b80550316005400985ad008600f401f8197072e0ce41ec85430bc1005600a8b43002a004c2d6805700aa00f401f805900b600140cb8125035208fc4048092802b081c10485bc802710042d68043007a00fc179849d0672126410581e5002607e400a827b0a8a010c02085b10b7216dc2d985af05ce069451440158086010401e803f09ea079c10285b10b7207cc2d7401383ca16b4179803d093a12641058015002600fc09d84f50b7907962d682f3093a12640f2820b856600ca104c03d007e13d2103c03f007a05ea0f3c03d007e079a102c03d007e05ec27a85b283f30ac42b841f3834a28d207fc11101fd079e0bd84f50b6d04961d2812483cb015c02a818a83c3108c1bd41dd86ea0dcc1ae839483b30c442aa41d3879e0f143e5406184b601820c1c0810446114a030c7170c2601840e9871880c31c4c30980050cb6060c179870900c21c420e9c713000a002c32d41ab800a184a0a0c3970b6a0d1c62b8b62820f05041c78b828013031c0048106832b111c1b8413d861a2f5a07fc1b704aa0ad207ec5c709be190c1e2862e81d308f412740d583f6063c5b040cf870203e2048c23708a5022e0c788ba80130e3c1c480e88003296c004895301fa29641ea857913b2297452b890d03a602c4013811503ba06ac4cc85df03b2033c03b8a4b000222d420d8331032a29441c78389071a2954181808b0aba) (ReplayFast.packedGroup 6 0x7d44c7403d804a26140038019000a26a411d899d058226ba012c019000e05c4002821d004a265443a803d02e226bc2e28235050100f605b820d02e226bc01e837d126a053c0f4809503ee263c01f8bd9018603ec26384e9036626a4120898c807f0e940a04025800e00640b889af004a001201ec9350252094c12b899d007e263a012c2bf135208ec4ce4019800e159401280071352011c11d899d130a0b144ca80b903ee025c00c85e4804b001c4d4804704762674120898d045220ac4c28b8b126a043c01b898f007a27041518049065626ec0128303060e26e44da838b008500960de80a9004a014c1fe853f01060cea024c18d126a09540de89850152043c01b89bb00920c0c18389b9136a0e2c5b2403d926a263c12a81bd007901260d2835103d216144ca403d9056261449a810f006e00944dd89c710be00f40674047800e2e2c42f83dd000e2ebc1b389b5105626ec192867c808704b41d7403d861a131425f8b1b027a02c441d4033897e04f2018c44d068e032a003c379016e20ac47c8007031605b449a8033006a2702003c379105600c4097899d1352010c01e800680630de409889c1024600c449a403d80d207040de8995007a2632021c0ad1375001e0858379024624d447c882b000e031409889c1004a0ad418689ba807b06442b389ea8067036403d8379016e053c0b88005135e271c1c081870452001c2c084c109762f6c4da84c70a02131401b81191352009c01e8033133900f615f8995008627240e28049189900ce11c8059131a272416980ab00a1001e06c807b06f2001c05b8033135e00f449a825304ae26744c7812f007f2eec295403d81b201ec0038379007702dc0b684f0806b0f644e5403386f205c40264007808e036403d83791122001c019803b126a00d4027403b82de00fa01ac033008e12dc261857706fa00d401889c0806b036403d83791766012c56f403381b201ec1bc80071122011c4ce803b095e24d401a803d096e130c019857713820df4025c3d9029100f64e38891008e1e5c302403580f603644ce8379000e00ec25789351122011c0c58131138200cc25b8056806709544c780a1006a011c01384c3179a15dc1c18032807701ec06c899d022e0de44d48891014200d40238027017e26544dd8189007600f44c7819f03da2ea427d837d096e012c25689c106060e344dc403d81b201ec4d4803b1376045c44880a1006a011c0138057096e12d425685e9007a2ffc18189c9126a27044dc838d15d5015e448804f8c0a1e5c4e3403d822e028401a8047004e130c25685e90aee0c0c019c03d1391001e448803300f603644d7804713520de4097804f031600141148239131a001c028c5171329001e05081ef000d013e03d8379014202fc5dc8995045208e40f7898d000f06ec0f18006806701ec06c89af11220de44ce8033017e10f2019c0d900f60de44ce8253126a048c128898f022e011c0c58005057e26543a481c9060204040f48c4509f600cc25b837d074e152c1d089c0808f013c44880a1008d013e0a780d900f601361bc80b711c2062c56f8123133a24d412a8253131e13dc4d74047829e036403d83791122011c4e089c702be1e5c49a803f17520e34083899d067202042bd404781b201ec448803506f2011c0a7804b001f003c49a404b81b201ec1bc8c2d0232009c091803f020630a44ce801f137626540e080ed06a60d5c17189b4808f0df40a780f1175224d2007c00f112100f64dc837d15d500ee1bc81c1037626742b0898c80630e044e3400f82be271a004cbb90315000e0018009118a029c541400980ea000c42e80ad1505000e01e804d00122a2401d896100622484062810d0096003c02881b100060e7c1bf85490976037c114804717e612ca023c04f008d000e028800f009a012c0048a89007625840188921018a0d4c4fb8a8d00ae08bc2628011151e017c00188c480bf00c4490803b12c2116c4538a8080072f5403a8a910006070c00040578076013c02384b2809f00ec027896080a3003c0258009151200ec4b08031124203140868027006e12a425f8a8d045e0044027ca8f13ca058405b89ad08fa29ea007c04b00122a2401d896100622484062810d004e00dc53580ff145e003c2548403097e29ec546822f0022279405b81fb0a5226b2025c00900962a22026c009151200ec4b080311242043401e804d15020c14027853b15060024544804d15020c14547832d067901360048031007a01344fb8353114d01360048a89007625840188921018a0374025c30d150500f6004803b0a11002601d896100622484062810d1002002402689f1007a012c0288057019a06141a984d709b212fc25d85770b02036c1be834108be085c12e8bef14d613e4457822d037e2a4202bc05f00ae2a0202fc04d00622a3c541835513e200f401d89611242177403a88c480af00c402689ad06aa1ed40288001036a070c0dd8a2f1522022c50e4051809a27c401e803b12c200c4490810d004e00dc02888c51506015c2768a8e80a30144541805786060c1c5408a7f05a208cc5464051809601344f8803d007625840188921021a009c01b80470429012e02689f1007625840aa8a8e808f00c403a835480632a0c4d68a8d0076258402380c917ba2a240898c0d06da29fc1a981db151e14244628bc310ba)) (q (ReplayFast.packedGroup 6 0x3c03388e1005a2dfc0138b8b02462dec614801f002e03440698895134210bc0b1800b1366092c00983f702c9009e011800f010a00b2011c00f00ce238403a80b7007615942be818b021604c4011802d00ee009c5d88032804f00b449c80771342095415e81fb1321008e03388e1185a0ee45b68bb10045003e03383d9024a12740078075007615942be806b072e0b54172837d093a0494016800711f226744dd8935138220ac07e8051004e00dc0b080ad027600e408f83f280d700b40038298801f00b40358125001d01ae092806707b22e2c5d48b7b01a2020c0408b81072201aa041cb7b01a20334025406b893a00b419c808700d602e43e44033938a000449c8831134226fc47f8381006e03dc0e0803280ef16ec4d9406780ce01dc016801101d501de01680771716031a03bc075018a019c00883790105019e03b80c50096019c05882f305750316065810900ce0314066c28d0509032e01680c78212216c1e9885e80ef00b406380cb051a01da065cb830211031e06383dd018e0204016810710bd031e092802d10b6019c00840c58896041a060ca37152e07c446f4047821205a402340b38ae630a409484b081630f6c0be802c80e310dc17c405980b201c446d815d12dd00660d4801912be0574461404b816204fc1448003024a26a2022c3a516c606541b98081008900b601680b30ce100b6025802c816700b424e826d00e50186059800b986a30ac03080e50016098202ec3bd0e0a12243088005043e1c0c0a786dd032e01745cf84850a161bfa028c49d0505006e00d8050817b0c841918770805b00b435240af843e091a052c22b048a184a020cad5031e11cc17a804080df01bc1d38196805b1a9c01686970a2a02bc3348bad0929016602c89628133029404c405d817a0d6c28a8053175a0304193849517d6104409d805d0f5103063c4873917d6104402e40bd89121e9434b84870b1e2acc0cb80bb8e8a12545f58b0d0f86108c37d8c430f2502e600580b900a60a7c3d284870b1e2acc5668b0b0f2604ec3e140b9983e0d6c2d08adb0f49012e025819881630014041409d87de10ba04bc19701071924058860d00e6188c145864b052a0784041812514ed020e3168bbf066d019e040810680a718dc0298067077a065a033c73f0f721d443ae405380a61a440418065893a0664025807280a7014c37a80650f761a443dc8067172d019603283b90332012c15b406587720a3c3dc80b90eba1cfc10c8acf0f61014e348805300ca02e4041c14d0f75019e1cd87b080cb014c05c87bb0d221ee43ba87b100ce161a029c6910eba014c05887ba80a7053415387b880970ee4159849d08e202f4025864908de12741dc82b1056611c405e804b00ca025c41083e102562e0c05d800304f6014c1dd88ab07821dec04186ca812f0314304406587720acc24e8471017a012c09582b108de01941dc82b308e2127405e812b17060ac4237800304f6025c27a80c480cb206404e80650181031635186590cd619fc4588652817b0ee415982b1093a11bc4708c2d0326008a05dc4710d8a11bc23880b90eea1cfc37a863711621eda059c28d016502e624e8b18816b0a3400140a390de0584405408b84760022042c93902be225203bc3fb1355014e40e808b105901261dd83a5002100964e68125138d003635a8049074a00340928011090a01cc00181810b1e0a341648ab3081e009402986190c220f0c1e3861516261822029c4850b3213442c78ab30592014c585829f1562197c39586d50a2a2c4c394405395621cb2012c6b5010a2c8430d80830e59003630e8049001a014c1d2800501022e0407180e10e8a14541cd8a8b059e2c840128b2f0db62c4c39b40538092014c005874480a7199428a839b0cc22c8457c8666801b01241d280770e8a14541388485078e198432e858f15f22acc3338b0b051e312c029800c80ef01dc1e1874480ef01241d2834700ee1cd428384650a222c4c36c40778e721ad402483a50c3a00140408b6305ae12142cb85330a0609c45c080e315f2156c38d83dd0a2201dc22286d48093122402480a3032e127a051c14d0145012639f846709121214024858f1566123c30c8197063d02ce24e8002816312740394077874e0bbc2a7816d072d016e03b8bc71766016a057c68702761a82050c0a1127e22640ae89dc810f0f141e3827280d701ac0e98795010e1e82035c69900d61aa2055c42f062e0fe40e6802281530e3c25240a5814a222450640a582c2056c4a4407f811e097c095404780fe011a030c00500c10286390815102ad025e27a8096813f2ba40ff409782f6182204ac0c7012902460408090812b07445fe408b82aa204a042ca0d175621c2020c041072901fe45488ad03d622ca03ec1d5088501ee1d2853080e70a2c00140298c2200a414b8620801304bc004407182c60584442406986560bec0ec405f87ae000a004c0050011016654a815f118d015e534895502be22da029c0c91091014609081a10d51013e258813e809b02cc055886a8097006c1f0404988ce077a023ca33149e07b446440438486215a01ec007112100c62248030804b112c0d3401982c2058c43f400780ea001c00c814f000a00944c289a9048208ec4c6899d023600f40bc8935043a0b144ca80b906fa06f4114804301f22f44263404384aa) (ReplayFast.packedGroup 5 0x4dc0bf83dd18020e245c7401d80020abc3da8075178e13ac1008063003a0ddc02e401d800200b42c480a08017098c030828d14cd001e00082c700960004145805b10ad000600e828b051a087c11a80070002002c0a7821d183a05bc0b8818901ae017400c801f0066265401e81ed0042071c4c7402180022dfc080819e803f061c0c4800107ae052c00b82a9085d001e000800700ea0074146828b00162024084821d071202a200ec00b043a007402489a8803b007c0058001049a08840c3818917120874032801d13520f545da816f0076080410186950125007e002800a803b0ae408240198bfe084a003c379024a2092000c019000e04940328001057217144d94001800e002c00e801103120224003801d0022002c0028c4b02de052c0b8821f050a0904045821d024a2fa401884a508e6006402e818906fa000401082130ef2075c1ae802a8003001c008800b0296062400c821d024a2fa4018837d029e10bc19b8c17062e0aa40388aed0362007c27f8bd906a61de400089bf10361084026803901da109401a40398222044c539403581da050c593401d800e002c21f821c8033001c092800b000a31140394007800e2eac00c40078016001c00240198016001400c8007935208dc003808102f602540844019935200d40038129043a062400e8019000a090411d828b0062129410981d7046a05bc37081b100da11cc1be814f072e0d7402284ff06162f6400f80c300d224d413280f50a6a131425c882b0c0a02b4469401980320012010c74905e22b4c11a401d800a08ec11b8129043a00c4003814f012211cc1458c1d046a05bc0cf81ad035e01b4010801d05c20114073403786ba0ce2019c3a505a900be1d38108805727144df8895134226dc4e780a70056047a014c3a5068e10da012c18310ad0066622828a801b192431f8019001a0d6c029400d8c7e00640178025001a2eb424a848d0052191a012c025003200bc318864716d200a609d862c804b006430e86310536116423f401980ca192a001c0030afe0094001804b0066023c1138029005a2e9c00c40298006012c0128bf9172205a46018187035600141dc804b17f202fc052849700522c4c107820301260f22019c27f0095000e0128a030066061c28b8033004a0ee404b803707b2000a01bc03302ce061c05f8bb5072e092403e85fb181a00c402f8bce806702cc09f4025817e11f40b58bfb009e0092013c06114cd00960b5802d017e12bc23e858b00c2015a011c1291851005e2ff808d085d005609f800a8027102c2048014801f29a452f816112a9002e0128067005a003c011800b05e62ea4042400b8046))) (q (q (ReplayFast.packedGroup 4 0x8741cb82e5019204a40738415077a06241b084a508c604945ef80d90302005400d82030346051c26784cb0ada154400e83f509ba107c3cf401d8f86161c3bf401b801601744fa80c0802b002c00082010156011c02e4011800204a45ef80c901ce023c01188e1185a01945bf8b07066e00a41498011024a18aa008c0010252023c5ef80590059002e032800700160f64039400b8002001c005812917be30340478015032e0cdc0a0812500e5002e0008007011e012c00a8197176a0a2c126400780ca00040038125001600b403f80110131003e146826300c2003a008c0070016000400885cd024a2dbc00e807502b2012400d401d800e002c092800100fe1014016400b800e012410e40078002001c005821d00f60f72005c001000e03245d38007171617c40164007800e000400e8bb3178e010c005802d16ae028a005c007001600740008bb3178e215c41c8bbb043e020409c801f004201541ee4021843a04241d483870a560cd40fe809a803f00045d98bc710ae20e40058081003d0076003800b01020004258827d107200740108043004a007c10e800102e604d415f883f005e073a012c0070042010c000802d004a01e4051834b00010096012802c8043001c00584b1000220e40408075178e018c00f802d0b121a2a00fc001043a) (ReplayFast.packedGroup 3 0x87c04e824a800b0054217800900220004047800b000a061c0c4821d043e004c1258017072614941cb4009802a00440058009043e005c5bf4015885600540088001011e002c00d802d11c2003c10f8225033a092a00dc01100160004002816915f6017410f8125049613ac1bb4015801600040978bdf040230cc02e812506ee072c5bf40118002032409480e717be004400a8001011e087401f803700890056000812917be0cdc0c080d90022002c1de814709962acc00a821d003600741e180ba803b1e740a384e50909006e0c087c9017a051c26584d30aa2166c1db843509061f5200ac0010b9a2e440058011011e)) (q (ReplayFast.packedGroup 2 0x140b5800b186609ec05a83d7004d000e0058001000a09ec0014005800a02fc00480150022002c0008065001e087c00c824b002e004c09c813702d2087403780410405004e00580110012003c00a821f002e092c00582250339003e0028001051a000a002c005005a005400480110002023c0058225001e) (ReplayFast.packedGroup 1 0xd000e002c000800502d609ec6198065057a000c00484b1015e159404f40098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15805 : (runProg 6 (evenMask 217) (s15805,get4 s15805 0) p15805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h13 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h118 h119 h120 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15805 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6567 u30 30) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1179 u85 85) u119 119),(R (R Z7476 u104 104) u111 111),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,(R (R Z2665 u113 113) u119 119),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨Z244,Z6910,Z244,Z244⟩,⟨(R Z1496 u125 125),(R (R Z7753 u30 30) u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R (R Z3180 u30 30) u54 54) u64 64),(R Z5001 u102 102)⟩,⟨⟨Z532,Z7071,Z532,Z532⟩,Z1818,Z3586,(R Z5305 u126 126)⟩,⟨⟨Z758,(R (R Z7301 u13 13) u104 104),Z758,Z758⟩,Z2196,Z3833,(R (R Z5700 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6767 u13 13),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1270 121),(R Z7574 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u53 Z2819 53),(R (R Z4812 u78 78) u91 91)⟩,⟨⟨(R u4 Z335 4),(R Z6942 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1565,(R (R Z7819 u46 46) u104 104),Z1565,Z1565⟩,Z3331,(R (R Z5048 u60 60) u124 124)⟩,⟨⟨(R u68 Z574 68),(R (R Z7136 u30 30) u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 Z1879 53),Z3637,(R (R Z5425 u91 91) u114 114)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z7352 u13 13) u64 64),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R (R Z2267 u48 48) u60 60),Z3882,(R Z5752 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6798,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1331,(R Z7642 u64 64),Z1331,Z1331⟩,(R u57 Z2927 57),(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨(R Z384 u104 104),(R Z6996 u30 30),(R Z384 u104 104),(R Z384 u104 104)⟩,(R u32 Z1612 32),Z3424,(R (R Z5146 u86 86) u126 126)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z7192 u30 30),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,(R u57 Z2086 57),Z3707,(R (R Z5479 u91 91) u126 126)⟩,⟨⟨(R u4 Z987 4),(R (R Z7388 u13 13) u46 46),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2414,Z4119,(R (R (R Z5826 u109 109) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6851,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z7689 u30 30),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u121 Z2982 121),(R Z4955 u91 91)⟩,⟨⟨Z476,(R Z7036 u64 64),Z476,Z476⟩,(R (R Z1761 u102 102) u114 114),Z3491,(R Z5229 u114 114)⟩,⟨⟨Z724,(R (R Z7256 u30 30) u64 64),Z724,Z724⟩,Z2169,Z3763,(R (R (R Z5563 u60 60) u109 109) u124 124)⟩,⟨⟨Z1082,(R Z7440 u46 46),Z1082,Z1082⟩,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z4544 u60 60) u124 124),(R Z6309 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6733,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1184 32),(R (R Z7483 u46 46) u111 111),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u120 Z2698 120),(R (R (R Z4748 u60 60) u78 78) u124 124)⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z6915,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z7762 u30 30) u64 64),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,Z3211,(R Z5010 u126 126)⟩,⟨⟨(R Z544 u91 91),(R Z7097 u30 30),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u4 Z1833 4),Z3594,(R (R (R Z5324 u60 60) u91 91) u124 124)⟩,⟨⟨(R u112 Z793 112),(R Z7305 u13 13),(R u112 Z793 112),(R u112 Z793 112)⟩,Z2219,Z3861,(R (R Z5714 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z6774 u13 13),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1288,(R Z7590 u30 30),Z1288,Z1288⟩,(R u120 (R u118 Z2898 118) 120),(R Z4850 u78 78)⟩,⟨⟨(R u4 Z345 4),Z6964,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1571,(R Z7835 u104 104),Z1571,Z1571⟩,Z3351,(R Z5056 u126 126)⟩,⟨⟨(R u68 Z583 68),(R Z7144 u64 64),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R Z1949 u46 46) u54 54),Z3644,(R (R Z5443 u91 91) u102 102)⟩,⟨⟨(R Z964 u91 91),(R (R (R Z7358 u13 13) u30 30) u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u112 Z2275 112),Z3886,(R (R Z5780 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z6825 u46 46),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1337,(R (R Z7649 u30 30) u111 111),Z1337,Z1337⟩,(R u121 Z2933 121),(R (R (R (R Z4901 u60 60) u78 78) u124 124) u126 126)⟩,⟨⟨(R u65 Z418 65),(R Z7006 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3430,(R Z5164 u86 86)⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z7201 u64 64),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,(R u121 Z2117 121),Z3726,(R (R (R (R Z5496 u60 60) u91 91) u114 114) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7393 u13 13) u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2418,Z4275,(R (R (R Z5836 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6871 u104 104) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7694 u30 30) u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,(R u57 Z3012 57),(R (R (R Z4963 u60 60) u91 91) u124 124)⟩,⟨⟨Z490,(R Z7049 u46 46),Z490,Z490⟩,Z1787,Z3505,(R (R (R Z5255 u60 60) u102 102) u124 124)⟩,⟨⟨Z733,(R Z7275 u111 111),Z733,Z733⟩,Z2178,Z3786,(R (R Z5585 u60 60) u124 124)⟩,⟨⟨Z1129,(R Z7448 u30 30),Z1129,Z1129⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4610 u60 60) u124 124),(R Z6489 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6742 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u120 Z1218 120),Z7510,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u53 Z2728 53),(R (R (R Z4781 u60 60) u78 78) u124 124)⟩,⟨⟨Z306,(R (R Z6928 u13 13) u46 46),Z306,Z306⟩,⟨(R u32 Z1554 32),(R (R Z7768 u30 30) u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z3235 u64 64),(R (R Z5026 u60 60) u124 124)⟩,⟨⟨(R u4 Z554 4),Z7123,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1838 4),Z3614,(R (R Z5387 u60 60) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z7331 u13 13) u64 64),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2230,Z3874,Z5724⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z6778 u13 13) u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1316,(R Z7601 u46 46),Z1316,Z1316⟩,(R u57 Z2914 57),(R (R (R Z4865 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z352 4),(R Z6978 u46 46),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1594,Z3357,(R (R Z5091 u86 86) u91 91)⟩,⟨⟨(R u68 Z590 68),(R (R Z7178 u13 13) u30 30),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1986,Z3671,(R (R (R Z5452 u91 91) u102 102) u126 126)⟩,⟨⟨Z970,(R (R Z7367 u13 13) u111 111),Z970,Z970⟩,(R Z2316 u46 46),(R Z4064 u91 91),(R (R (R Z5793 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z6835 u46 46),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1346,(R Z7659 u64 64),Z1346,Z1346⟩,(R u121 Z2944 121),(R (R Z4913 u86 86) u109 109)⟩,⟨⟨(R u65 Z427 65),(R Z7021 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1689 65),Z3456,(R (R (R Z5191 u60 60) u86 86) u124 124)⟩,⟨⟨Z710,(R Z7235 u111 111),Z710,Z710⟩,(R Z2131 u109 109),Z3733,(R (R Z5508 u91 91) u126 126)⟩,⟨⟨(R u68 Z1010 68),(R Z7413 u30 30),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2426 u48 48),(R (R (R Z4357 u60 60) u91 91) u124 124),(R (R (R Z5866 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z6882 u64 64) u111 111),Z175,Z175⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z7723 u46 46),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R u121 Z3037 121),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨Z512,(R Z7057 u13 13),Z512,Z512⟩,Z1799,Z3538,(R Z5266 u126 126)⟩,⟨⟨Z739,(R Z7290 u111 111),Z739,Z739⟩,Z2183,Z3801,(R Z5662 u102 102)⟩,⟨⟨Z1146,(R (R Z7452 u30 30) u64 64),Z1146,Z1146⟩,(R Z2585 u54 54),(R (R (R Z4682 u60 60) u114 114) u124 124),(R Z6537 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6761 u111 111),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1248 57),(R Z7522 u30 30),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2735 53),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z329,Z6935,Z329,Z329⟩,⟨(R u32 Z1559 32),(R Z7803 u104 104),(R u32 Z1559 32),(R u32 Z1559 32)⟩,(R (R (R Z3261 u111 111) u119 119) u125 125),(R (R Z5034 u109 109) u126 126)⟩,⟨⟨(R u4 Z561 4),(R Z7132 u30 30),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1859 68),Z3625,(R (R Z5416 u60 60) u124 124)⟩,⟨⟨Z885,(R (R Z7342 u13 13) u64 64),Z885,Z885⟩,(R Z2238 u111 111),Z3878,(R (R Z5744 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z6787 u104 104),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1325,(R Z7633 u30 30),Z1325,Z1325⟩,(R u57 Z2920 57),(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R u68 Z366 68),Z6983,(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R Z1601 u91 91) u96 96),Z3386,(R (R Z5101 u86 86) u91 91)⟩,⟨⟨Z639,(R (R Z7187 u13 13) u64 64),Z639,Z639⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3690,(R (R (R Z5461 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z980 4),(R (R Z7379 u13 13) u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2321 u13 13),Z4104,(R (R (R Z5814 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z6845 u30 30) u111 111),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1367,(R Z7681 u64 64),Z1367,Z1367⟩,(R u57 Z2952 57),(R Z4935 u126 126)⟩,⟨⟨Z440,(R Z7030 u64 64),Z440,Z440⟩,Z1729,Z3470,(R (R Z5214 u91 91) u109 109)⟩,⟨⟨Z714,(R Z7248 u30 30),Z714,Z714⟩,(R Z2157 u46 46),Z3739,(R (R Z5539 u60 60) u124 124)⟩,⟨⟨(R u68 Z1016 68),(R Z7433 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 Z2499 112),(R (R Z4411 u60 60) u124 124),(R Z6061 u30 30)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6904,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1474,(R (R Z7738 u30 30) u111 111),Z1474,Z1474⟩,(R u57 (R u53 Z3116 53) 57),(R Z4993 u102 102)⟩,⟨⟨Z518,(R (R Z7064 u13 13) u46 46),Z518,Z518⟩,Z1813,Z3563,(R Z5287 u109 109)⟩,⟨⟨Z748,(R Z7296 u13 13),Z748,Z748⟩,Z2187,Z3808,(R (R (R (R Z5684 u60 60) u102 102) u109 109) u124 124)⟩,⟨⟨Z1163,(R Z7458 u111 111),Z1163,Z1163⟩,Z2649,(R (R (R Z4721 u60 60) u124 124) u126 126),(R (R Z6553 u30 30) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z6716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1181 u85 85) u119 119),(R Z7477 u104 104),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,Z2666,(R Z4740 u78 78)⟩,⟨⟨Z248,Z6912,Z248,Z248⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R (R Z7758 u30 30) u64 64) u104 104),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z5004 u109 109)⟩,⟨⟨(R Z540 u91 91),(R Z7072 u30 30),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u4 Z1825 4),Z3589,(R (R (R Z5310 u60 60) u124 124) u126 126)⟩,⟨⟨(R u32 Z761 32),(R Z7302 u13 13),(R u32 Z761 32),(R u32 Z761 32)⟩,Z2198,Z3837,(R (R (R (R Z5705 u60 60) u102 102) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6768 u13 13),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1271 121),(R Z7575 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u53 Z2820 53),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z339 4),Z6944,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1566,(R (R Z7822 u64 64) u104 104),Z1566,Z1566⟩,Z3337,(R Z5049 u126 126)⟩,⟨⟨(R u68 Z577 68),(R Z7139 u104 104),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u53 Z1885 53),Z3639,(R (R (R Z5428 u60 60) u91 91) u124 124)⟩,⟨⟨Z917,(R (R Z7353 u13 13) u30 30),Z917,Z917⟩,(R (R Z2268 u48 48) u60 60),Z3883,(R (R Z5758 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z6803 u111 111),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1334,(R (R Z7646 u30 30) u104 104),Z1334,Z1334⟩,(R u57 Z2928 57),(R (R Z4882 u78 78) u109 109)⟩,⟨⟨Z387,(R (R Z6998 u30 30) u111 111),Z387,Z387⟩,(R u32 Z1614 32),Z3425,(R (R Z5157 u86 86) u109 109)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z7197,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u57 Z2089 57),Z3710,(R (R Z5483 u91 91) u109 109)⟩,⟨⟨(R u4 Z989 4),(R (R Z7389 u13 13) u111 111),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2415,(R (R Z4143 u86 86) u102 102),(R (R (R Z5829 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6852 u46 46),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z7691 u30 30) u104 104),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,Z2999,(R Z4957 u91 91)⟩,⟨⟨Z482,Z7038,Z482,Z482⟩,(R Z1762 u114 114),Z3496,(R (R Z5232 u60 60) u124 124)⟩,⟨⟨Z725,(R Z7261 u46 46),Z725,Z725⟩,Z2173,Z3775,(R (R Z5564 u109 109) u126 126)⟩,⟨⟨Z1088,(R Z7443 u64 64),Z1088,Z1088⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z4554,(R Z6361 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6734,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u32 Z1193 32),(R Z7486 u111 111),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u120 Z2699 120),(R Z4750 u78 78)⟩,⟨⟨Z301,(R Z6916 u64 64),Z301,Z301⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R Z7763 u30 30) u46 46) u111 111),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩,(R Z3232 u64 64),Z5011⟩,⟨⟨Z546,(R Z7114 u46 46),Z546,Z546⟩,(R u4 Z1834 4),Z3595,(R (R Z5370 u60 60) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z7306 u13 13) u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z2223,Z3866,Z5716⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z6775 u13 13) u46 46),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1302,(R (R Z7591 u30 30) u104 104),Z1302,Z1302⟩,(R u120 (R u118 Z2900 118) 120),(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R u4 Z346 4),(R Z6967 u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1572,(R (R (R Z7837 u46 46) u104 104) u111 111),Z1572,Z1572⟩,Z3352,(R (R Z5058 u86 86) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z7167 u46 46) u111 111),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1977,Z3645,(R (R (R Z5446 u91 91) u102 102) u109 109)⟩,⟨⟨(R Z967 u91 91),(R (R (R Z7359 u13 13) u30 30) u111 111),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u112 Z2279 112),(R (R Z3963 u60 60) u124 124),(R (R (R Z5786 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z6828 u64 64),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1338,(R (R Z7651 u30 30) u64 64),Z1338,Z1338⟩,(R u121 Z2934 121),(R (R (R Z4902 u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z421 65),(R Z7008 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1659,Z3451,(R (R (R Z5170 u86 86) u109 109) u126 126)⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z7212 u111 111),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,(R u121 Z2119 121),Z3727,(R (R (R Z5500 u60 60) u91 91) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z7394 u13 13) u46 46) u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2419,(R (R Z4302 u60 60) u124 124),(R (R Z5837 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z6873 u64 64) u104 104),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7696 u30 30) u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,(R u57 Z3013 57),(R (R Z4964 u91 91) u126 126)⟩,⟨⟨(R Z491 u78 78),(R Z7052 u64 64),(R Z491 u78 78),(R Z491 u78 78)⟩,Z1788,Z3527,(R (R Z5256 u102 102) u126 126)⟩,⟨⟨Z734,(R (R Z7280 u104 104) u111 111),Z734,Z734⟩,Z2179,Z3787,(R Z5586 u126 126)⟩,⟨⟨Z1134,(R (R Z7449 u30 30) u46 46),Z1134,Z1134⟩,(R u57 (R u53 Z2525 53) 57),(R (R (R Z4637 u60 60) u109 109) u124 124),(R Z6491 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6748 u13 13),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z7512 u30 30),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u53 Z2729 53),(R (R (R Z4796 u60 60) u78 78) u124 124)⟩,⟨⟨Z316,(R (R Z6929 u13 13) u111 111),Z316,Z316⟩,⟨(R u32 Z1555 32),(R Z7772 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z3237,(R Z5027 u126 126)⟩,⟨⟨(R u4 Z555 4),(R Z7124 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1848 68),Z3615,(R (R (R Z5394 u60 60) u109 109) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z7333 u13 13) u30 30),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2235,Z3875,(R (R (R Z5729 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6781,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1317,(R Z7602 u111 111),Z1317,Z1317⟩,(R u57 Z2916 57),(R Z4867 u78 78)⟩,⟨⟨(R u4 Z353 4),(R Z6979 u111 111),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1595,Z3359,(R (R (R Z5094 u86 86) u91 91) u109 109)⟩,⟨⟨(R u68 Z592 68),(R Z7179 u13 13),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1995,Z3675,(R (R Z5453 u91 91) u102 102)⟩,⟨⟨(R u4 Z973 4),(R (R Z7369 u13 13) u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2318 u13 13) u46 46),Z4080,(R (R Z5794 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z6842 u30 30) u104 104),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1347,(R Z7666 u64 64),Z1347,Z1347⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R Z4919 u86 86) u126 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z7023 u46 46) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1700 65),Z3458,(R (R Z5192 u86 86) u126 126)⟩,⟨⟨Z711,(R Z7237 u64 64),Z711,Z711⟩,Z2136,Z3735,(R (R (R Z5529 u60 60) u102 102) u124 124)⟩,⟨⟨(R u68 Z1012 68),(R Z7428 u104 104),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u112 Z2492 112),(R (R (R Z4358 u60 60) u91 91) u124 124),(R Z5868 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6897 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z7726 u64 64),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,(R u121 Z3039 121),(R Z4977 u126 126)⟩,⟨⟨Z514,(R (R Z7058 u13 13) u30 30),Z514,Z514⟩,Z1802,Z3540,(R Z5277 u109 109)⟩,⟨⟨Z742,(R (R Z7291 u64 64) u111 111),Z742,Z742⟩,Z2184,Z3803,(R (R Z5672 u102 102) u109 109)⟩,⟨⟨Z1151,(R Z7455 u104 104),Z1151,Z1151⟩,Z2634,(R (R (R Z4683 u60 60) u114 114) u124 124),(R Z6541 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6763 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1253 57),(R (R Z7528 u30 30) u111 111),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R u53 Z2736 53) u54 54),(R (R Z4808 u78 78) u91 91)⟩,⟨⟨Z330,(R Z6936 u30 30),Z330,Z330⟩,⟨(R u32 Z1560 32),(R Z7806 u104 104),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R (R Z3263 u111 111) u119 119) u125 125),(R Z5035 u109 109)⟩,⟨⟨(R u4 Z563 4),(R (R Z7133 u30 30) u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1860 68),Z3632,(R (R Z5419 u91 91) u102 102)⟩,⟨⟨Z888,(R (R Z7343 u13 13) u30 30),Z888,Z888⟩,(R Z2240 u111 111),Z3879,(R Z5745 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z6789 u46 46),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1326,Z7635,Z1326,Z1326⟩,(R u57 Z2921 57),(R Z4875 u78 78)⟩,⟨⟨(R u68 Z371 68),(R Z6991 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R Z1602 u91 91) u96 96),Z3413,(R (R (R Z5112 u60 60) u86 86) u124 124)⟩,⟨⟨(R Z646 u78 78),Z7189,(R Z646 u78 78),(R Z646 u78 78)⟩,(R Z2052 u48 48),Z3691,(R (R Z5462 u91 91) u126 126)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z7384 u13 13) u46 46) u104 104),(R u4 Z982 4),(R u4 Z982 4)⟩,(R (R (R (R Z2399 u78 78) u102 102) u109 109) u126 126),(R (R Z4110 u60 60) u124 124),(R (R Z5815 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z6846 u30 30),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1395 32),(R (R Z7684 u46 46) u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u57 Z2953 57),(R (R Z4949 u60 60) u124 124)⟩,⟨⟨Z461,(R (R Z7031 u46 46) u111 111),Z461,Z461⟩,Z1734,Z3472,(R Z5217 u91 91)⟩,⟨⟨Z715,(R (R Z7251 u30 30) u104 104),Z715,Z715⟩,(R Z2161 u46 46),Z3741,(R Z5540 u126 126)⟩,⟨⟨(R u53 Z1027 53),(R Z7434 u30 30),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R (R Z4491 u102 102) u114 114),(R Z6129 u30 30)⟩⟩,⟨⟨⟨Z228,Z6905,Z228,Z228⟩,⟨Z1476,(R (R Z7740 u30 30) u64 64),Z1476,Z1476⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4994 u102 102) u109 109)⟩,⟨⟨Z519,(R (R Z7065 u13 13) u111 111),Z519,Z519⟩,Z1814,Z3566,(R (R (R Z5289 u60 60) u109 109) u124 124)⟩,⟨⟨(R Z753 u111 111),(R (R Z7297 u13 13) u30 30),(R Z753 u111 111),(R Z753 u111 111)⟩,Z2188,Z3809,(R (R (R Z5685 u102 102) u109 109) u126 126)⟩,⟨⟨Z1172,(R Z7460 u64 64),Z1172,Z1172⟩,Z2659,(R (R (R Z4722 u60 60) u124 124) u126 126),(R (R Z6557 u30 30) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z6725 u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R Z7480 u111 111),Z1182,Z1182⟩,(R Z2690 u60 60),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z6913 u46 46),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z7759 u30 30) u46 46),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),Z5007⟩,⟨⟨Z541,(R Z7076 u104 104),Z541,Z541⟩,(R u4 Z1827 4),Z3591,(R (R Z5311 u60 60) u124 124)⟩,⟨⟨(R Z780 u48 48),(R (R Z7303 u13 13) u46 46),(R Z780 u48 48),(R Z780 u48 48)⟩,Z2207,Z3839,(R (R (R Z5706 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z6769 u13 13) u30 30),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1279 121),Z7576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2821 53),(R (R (R (R Z4846 u60 60) u78 78) u102 102) u124 124)⟩,⟨⟨(R u4 Z340 4),(R Z6945 u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1568,(R (R Z7827 u46 46) u111 111),Z1568,Z1568⟩,Z3339,(R (R (R Z5054 u60 60) u124 124) u126 126)⟩,⟨⟨(R u68 Z580 68),Z7140,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1937,Z3641,(R (R Z5429 u91 91) u126 126)⟩,⟨⟨Z935,(R (R (R Z7356 u13 13) u30 30) u104 104),Z935,Z935⟩,(R u112 Z2269 112),Z3884,(R (R (R Z5765 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z6808 u30 30),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1335,(R Z7647 u30 30),Z1335,Z1335⟩,(R u57 Z2929 57),(R (R (R (R Z4891 u60 60) u78 78) u114 114) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z7000 u30 30) u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1623 32),Z3427,(R (R (R Z5162 u60 60) u86 86) u124 124)⟩,⟨⟨Z663,(R Z7198 u46 46),Z663,Z663⟩,(R u57 Z2095 57),Z3712,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124)⟩,⟨⟨(R u4 Z990 4),(R (R Z7391 u13 13) u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2416,(R (R (R Z4178 u60 60) u86 86) u124 124),(R (R Z5830 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6853 u111 111),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z7692 u30 30),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R u57 Z3010 57),(R (R Z4958 u91 91) u109 109)⟩,⟨⟨(R Z487 u78 78),(R Z7043 u30 30),(R Z487 u78 78),(R Z487 u78 78)⟩,Z1765,Z3501,(R Z5233 u126 126)⟩,⟨⟨(R Z728 u13 13),(R Z7264 u64 64),(R Z728 u13 13),(R Z728 u13 13)⟩,Z2175,Z3778,(R (R Z5578 u60 60) u124 124)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7445 u30 30),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4578 u60 60) u124 124),(R Z6409 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6738 u30 30),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1205 u56 56),(R (R Z7487 u64 64) u111 111),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2716 u114 114) u124 124),(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124)⟩,⟨⟨Z302,(R Z6917 u13 13),Z302,Z302⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,(R Z3233 u64 64),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R u4 Z548 4),(R Z7117 u64 64),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1836 4),Z3596,(R (R Z5379 u60 60) u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R Z7316 u13 13) u46 46),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2224,Z3868,(R (R Z5722 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z6776 u13 13) u111 111),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1310 u30 30),(R Z7592 u30 30),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u120 Z2903 120),(R (R (R Z4856 u60 60) u78 78) u124 124)⟩,⟨⟨(R u4 Z347 4),(R Z6968 u111 111),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1573,(R (R (R Z7841 u64 64) u104 104) u111 111),Z1573,Z1573⟩,Z3353,(R Z5068 u86 86)⟩,⟨⟨(R u68 Z587 68),(R (R Z7171 u64 64) u111 111),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1982,Z3647,(R (R Z5449 u91 91) u102 102)⟩,⟨⟨(R Z968 u91 91),(R (R (R Z7361 u13 13) u30 30) u64 64),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u112 Z2281 112),(R (R (R Z4040 u60 60) u78 78) u124 124),(R (R Z5787 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z6829 u30 30),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1339,(R Z7656 u46 46),Z1339,Z1339⟩,(R u121 Z2937 121),(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R u65 Z422 65),(R Z7015 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),Z3452,(R (R Z5171 u86 86) u109 109)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z7224 u111 111),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u121 Z2123 121),Z3729,(R (R (R (R Z5506 u60 60) u91 91) u124 124) u126 126)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z7396 u13 13) u64 64) u111 111),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2420,(R (R Z4303 u60 60) u124 124),(R (R (R (R Z5860 u60 60) u114 114) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6875 u111 111),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1447,(R Z7701 u46 46),Z1447,Z1447⟩,(R u57 Z3015 57),(R Z4965 u91 91)⟩,⟨⟨(R Z492 u78 78),(R Z7055 u13 13),(R Z492 u78 78),(R Z492 u78 78)⟩,Z1789,Z3528,(R Z5260 u109 109)⟩,⟨⟨Z736,(R Z7284 u111 111),Z736,Z736⟩,Z2180,Z3789,(R Z5654 u102 102)⟩,⟨⟨Z1135,(R (R Z7450 u30 30) u111 111),Z1135,Z1135⟩,Z2576,(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z6493 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6754 u30 30),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z7514,Z1235,Z1235⟩,(R u53 Z2731 53),(R (R Z4802 u78 78) u91 91)⟩,⟨⟨Z327,(R (R Z6931 u13 13) u64 64),Z327,Z327⟩,⟨(R u32 Z1557 32),(R (R Z7791 u46 46) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R (R Z3258 u111 111) u119 119) u125 125),Z5028⟩,⟨⟨(R u4 Z557 4),(R Z7128 u30 30),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1853 68),Z3619,(R (R Z5395 u109 109) u126 126)⟩,⟨⟨Z877,(R (R Z7339 u13 13) u46 46),Z877,Z877⟩,(R Z2236 u111 111),Z3876,(R (R Z5730 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z6783 u30 30),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1319,(R Z7617 u64 64),Z1319,Z1319⟩,(R u57 Z2917 57),(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R u68 Z361 68),(R Z6981 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1599,Z3382,(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124)⟩,⟨⟨Z595,(R (R Z7184 u13 13) u46 46),Z595,Z595⟩,(R (R (R (R Z2024 u101 101) u104 104) u111 111) u119 119),Z3677,(R (R Z5456 u91 91) u109 109)⟩,⟨⟨(R u4 Z976 4),(R (R Z7373 u13 13) u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z2319 u13 13) u46 46),Z4082,(R Z5795 u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6843 u30 30),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1349,(R Z7672 u64 64),Z1349,Z1349⟩,Z2946,(R Z4920 u86 86)⟩,⟨⟨(R u65 Z430 65),(R (R Z7026 u64 64) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1706 u101 101) u113 113),Z3467,(R (R Z5210 u91 91) u102 102)⟩,⟨⟨Z712,(R Z7238 u30 30),Z712,Z712⟩,Z2145,Z3737,(R Z5531 u102 102)⟩,⟨⟨(R u68 Z1013 68),(R Z7430 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u112 Z2493 112),(R (R (R Z4359 u60 60) u91 91) u124 124),(R (R (R Z5872 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6900 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z7731 u64 64) u111 111),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,(R (R Z3050 u91 91) u124 124),Z4978⟩,⟨⟨Z515,(R (R Z7062 u13 13) u104 104),Z515,Z515⟩,Z1805,Z3545,(R (R Z5282 u60 60) u124 124)⟩,⟨⟨Z743,(R Z7294 u13 13),Z743,Z743⟩,Z2185,Z3805,(R (R (R Z5677 u60 60) u102 102) u124 124)⟩,⟨⟨Z1160,Z7456,Z1160,Z1160⟩,Z2639,(R (R Z4698 u60 60) u124 124),(R (R Z6545 u30 30) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6764 u13 13),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1254 57),(R (R Z7530 u30 30) u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u53 Z2817 53),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124)⟩,⟨⟨Z332,(R Z6940 u104 104),Z332,Z332⟩,⟨(R u32 Z1562 32),Z7810,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u120 (R u112 Z3298 112) 120),(R (R (R Z5044 u60 60) u114 114) u124 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z7134 u30 30) u111 111),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1864 68),Z3633,(R Z5420 u91 91)⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R (R Z7349 u13 13) u46 46),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,Z2242,Z3880,(R (R (R Z5750 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z6790 u111 111),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1328,(R Z7639 u46 46),Z1328,Z1328⟩,(R u57 Z2922 57),(R (R Z4878 u78 78) u109 109)⟩,⟨⟨(R u68 Z372 68),(R Z6992 u30 30),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1604 u91 91) u96 96),Z3420,(R (R (R Z5136 u86 86) u102 102) u126 126)⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z7190,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,(R (R Z2055 u48 48) u56 56),Z3692,(R (R (R Z5470 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z984 4),(R (R (R Z7385 u13 13) u104 104) u111 111),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2412,(R (R Z4112 u60 60) u124 124),(R Z5816 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6847 u30 30) u64 64),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1396,(R (R Z7686 u64 64) u111 111),Z1396,Z1396⟩,(R u57 Z2954 57),(R Z4952 u91 91)⟩,⟨⟨Z462,(R Z7034 u111 111),Z462,Z462⟩,Z1735,Z3488,(R (R (R Z5219 u60 60) u91 91) u124 124)⟩,⟨⟨Z722,(R Z7252 u30 30),Z722,Z722⟩,Z2166,Z3754,(R (R Z5556 u60 60) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z7435,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R (R Z4501 u60 60) u102 102) u124 124),(R Z6193 u30 30)⟩⟩,⟨⟨⟨Z230,Z6906,Z230,Z230⟩,⟨Z1479,(R (R Z7744 u30 30) u46 46),Z1479,Z1479⟩,(R u57 (R u53 Z3123 53) 57),(R (R (R Z4999 u60 60) u102 102) u124 124)⟩,⟨⟨Z523,(R Z7066 u13 13),Z523,Z523⟩,Z1815,Z3574,(R (R Z5290 u109 109) u126 126)⟩,⟨⟨(R Z754 u111 111),(R Z7298 u13 13),(R Z754 u111 111),(R Z754 u111 111)⟩,Z2189,Z3823,(R (R Z5686 u102 102) u109 109)⟩,⟨⟨(R (R Z1177 u85 85) u119 119),(R Z7465 u111 111),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,(R (R Z2660 u113 113) u119 119),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z6561 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6727 u46 46),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1183,Z7481,Z1183,Z1183⟩,(R (R Z2691 u56 56) u60 60),(R Z4746 u78 78)⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),(R Z6914 u111 111),(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z7760 u30 30) u111 111),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R (R (R Z3183 u30 30) u46 46) u54 54),(R (R Z5009 u60 60) u124 124)⟩,⟨⟨(R Z543 u91 91),Z7077,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1831 4),Z3593,(R Z5312 u126 126)⟩,⟨⟨(R u112 Z791 112),(R (R Z7304 u13 13) u111 111),(R u112 Z791 112),(R u112 Z791 112)⟩,Z2217,Z3854,(R (R Z5707 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z6773 u13 13) u104 104),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1280 121),Z7586,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u120 (R u118 Z2896 118) 120),(R (R (R Z4847 u78 78) u102 102) u126 126)⟩,⟨⟨(R u4 Z341 4),(R Z6958 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1569,(R (R Z7831 u64 64) u111 111),Z1569,Z1569⟩,Z3341,(R (R Z5055 u60 60) u124 124)⟩,⟨⟨(R u68 Z581 68),(R Z7141 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1945 u46 46) u54 54),Z3642,(R Z5430 u91 91)⟩,⟨⟨Z938,(R (R Z7357 u13 13) u30 30),Z938,Z938⟩,(R u112 Z2273 112),Z3885,(R (R (R Z5776 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z6823 u104 104),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1336,(R (R Z7648 u30 30) u46 46),Z1336,Z1336⟩,(R u121 Z2930 121),(R (R (R Z4895 u60 60) u78 78) u124 124)⟩,⟨⟨(R u65 Z415 65),(R Z7005 u46 46),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3428,(R (R Z5163 u86 86) u126 126)⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),Z7200,(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,(R u121 Z2112 121),Z3725,(R (R (R Z5486 u91 91) u109 109) u126 126)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z7392 u13 13) u46 46) u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2417,(R (R Z4242 u60 60) u124 124),(R (R (R (R Z5835 u60 60) u109 109) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z6855 u64 64),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7693 u30 30) u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u57 Z3011 57),(R Z4961 u91 91)⟩,⟨⟨(R Z488 u78 78),Z7048,(R Z488 u78 78),(R Z488 u78 78)⟩,Z1782,Z3503,(R Z5253 u102 102)⟩,⟨⟨Z732,(R Z7269 u111 111),Z732,Z732⟩,Z2177,Z3780,(R (R (R Z5584 u60 60) u124 124) u126 126)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7447 u30 30) u104 104),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4579 u60 60) u124 124),(R Z6453 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u120 Z1215 120),Z7501,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u53 Z2726 53),(R (R Z4769 u78 78) u91 91)⟩,⟨⟨Z303,(R Z6923 u13 13),Z303,Z303⟩,⟨Z1553,(R (R (R Z7767 u30 30) u64 64) u111 111),Z1553,Z1553⟩,(R Z3234 u64 64),(R Z5021 u109 109)⟩,⟨⟨(R u4 Z551 4),(R Z7118 u30 30),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1837 4),Z3613,(R Z5382 u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R Z7328 u13 13) u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2225,Z3873,(R Z5723 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6777 u13 13),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1311 u30 30),(R (R Z7596 u30 30) u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u120 (R (R Z2910 u104 104) u119 119) 120),(R Z4858 u78 78)⟩,⟨⟨(R u4 Z351 4),(R Z6970 u64 64),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1593,(R (R Z7843 u46 46) u111 111),Z1593,Z1593⟩,Z3355,(R (R Z5071 u86 86) u126 126)⟩,⟨⟨(R u68 Z589 68),(R Z7173 u13 13),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1984,Z3651,(R (R (R (R Z5451 u60 60) u91 91) u102 102) u124 124)⟩,⟨⟨(R Z969 u91 91),(R (R Z7366 u13 13) u46 46),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2292 u124 124),Z4056,(R (R Z5790 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z6831,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1340,(R Z7657 u111 111),Z1340,Z1340⟩,(R u121 Z2938 121),(R Z4910 u86 86)⟩,⟨⟨(R u65 Z424 65),(R Z7018 u46 46),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1680,Z3455,(R (R (R (R Z5190 u60 60) u86 86) u124 124) u126 126)⟩,⟨⟨Z705,(R Z7226 u64 64),Z705,Z705⟩,(R u121 Z2125 121),Z3732,(R (R (R Z5507 u60 60) u91 91) u124 124)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7397 u13 13) u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2421,(R Z4330 u91 91),(R (R (R Z5861 u60 60) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z6878 u46 46) u111 111),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1469 u30 30),(R Z7704 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z3036 121),Z4970⟩,⟨⟨Z493,(R Z7056 u13 13),Z493,Z493⟩,Z1796,Z3531,(R (R Z5265 u60 60) u124 124)⟩,⟨⟨Z737,(R (R Z7287 u46 46) u111 111),Z737,Z737⟩,Z2182,Z3799,(R Z5658 u102 102)⟩,⟨⟨Z1137,(R Z7451 u30 30),Z1137,Z1137⟩,(R Z2581 u54 54),(R (R Z4643 u109 109) u126 126),(R Z6533 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6760 u46 46),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),Z7520,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2732 53),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z328,Z6934,Z328,Z328⟩,⟨(R u32 Z1558 32),(R (R Z7795 u64 64) u111 111),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R (R Z3259 u119 119) u125 125),(R (R (R Z5033 u60 60) u109 109) u124 124)⟩,⟨⟨(R u4 Z560 4),(R (R Z7131 u30 30) u104 104),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1854 68),Z3620,(R (R (R Z5415 u60 60) u124 124) u126 126)⟩,⟨⟨Z882,(R (R Z7340 u13 13) u111 111),Z882,Z882⟩,(R Z2237 u111 111),Z3877,(R Z5731 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1320,(R (R Z7631 u64 64) u111 111),Z1320,Z1320⟩,(R u57 Z2918 57),(R (R (R Z4873 u60 60) u78 78) u124 124)⟩,⟨⟨(R u68 Z365 68),(R Z6982 u30 30),(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1600 u91 91) u96 96),Z3385,(R (R (R Z5100 u86 86) u91 91) u126 126)⟩,⟨⟨Z637,(R (R Z7185 u13 13) u111 111),Z637,Z637⟩,(R (R (R (R Z2027 u101 101) u104 104) u111 111) u119 119),Z3689,(R Z5459 u91 91)⟩,⟨⟨(R u4 Z978 4),(R (R Z7376 u13 13) u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2320 u13 13) u46 46),Z4088,(R (R Z5808 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z6844 u30 30) u46 46),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1358,(R (R Z7677 u64 64) u104 104),Z1358,Z1358⟩,(R u57 Z2951 57),Z4926⟩,⟨⟨Z436,(R Z7028 u111 111),Z436,Z436⟩,Z1712,Z3469,(R Z5211 u91 91)⟩,⟨⟨Z713,Z7239,Z713,Z713⟩,Z2151,Z3738,Z5533⟩,⟨⟨(R u68 Z1015 68),(R Z7431 u111 111),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u112 Z2496 112),(R (R Z4410 u60 60) u124 124),(R Z5989 u30 30)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z6901 u13 13),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1473 u13 13),(R (R Z7737 u30 30) u46 46),(R Z1473 u13 13),(R Z1473 u13 13)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4991 u102 102)⟩,⟨⟨Z517,(R Z7063 u13 13),Z517,Z517⟩,Z1808,Z3547,(R Z5283 u126 126)⟩,⟨⟨Z745,(R Z7295 u13 13),Z745,Z745⟩,Z2186,Z3806,(R Z5679 u102 102)⟩,⟨⟨Z1161,(R Z7457 u46 46),Z1161,Z1161⟩,Z2648,(R (R Z4699 u60 60) u124 124),(R Z6549 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6766 u13 13),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1268 121),Z7567,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u53 Z2818 53),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨Z334,Z6941,Z334,Z334⟩,⟨(R u32 Z1563 32),(R Z7811 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z3317,(R (R Z5045 u114 114) u126 126)⟩,⟨⟨(R u4 Z566 4),(R Z7135 u30 30),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u53 Z1874 53),Z3635,(R (R Z5423 u91 91) u109 109)⟩,⟨⟨(R Z914 u114 114),(R (R Z7350 u13 13) u111 111),(R Z914 u114 114),(R Z914 u114 114)⟩,(R Z2264 u48 48),Z3881,(R (R Z5751 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z6796 u30 30),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1330,Z7641,Z1330,Z1330⟩,(R u57 Z2926 57),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124)⟩,⟨⟨(R u68 Z377 68),(R (R Z6995 u30 30) u104 104),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 Z1611 32),Z3422,(R Z5143 u86 86)⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z7191,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,(R (R Z2056 u48 48) u56 56),Z3696,(R (R (R Z5478 u60 60) u91 91) u124 124)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z7387 u13 13) u64 64) u104 104),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2413,Z4117,(R (R (R (R Z5825 u60 60) u109 109) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6850 u104 104),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1418 u60 60),(R Z7688 u30 30),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u57 Z2956 57),(R (R Z4954 u91 91) u102 102)⟩,⟨⟨Z464,(R (R Z7035 u64 64) u111 111),Z464,Z464⟩,Z1736,Z3489,(R (R Z5220 u91 91) u126 126)⟩,⟨⟨Z723,(R (R Z7254 u30 30) u111 111),Z723,Z723⟩,Z2167,Z3756,(R Z5557 u126 126)⟩,⟨⟨(R u53 Z1038 53),Z7439,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u112 (R Z2503 u111 111) 112),(R (R Z4542 u60 60) u124 124),(R (R Z6253 u13 13) u30 30)⟩⟩,⟨⟨⟨Z237,(R Z6907 u30 30),Z237,Z237⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z7747 u30 30) u64 64),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,(R (R (R Z3179 u46 46) u54 54) u64 64),(R (R Z5000 u102 102) u126 126)⟩,⟨⟨Z526,(R (R Z7067 u13 13) u64 64),Z526,Z526⟩,Z1816,Z3575,(R (R Z5304 u60 60) u124 124)⟩,⟨⟨(R Z756 u111 111),(R Z7299 u13 13),(R Z756 u111 111),(R Z756 u111 111)⟩,Z2194,Z3830,(R (R (R Z5699 u60 60) u102 102) u124 124)⟩,⟨⟨(R (R Z1178 u85 85) u119 119),(R Z7474 u104 104),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,(R (R Z2662 u113 113) u119 119),(R (R Z4726 u60 60) u124 124),(R (R Z6565 u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15805 ok15805)
