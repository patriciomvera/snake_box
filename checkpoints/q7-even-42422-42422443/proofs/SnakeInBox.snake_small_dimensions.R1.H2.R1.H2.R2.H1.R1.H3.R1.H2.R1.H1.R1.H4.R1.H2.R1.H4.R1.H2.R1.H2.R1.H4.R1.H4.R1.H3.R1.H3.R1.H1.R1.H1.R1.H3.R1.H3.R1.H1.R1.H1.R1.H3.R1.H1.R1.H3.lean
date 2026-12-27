import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1026919677798285319) (lf 90119) (lf 90119)) (node (lf 1417387) (lf 113256140750878) (lf 1417387) (lf 1417387)) (node (lf 114912858300559) (lf 1144039658134208608) (lf 114912858300559) (lf 114912858300559)) (node (lf 958547) (lf 1044953871544025176) (lf 958547) (lf 958547))) (node (node (lf 13624254603) (lf 8926265434) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 1026915279752134700) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 1022431475763118118) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 83418980732527781374738436) (lf 98962489376796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341815) (lf 116554273030198) (lf 4228341815) (lf 4228341815)) (node (lf 53332689936415) (lf 7674512145478718750734) (lf 53332689936415) (lf 53332689936415)) (lf 3424597)) (node (node (lf 10551960982613777399830) (lf 126450683035676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436416069) (lf 9371873843126332932172) (lf 5436416069) (lf 5436416069)) (node (lf 15638257865) (lf 828750302701617178) (lf 15638257865) (lf 15638257865)) (lf 9060139036))) (node (node (node (lf 1597587) (lf 9060614198) (lf 1597587) (lf 1597587)) (node (lf 3288702989) (lf 139646433181726) (lf 3288702989) (lf 3288702989)) (node (lf 8781587041621250719886) (lf 1022425976460066828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 8191291208715307974694) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835723) (lf 125353251962980) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517749035156) (lf 1135006070465806388) (lf 99517749035156) (lf 99517749035156)) (node (lf 103367511432038939215151126) (lf 1022435875957178438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227925)) (node (node (lf 84023517546404981246148614) (lf 139646432886812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 175926021652528) (lf 1144040757645852726) (lf 175926021652528) (lf 175926021652528)) (node (lf 139652943757518) (lf 1153030365788028942) (lf 139652943757518) (lf 139652943757518)) (lf 3514795)) (node (node (lf 1351717) (lf 139646433361948) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1135019264605814860) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 999889287967916068) (lf 1941731) (lf 1941731)) (lf 7516422149))) (node (node (node (lf 1171591) (lf 1135009369739460666) (lf 1171591) (lf 1171591)) (node (lf 11879669903) (lf 9371756731943835041836) (lf 11879669903) (lf 11879669903)) (node (lf 101553901283135817486237712) (lf 1022407285433204758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1040507) (lf 8191327250706466537534) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 112155286552604) (lf 5435957263) (lf 5435957263)) (node (lf 12416622745) (lf 9298113875234985246772) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 17181728988) (lf 53332287348821) (lf 53332287348821)) (lf 3211559)) (node (node (lf 14563877015) (lf 112156629106716) (lf 14563877015) (lf 14563877015)) (node (lf 117111747289283) (lf 954865381624414266) (lf 117111747289283) (lf 117111747289283)) (node (lf 64328477483045) (lf 120957017686036) (lf 64328477483045) (lf 64328477483045)) (lf 3457393)) (node (node (lf 8412526040113757855876) (lf 98962086723614) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124497688531386380) (lf 1135020364117442638) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 999895885037682736) (lf 7315693645) (lf 7315693645)) (lf 117656670355486))) (node (node (node (lf 1384581) (lf 1135020364855738446) (lf 1384581) (lf 1384581)) (node (lf 1071961176328683662) (lf 9371864818334892130348) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14430134467) (lf 124807724400708) (lf 14430134467) (lf 14430134467)) (node (lf 141304358887647) (lf 8191327260602071187536) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1543675923) (lf 954857684640038940) (lf 1543675923) (lf 1543675923)) (node (lf 1024059) (lf 1135006070466281524) (lf 1024059) (lf 1024059)) (node (lf 139103053717709) (lf 936836692819181580) (lf 139103053717709) (lf 139103053717709)) (lf 3293509)) (node (node (lf 102264984453258) (lf 116554273030172) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393167559) (lf 102262098362426) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 936836693490270230) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473789)) (node (node (lf 3825606697) (lf 954865381221548062) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 117654187360342) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 936856485370658884) (lf 7449927759) (lf 7449927759)) (lf 837764097751072812)))) (node (node (node (node (lf 286739) (lf 1135006071070359604) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 116554273030174) (lf 1400995) (lf 1400995)) (node (lf 131406606508239) (lf 9371981942711529554020) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 17181671584) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 7516930053) (lf 11476885643) (lf 11476885643)) (node (lf 3825639461) (lf 1026915280557473836) (lf 3825639461) (lf 3825639461)) (node (lf 972894631594852500) (lf 1022425978875985968) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293449)) (node (node (lf 117110136316053) (lf 1135006070465789980) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341879) (lf 117655261069366) (lf 8523341879) (lf 8523341879)) (node (lf 52232909938719) (lf 792721504877281294) (lf 52232909938719) (lf 52232909938719)) (lf 3277145)) (node (node (lf 1319064) (lf 125351037239324) (lf 1319064) (lf 1319064)) (node (lf 7047094345) (lf 8412679180088710447180) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 120957017735194) (lf 909421) (lf 909421)) (lf 112159112134684))) (node (node (node (lf 172037) (lf 927843786880041018) (lf 172037) (lf 172037)) (node (lf 95119232770189) (lf 1135032458745249822) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 124805308334094) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 990899681972748336) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891447050372) (lf 138547391594608) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 8412553066105004310580) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 1022435876628267088) (lf 119311441748119) (lf 119311441748119)) (lf 3227927)) (node (node (lf 117657945956486) (lf 963872580610506780) (lf 117657945956486) (lf 117657945956486)) (node (lf 13624713411) (lf 7600977394952135344186) (lf 13624713411) (lf 13624713411)) (node (lf 193520556818520) (lf 140752253468686) (lf 193520556818520) (lf 193520556818520)) (lf 3506533)) (node (node (lf 88255274378863047984037892) (lf 954857684640038942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107521035) (lf 963883575995449422) (lf 6107521035) (lf 6107521035)) (node (lf 1958091) (lf 855775199403425830) (lf 1958091) (lf 1958091)) (lf 138547391594524))) (node (node (node (lf 139271) (lf 963882479369502796) (lf 139271) (lf 139271)) (node (lf 12819243151) (lf 1144008871808253996) (lf 12819243151) (lf 12819243151)) (node (lf 941365585509941392) (lf 1022431474689376278) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065756268) (lf 8560181070686570725444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956877) (lf 6040043548) (lf 9731956877) (lf 9731956877)) (node (lf 3959775259) (lf 98963563429940) (lf 3959775259) (lf 3959775259)) (node (lf 12691760790363645214744) (lf 990869992742436876) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3309873)) (node (node (lf 12416458905) (lf 1135019264605519900) (lf 12416458905) (lf 12416458905)) (node (lf 125908377247941) (lf 963872580879171642) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598382910851810972958756) (lf 6789140490831622602772) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3391859)) (node (node (lf 10847144904496058220550) (lf 1135006070465789982) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 116554675732564) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 882806692772347960) (lf 16980484325) (lf 16980484325)) (lf 8926265374))) (node (node (node (lf 1646737) (lf 116557158940756) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 954857685445673004) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 15235514528) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754603065566) (lf 1153043564356943952) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 10403094675) (lf 1026915279751708700) (lf 10403094675) (lf 10403094675)) (node (lf 8389091357) (lf 102260621656118) (lf 8389091357) (lf 8389091357)) (node (lf 16913244364) (lf 1044923083876270092) (lf 16913244364) (lf 16913244364)) (lf 3293511)) (node (node (lf 1946378253) (lf 116555749425180) (lf 1946378253) (lf 1946378253)) (node (lf 127007486173379) (lf 9298185936127558189114) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999238) (lf 140748227002390) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3408255)) (node (node (lf 11879653543) (lf 1026922976333217822) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 1144031961552781398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 936857584882286662) (lf 1958119) (lf 1958119)) (lf 963864887183458348)))) (node (node (node (node (lf 1138823) (lf 113258757996598) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 117653784674334) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1144052852273938544) (lf 113813078204559) (lf 113813078204559)) (node (lf 1728691) (lf 7231952429390097743908) (lf 1728691) (lf 1728691))) (node (node (lf 42333143965709) (lf 138547391594586) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171285) (lf 9371981911925203976236) (lf 7852171285) (lf 7852171285)) (node (lf 48934106587207) (lf 1044959919931719728) (lf 48934106587207) (lf 48934106587207)) (lf 3244301)) (node (node (lf 954862087049461892) (lf 116553870131228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705567) (lf 125351037239350) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364418639) (lf 120957017636878) (lf 69825364418639) (lf 69825364418639)) (lf 3473755)) (node (node (lf 1335331) (lf 139646433230876) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 9371909871923351961676) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 990888685379911706) (lf 909411) (lf 909411)) (lf 117656670355484))) (node (node (node (lf 1220741) (lf 963872583899070522) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 138546787516446) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1022431474152505358) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248755897) (lf 990906279579484216) (lf 17248755897) (lf 17248755897))) (node (node (lf 81605370651179753903570950) (lf 139646433361927) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855638) (lf 918833286473154612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631495) (lf 1044959922079203408) (lf 122609976631495) (lf 122609976631495)) (lf 3522847)) (node (node (lf 3825410071) (lf 1035930175722176540) (lf 3825410071) (lf 3825410071)) (node (lf 14161633475) (lf 8486421110491804434490) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 720660612706942996) (lf 827491) (lf 827491)) (lf 3342697)) (node (node (lf 125905692565667) (lf 1135001672419213342) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 9371909873022863589454) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 1044926383753330726) (lf 1663147) (lf 1663147)) (lf 94566925828126))) (node (node (node (lf 598057) (lf 1026932874152804428) (lf 598057) (lf 598057)) (node (lf 12819161231) (lf 837764095133827116) (lf 12819161231) (lf 12819161231)) (node (lf 1728595) (lf 124805308432410) (lf 1728595) (lf 1728595)) (node (lf 17181941980) (lf 990906280519008326) (lf 17181941980) (lf 17181941980))) (node (node (lf 10805715085) (lf 7516438556) (lf 10805715085) (lf 10805715085)) (node (lf 104466155454634) (lf 98963563479092) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368585) (lf 720658413146783756) (lf 14564368585) (lf 14564368585)) (lf 3391803)) (node (node (lf 32437673631771) (lf 113255738097692) (lf 32437673631771) (lf 32437673631771)) (node (lf 8412670172895966150788) (lf 9371909862027747311674) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 8191210134026410508308) (lf 128108474179749) (lf 128108474179749)) (lf 3252619)) (node (node (lf 1035920284480454790) (lf 6442893342) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 1135023662652145748) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484269) (lf 1044936279357980728) (lf 16980484269) (lf 16980484269)) (lf 138547391594526))) (node (node (node (lf 7379454317793767374980) (lf 117656670437462) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318323159184) (lf 963864884700430380) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510599237843) (lf 1022408385884373028) (lf 121510599237843) (lf 121510599237843)) (node (lf 17249067261) (lf 1153049062854688862) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013723795) (lf 1144008871808172060) (lf 12013723795) (lf 12013723795)) (node (lf 368669) (lf 102262098051126) (lf 368669) (lf 368669)) (node (lf 53332690034775) (lf 1153018271025725452) (lf 53332690034775) (lf 53332690034775)) (lf 3457357)) (node (node (lf 52228882915351) (lf 117654187327516) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 9371981919621785370682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 990900779739562006) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539327)) (node (node (lf 12416524453) (lf 1144016568389681182) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 7516979290) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 140750777221190) (lf 62129856913489) (lf 62129856913489)) (lf 94566926385196)))) (node (node (node (node (lf 1204363) (lf 8926265398) (lf 1204363) (lf 1204363)) (node (lf 3020251173) (lf 6443188254) (lf 3020251173) (lf 3020251173)) (node (lf 131405532684431) (lf 124805308317708) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 1044956070835716132) (lf 8389566517) (lf 8389566517))) (node (node (lf 81000834017446539126980612) (lf 9060614240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 918833285130797108) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1044959920468590648) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 47832447000599) (lf 125351036895260) (lf 47832447000599) (lf 47832447000599)) (node (lf 516153) (lf 125351842578486) (lf 516153) (lf 516153)) (node (lf 139652943757518) (lf 7305658328797149446158) (lf 139652943757518) (lf 139652943757518)) (lf 3375457)) (node (node (lf 12013838499) (lf 126451354222620) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 112157703012428) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 828752502127525924) (lf 811083) (lf 811083)) (lf 8926265372))) (node (node (node (lf 122887) (lf 1026922978548154426) (lf 122887) (lf 122887)) (node (lf 1062946280693907596) (lf 810742496966901804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 1022418280415428628) (lf 62127843418129) (lf 62127843418129)) (node (lf 17181638840) (lf 1153043562746331192) (lf 17181638840) (lf 17181638840))) (node (node (lf 927820697673220230) (lf 94560953024540) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825655849) (lf 9371873829932193398836) (lf 3825655849) (lf 3825655849)) (node (lf 972895731106496662) (lf 999917871176597592) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260709)) (node (node (lf 5973155865) (lf 927853678659469340) (lf 5973155865) (lf 5973155865)) (node (lf 97926090784102505085681668) (lf 8486430117691059191866) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 828750302298963988) (lf 1859779) (lf 1859779)) (lf 3285391)) (node (node (lf 125906229502117) (lf 918833285130780702) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 1026933971449806926) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 882802294725836848) (lf 8389533805) (lf 8389533805)) (lf 112159112134686))) (node (node (node (lf 1384583) (lf 1026933973798649934) (lf 1384583) (lf 1384583)) (node (lf 1071961176731369638) (lf 7822338316140471222316) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6107619411) (lf 124805711134758) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 999920076843630662) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14027071633) (lf 94561624227868) (lf 14027071633) (lf 14027071633)) (node (lf 855786745484361882) (lf 1026919678603984948) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12765696389844703002650) (lf 792721504743063564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522881)) (node (node (lf 102264984453258) (lf 113257214492700) (lf 102264984453258) (lf 102264984453258)) (node (lf 56630687948871) (lf 1135009369000984634) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062975421309026468) (lf 747685509140365334) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375485)) (node (node (lf 3825541159) (lf 138546787041310) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 1144030862041153620) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211047) (lf 120959031050302) (lf 7584211047) (lf 7584211047)) (lf 139647037456414))) (node (node (node (lf 1812062219) (lf 117656670568534) (lf 1812062219) (lf 1812062219)) (node (lf 12550840499) (lf 94564443177004) (lf 12550840499) (lf 12550840499)) (node (lf 121510330785941) (lf 140752723410980) (lf 121510330785941) (lf 121510330785941)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 927840484519739420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389042221) (lf 112157702848566) (lf 8389042221) (lf 8389042221)) (node (lf 53332690001999) (lf 999920072951316492) (lf 53332690001999) (lf 53332690001999)) (lf 3440975)) (node (node (lf 34636696838159) (lf 1135024762163740700) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528773) (lf 7896134317226884448332) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 1153035863883120662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 94566925828124)) (node (node (lf 15637881001) (lf 112157702848542) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 138546787516506) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 1044949473497514064) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 98964972421172))))) (node (node (node (node (node (lf 548871) (lf 1026919680147488820) (lf 548871) (lf 548871)) (node (lf 11611234467) (lf 113257214492702) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945543) (lf 126451354222688) (lf 122609573945543) (lf 122609573945543)) (node (lf 958515) (lf 140751985180760) (lf 958515) (lf 958515))) (node (node (lf 10403045515) (lf 9060483162) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 94565516967980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510330671253) (lf 1044959919260631078) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 83418980840614172431630340) (lf 1026919677798285340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341791) (lf 116554675683382) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 720658413281001486) (lf 69825498701855) (lf 69825498701855)) (lf 3424599)) (node (node (lf 10551960982613777399822) (lf 7516930076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5973286981) (lf 954875277229064268) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 855771900465889306) (lf 15638257833) (lf 15638257833)) (lf 102263507337244))) (node (node (node (lf 1597603) (lf 138547391594550) (lf 1597603) (lf 1597603)) (node (lf 3020201997) (lf 7516979230) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125297806) (lf 1022431474018287628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 8560118009296671146032) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552868493) (lf 1135032459349426276) (lf 112711552868493) (lf 112711552868493)) (node (lf 101167217803412) (lf 1144013269854765108) (lf 101167217803412) (lf 101167217803412)) (node (lf 103367511432038389123694614) (lf 1022439174492110918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3277077)) (node (node (lf 118207768879251) (lf 918836583665713180) (lf 118207768879251) (lf 118207768879251)) (node (lf 4765294659) (lf 138546787516470) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1153035863346249742) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 55528357437477) (lf 1144052852273938460) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302231115) (lf 1144026463994773580) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1044925284241702948) (lf 1941707) (lf 1941707)) (lf 8926396444))) (node (node (node (lf 1237127) (lf 1144016568860000314) (lf 1237127) (lf 1237127)) (node (lf 12819243175) (lf 1026915279751790636) (lf 12819243175) (lf 12819243175)) (node (lf 114912858316945) (lf 1022408384944848918) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007707) (lf 1153043563148984382) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 113254932398108) (lf 3288473613) (lf 3288473613)) (node (lf 101716906541208) (lf 9371900851529957670964) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348809) (lf 140752723886174) (lf 53332287348809) (lf 53332287348809)) (lf 3309863)) (node (node (lf 10805780629) (lf 1026932871938015260) (lf 10805780629) (lf 10805780629)) (node (lf 125908377182403) (lf 954865382027067450) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 999887088139354132) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 1368103) (lf 98962489376798) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 1144027563506401358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501005) (lf 1044931881311469616) (lf 8389501005) (lf 8389501005)) (lf 117656804573214))) (node (node (node (lf 1646725) (lf 1144027564110495822) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 7822347323339725979692) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 124807858618438) (lf 14430134419) (lf 14430134419)) (node (lf 141304358887615) (lf 999920077514719312) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812111379) (lf 963864884028997660) (lf 1812111379) (lf 1812111379)) (node (lf 3959857197) (lf 9372080995515052818484) (lf 3959857197) (lf 3959857197)) (node (lf 138553297895628) (lf 972865489838211084) (lf 138553297895628) (lf 138553297895628)) (lf 3342661)) (node (node (lf 102264984453258) (lf 116554675683356) (lf 102264984453258) (lf 102264984453258)) (node (lf 127007486189767) (lf 1135009369001033786) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 120957017702422) (lf 131407277777095) (lf 131407277777095)) (lf 3506557)) (node (node (lf 7046832169) (lf 963872580610506782) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 117655261102166) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 120959433703492) (lf 8523735119) (lf 8523735119)) (lf 918828890909671468)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013270325116980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1532075) (lf 116554675683358) (lf 1532075) (lf 1532075)) (node (lf 122609573945487) (lf 1144039658134306916) (lf 122609573945487) (lf 122609573945487)) (node (lf 111830139851395718072385586) (lf 1044957170078908510) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624369291) (lf 8926396506) (lf 13624369291) (lf 13624369291)) (node (lf 3825639445) (lf 9298185928430976794668) (lf 3825639445) (lf 3825639445)) (node (lf 990909030104334484) (lf 1022431476434206768) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326217)) (node (node (lf 810731505810817156) (lf 1144013269854748700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341855) (lf 125351037190198) (lf 8523341855) (lf 8523341855)) (node (lf 69825364451407) (lf 828750301896310798) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 1319056) (lf 126450683084828) (lf 1319056) (lf 1319056)) (node (lf 7047159881) (lf 8486466156383682871372) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 999887088542007322) (lf 893027) (lf 893027)) (lf 112159246352412))) (node (node (node (lf 303109) (lf 954865384510095418) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 1144039658134208542) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1022408384407977998) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 990906279042613296) (lf 7986667575) (lf 7986667575))) (node (node (lf 918828891648401540) (lf 138547525812336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 30239992635415) (lf 9297996781644673400884) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 120960238510160) (lf 122610110881991) (lf 122610110881991)) (lf 3326231)) (node (node (lf 117657878806662) (lf 102260621656092) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161584323) (lf 7896125300132025040954) (lf 14161584323) (lf 14161584323)) (node (lf 193520556818512) (lf 1153043559927758862) (lf 193520556818512) (lf 193520556818512)) (lf 3424615)) (node (node (lf 88255274414891845003001860) (lf 94564040146974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 963883576398102606) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 882796797167697958) (lf 1958059) (lf 1958059)) (lf 138547525812252))) (node (node (node (lf 204817) (lf 112159112249420) (lf 204817) (lf 204817)) (node (lf 16040583345) (lf 7600896322462261133356) (lf 16040583345) (lf 16040583345)) (node (lf 114912791199888) (lf 1022435872735952918) (lf 114912791199888) (lf 114912791199888)) (node (lf 141304224653533) (lf 1153035866970128452) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805715087) (lf 6442696732) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 1135006070466101300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384981) (lf 720657313635139596) (lf 14564384981) (lf 14564384981)) (lf 3408183)) (node (node (lf 14563942553) (lf 1144026463994478620) (lf 14563942553) (lf 14563942553)) (node (lf 7822338331541218279556) (lf 963872581281824826) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076771388835266596) (lf 7674584206371291693076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424627)) (node (node (lf 88859811120682653817520134) (lf 1144013269854748702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 1026937269984641108) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 936849888300892216) (lf 15906676941) (lf 15906676941)) (lf 125353251864606))) (node (node (node (lf 1384601) (lf 1135023663256404052) (lf 1384601) (lf 1384601)) (node (lf 11216124826914660876304) (lf 8412670155297269645356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327403610181) (lf 124809469231198) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754603065534) (lf 1153049061915164752) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 12013707411) (lf 1035922479140667420) (lf 12013707411) (lf 12013707411)) (node (lf 434221) (lf 102261024309302) (lf 434221) (lf 434221)) (node (lf 138553297895628) (lf 140748226920460) (lf 138553297895628) (lf 138553297895628)) (lf 3342663)) (node (node (lf 1946329101) (lf 1135023662652096540) (lf 1946329101) (lf 1946329101)) (node (lf 127008023044291) (lf 9371972912422530613306) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999206) (lf 7305658333195195957270) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3441023)) (node (node (lf 12416524455) (lf 1035930175722176542) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 8486529212276024311894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 120959567921222) (lf 17114718415) (lf 17114718415)) (lf 94566926204972)))) (node (node (node (node (lf 1204359) (lf 116557158711350) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 117654187327518) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 15235022971) (lf 122609439694991) (lf 122609439694991)) (node (lf 15168323762) (lf 7674674287159932289060) (lf 15168323762) (lf 15168323762))) (node (node (lf 42334217805837) (lf 139647037456474) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973740197) (lf 1135001672419770412) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 140752723509296) (lf 52232775721031) (lf 52232775721031)) (lf 3260685)) (node (node (lf 954862087250813060) (lf 117653515976732) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216672799) (lf 7516979254) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418591) (lf 999887087736700942) (lf 69825364418591) (lf 69825364418591)) (lf 3490139)) (node (node (lf 2617548835) (lf 125351842578460) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 112157702963276) (lf 15638012103) (lf 15638012103)) (node (lf 1007727) (lf 990906277566218266) (lf 1007727) (lf 1007727)) (lf 117656804573212))) (node (node (node (lf 1351813) (lf 102263507599418) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 139646433361950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 124805308383252) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638143161) (lf 8191291218610912624696) (lf 15638143161) (lf 15638143161))) (node (node (lf 9961593089371192508422) (lf 139647037456496) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730988573316399126) (lf 927840485325258804) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609976533143) (lf 140751447810128) (lf 122609976533143) (lf 122609976533143)) (lf 3178789)) (node (node (lf 5972893719) (lf 102262098051100) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 918836586081779770) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 7674539170375017906196) (lf 843875) (lf 843875)) (lf 3359083)) (node (node (lf 125906229436579) (lf 1144008871808172062) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 113256140849230) (lf 13893197963) (lf 13893197963)) (node (lf 1071986468854513834) (lf 140748629737510) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 98965106622494))) (node (node (node (lf 79791760605869320014184452) (lf 112159112429644) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16040386703) (lf 8412553061706957799468) (lf 16040386703) (lf 16040386703)) (node (lf 5839167571) (lf 1022413882771505178) (lf 5839167571) (lf 5839167571)) (node (lf 16980476124) (lf 8191291226307494019142) (lf 16980476124) (lf 16980476124))) (node (node (lf 11879456909) (lf 138546786844700) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 1135006070466150452) (lf 104466155454618) (lf 104466155454618)) (node (lf 14564368537) (lf 1153003977374351372) (lf 14564368537) (lf 14564368537)) (lf 3522875)) (node (node (lf 50029859676187) (lf 113256140750876) (lf 50029859676187) (lf 50029859676187)) (node (lf 8412670172896167501956) (lf 102261024571450) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1062977070778040516) (lf 140752253517844) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3449251)) (node (node (lf 1384489) (lf 125351036895262) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1144030862041104468) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 140749837697080) (lf 15906480301) (lf 15906480301)) (lf 138546786844679))) (node (node (node (lf 1138699) (lf 117656804655190) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8412679162496524402732) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1022418281489170468) (lf 119311307530437) (lf 119311307530437)) (lf 17249059068)) (node (node (lf 14161207443) (lf 98959670804508) (lf 14161207443) (lf 14161207443)) (node (lf 1024045) (lf 1135009369000722486) (lf 1024045) (lf 1024045)) (node (lf 53332690034767) (lf 7674674273965792755724) (lf 53332690034767) (lf 53332690034767)) (lf 3490125)) (node (node (lf 34636696870927) (lf 1026938369496236060) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 1135009369001164858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 8191246163922941165590) (lf 1908841) (lf 1908841)) (lf 8925724700)) (node (node (lf 15637749925) (lf 927853678659469342) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 139646433230938) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129722695761) (lf 972891879459455056) (lf 62129722695761) (lf 62129722695761)) (lf 94565516541959)))) (node (node (node (node (lf 1335435) (lf 125353251864630) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 125351037190174) (lf 24741897609229) (lf 24741897609229)) (node (lf 131406606491791) (lf 1022407284762116108) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564565) (lf 6789194543922755797030) (lf 7852564565) (lf 7852564565))) (node (node (lf 81000834017453136196747268) (lf 138547391594592) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101167217918116) (lf 954862082686631988) (lf 101167217918116) (lf 101167217918116)) (node (lf 47834326425623) (lf 1044959921273897028) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 47832447049751) (lf 126450682740764) (lf 47832447049751) (lf 47832447049751)) (node (lf 516145) (lf 1135032458745249846) (lf 516145) (lf 516145)) (node (lf 14967029966) (lf 7674638246268285353998) (lf 14967029966) (lf 14967029966)) (lf 3408225)) (node (node (lf 12013854883) (lf 1135033558256893980) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 1135019264605683788) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 855774099891798052) (lf 614443) (lf 614443)) (lf 9060483100))) (node (node (node (lf 188423) (lf 1026922978682372154) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 810742497369554988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 1022431474555158548) (lf 62128917192777) (lf 62128917192777)) (node (lf 15571026104) (lf 8191246185913173721150) (lf 15571026104) (lf 15571026104))) (node (node (lf 1187857) (lf 98959536406556) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 954862083089530932) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962077846) (lf 1022439175700070488) (lf 999917878962077846) (lf 999917878962077846)) (lf 3309861)) (node (node (lf 10268893333) (lf 954875276826345500) (lf 10268893333) (lf 10268893333)) (node (lf 97926681079912863791333380) (lf 927843785336537146) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 855771900063236116) (lf 1859747) (lf 1859747)) (lf 3375473)) (node (node (lf 6641602578041397330052) (lf 927840484519739422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386436) (lf 113257214640206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 936845490254381104) (lf 7584194637) (lf 7584194637)) (lf 112159246352414))) (node (node (node (lf 1646727) (lf 1035941173053407310) (lf 1646727) (lf 1646727)) (node (lf 1071953479747289230) (lf 7896125292435443646508) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14430150867) (lf 124806382223408) (lf 14430150867) (lf 14430150867)) (node (lf 14093884496544902398014) (lf 140752253927494) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14027202705) (lf 837764092583575580) (lf 14027202705) (lf 14027202705)) (node (lf 483381) (lf 9371972909123995729972) (lf 483381) (lf 483381)) (node (lf 12765696389844702937114) (lf 828750301762093068) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3547567)) (node (node (lf 10403070090) (lf 1135020364117164060) (lf 10403070090) (lf 10403070090)) (node (lf 98530627489893313900199942) (lf 1144016568389943354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 792721505414152214) (lf 65427989127207) (lf 65427989127207)) (lf 3391869)) (node (node (lf 7046766631) (lf 139646432886814) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 1035944470044786772) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523751535) (lf 999903581619077182) (lf 8523751535) (lf 8523751535)) (lf 810742499852582956))) (node (node (node (lf 9597722763) (lf 1135024762768031830) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1026915279752085548) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1022418281623388198) (lf 117112149942421) (lf 117112149942421)) (lf 3514795)) (node (node (lf 1220629) (lf 954862082686615580) (lf 1220629) (lf 1220629)) (node (lf 8389042205) (lf 1135019264605519926) (lf 8389042205) (lf 8389042205)) (node (lf 69825498701911) (lf 1044956069225103372) (lf 69825498701911) (lf 69825498701911)) (lf 3457359)) (node (node (lf 52228882882575) (lf 1144031961552699420) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416071) (lf 8412643151291691417676) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960348811304) (lf 140752253534230) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 94567060045852)) (node (node (lf 1400875) (lf 1135019264605519902) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 139646433362010) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 140751448309840) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98965106638900))))) (node (node (node (node (node (lf 155659) (lf 1035926879402246196) (lf 155659) (lf 155659)) (node (lf 12550774955) (lf 1135020364117164062) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967751) (lf 138546787516512) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 122060555944030) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 125353251864666) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1135001672419639340) (lf 1482805) (lf 1482805)) (node (lf 990910679573217476) (lf 140752723427366) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227913)) (node (node (lf 83418980840616371656237060) (lf 1035926877187244060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8523341883) (lf 116555749425206) (lf 8523341883) (lf 8523341883)) (node (lf 52232909938767) (lf 8191029986742780477454) (lf 52232909938767) (lf 52232909938767)) (lf 3178841)) (node (node (lf 10805772432) (lf 138546787336220) (lf 10805772432) (lf 10805772432)) (node (lf 7047028805) (lf 9298113888429124780108) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 936836693758705690) (lf 15638241481) (lf 15638241481)) (lf 102258473926663))) (node (node (node (lf 7158066364012550996100) (lf 139646903238710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 138546787385374) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 1022435872064864268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 7969849220534656024624) (lf 8523800631) (lf 8523800631))) (node (node (lf 774698310208405636) (lf 1144039658604183652) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638441930791) (lf 7822257255745224917044) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (lf 3293461)) (node (node (lf 83573018345606) (lf 927843783054671900) (lf 83573018345606) (lf 83573018345606)) (node (lf 5033730115) (lf 139646433361974) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457315920) (lf 8191327224318187470862) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424613)) (node (node (lf 55528894341157) (lf 810742494416699422) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107537483) (lf 954876376740692046) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 792724804620124198) (lf 1941675) (lf 1941675)) (lf 7516422151))) (node (node (node (lf 1368199) (lf 1144016568994218042) (lf 1368199) (lf 1368199)) (node (lf 11879637135) (lf 94565516623916) (lf 11879637135) (lf 11879637135)) (node (lf 114912791199944) (lf 1022413882503069718) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007675) (lf 7674737355146901635140) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 116553869934620) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9298122882434240004148) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 140753059471464) (lf 53332287348761) (lf 53332287348761)) (lf 3326247)) (node (node (lf 12416393365) (lf 1035940071326973980) (lf 12416393365) (lf 12416393365)) (node (lf 117111747322053) (lf 8412670162993851039802) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 1044923084413141012) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506545)) (node (node (lf 56628540153895) (lf 1026919677798285342) (lf 56628540153895) (lf 56628540153895)) (node (lf 12249124497688531337228) (lf 963886874530332756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389500973) (lf 140749300826160) (lf 8389500973) (lf 8389500973)) (lf 8926216222))) (node (node (node (lf 1253521) (lf 116557158760532) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 8412643133699505373228) (lf 7583703085) (lf 7583703085)) (node (lf 963886882651390098) (lf 124808529707088) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141304358756543) (lf 1044956073788506192) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1812127763) (lf 94564040146972) (lf 1812127763) (lf 1812127763)) (node (lf 3959791645) (lf 918836583665713206) (lf 3959791645) (lf 3959791645)) (node (lf 14832795852) (lf 120957017620492) (lf 14832795852) (lf 14832795852)) (lf 3211591)) (node (node (lf 15944730714125) (lf 1026937269984591900) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023060679) (lf 1144016568389992506) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 999887088273571862) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 7046897705) (lf 102260621656094) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 1144031961552732246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 999906880153960516) (lf 17114718439) (lf 17114718439)) (lf 927836090298646572)))) (node (node (node (node (lf 1138821) (lf 102263507337270) (lf 1138821) (lf 1138821)) (node (lf 1400971) (lf 116555749425182) (lf 1400971) (lf 1400971)) (node (lf 131405666967695) (lf 1135033558256975974) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 140752387833950) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 7516930055) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 9371972904725949218860) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573102740) (lf 1022435874480783408) (lf 990910679573102740) (lf 990910679573102740)) (lf 3178765)) (node (node (lf 954846693886673028) (lf 102258474139676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148511) (lf 7516930102) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909873183) (lf 855771899660582926) (lf 52232909873183) (lf 52232909873183)) (lf 3391835)) (node (node (lf 10805772432) (lf 7516979228) (lf 10805772432) (lf 10805772432)) (node (lf 13490512069) (lf 963882477960216652) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1044923084815794202) (lf 893003) (lf 893003)) (lf 113258757996572))) (node (node (node (lf 565253) (lf 954865384644313146) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 126451354222622) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 1022413881966198798) (lf 62127843434573) (lf 62127843434573)) (node (lf 17248887001) (lf 140752253747248) (lf 17248887001) (lf 17248887001))) (node (node (lf 1171471) (lf 139646433361925) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 7600977391653600460852) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 124809335406672) (lf 122610110881943) (lf 122610110881943)) (lf 3408159)) (node (node (lf 1253401) (lf 102261024309276) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 918836584605384762) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769360) (lf 720658413683654676) (lf 193520556769360) (lf 193520556769360)) (lf 3457383)) (node (node (lf 88255274414894044227608580) (lf 94564442800158) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758980291) (lf 8486466157483194499150) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 936839992696242214) (lf 1859787) (lf 1859787)) (lf 139646903238684))) (node (node (node (lf 335889) (lf 112159112298572) (lf 335889) (lf 335889)) (node (lf 16040468623) (lf 7822257251347178405932) (lf 16040468623) (lf 16040468623)) (node (lf 114912791167120) (lf 1022439171270885398) (lf 114912791167120) (lf 114912791167120)) (node (lf 140754468831452) (lf 999920076709412932) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 11879456911) (lf 125351036698652) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276715) (lf 1144013269855060020) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384969) (lf 7231790286609372577804) (lf 14564384969) (lf 14564384969)) (lf 3424567)) (node (node (lf 14564139161) (lf 954876376337989660) (lf 14564139161) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 8486466146488078221370) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 7231952420594004721684) (lf 130307766132933) (lf 130307766132933)) (lf 3473779)) (node (node (lf 10847144912192706764806) (lf 102258474139678) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 112713566560397) (lf 1035944469373599828) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 120958628397112) (lf 15906676909) (lf 15906676909)) (lf 126452897726494))) (node (node (node (lf 1646745) (lf 1144030862511161428) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 9371900847131911159852) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 127558583844968) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754602934462) (lf 140752254074968) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 14161191059) (lf 94565516541980) (lf 14161191059) (lf 14161191059)) (node (lf 434205) (lf 1026922976333217846) (lf 434205) (lf 434205)) (node (lf 138553297895628) (lf 7231862344203410636812) (lf 138553297895628) (lf 138553297895628)) (lf 3375437)) (node (node (lf 17044242358287) (lf 1144030862041055260) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 1035930176393625658) (lf 127008023109831) (lf 127008023109831)) (node (lf 8781695141208057757862) (lf 7674674279463350894614) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473791)) (node (node (lf 15637749927) (lf 102262098051102) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1135024762163953750) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089199) (lf 999907979665588294) (lf 2089199) (lf 2089199)) (lf 1026915281966759980)))) (node (node (node (node (lf 1335431) (lf 117656670355510) (lf 1335431) (lf 1335431)) (node (lf 3288703019) (lf 1135024762163740702) (lf 3288703019) (lf 3288703019)) (node (lf 131406606491847) (lf 127558583541864) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 990893084097576996) (lf 8389566565) (lf 8389566565))) (node (node (lf 80999653353768227677749252) (lf 126452897726560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740181) (lf 1144008871808729132) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1022424879901212728) (lf 52232775720983) (lf 52232775720983)) (lf 3326221)) (node (node (lf 1237015) (lf 6040240156) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 138546787385398) (lf 17114325179) (lf 17114325179)) (node (lf 69825364353055) (lf 1044923084010487822) (lf 69825364353055) (lf 69825364353055)) (lf 3539291)) (node (node (lf 11208532131) (lf 1135032458745249820) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1026932871938179148) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1153035864151556122) (lf 909387) (lf 909387)) (lf 8926216220))) (node (node (node (lf 1613957) (lf 102263641817146) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 1144052852273938462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1022407285298987028) (lf 62128917192781) (lf 62128917192781)) (node (lf 17181769944) (lf 1044956072177893432) (lf 17181769944) (lf 17181769944))) (node (node (lf 13892722831) (lf 1144052852743716988) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 927840485727911988) (lf 1515577) (lf 1515577)) (node (lf 999917878962176198) (lf 140752723771472) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195173)) (node (node (lf 3825410069) (lf 1135009369000722460) (lf 3825410069) (lf 3825410069)) (node (lf 1613893) (lf 927843783860142138) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 738678309751390228) (lf 1876195) (lf 1876195)) (lf 3391851)) (node (node (lf 99517413531813) (lf 98959670804510) (lf 99517413531813) (lf 99517413531813)) (node (lf 927853687049044106) (lf 113257214591054) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941613) (lf 828759099197292592) (lf 1941613) (lf 1941613)) (lf 102263507337246))) (node (node (node (lf 1187975) (lf 963883579015348302) (lf 1187975) (lf 1187975)) (node (lf 16040583311) (lf 837764096207568940) (lf 16040583311) (lf 16040583311)) (node (lf 6107603027) (lf 1044959918455324698) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 1153035867104346182) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 139646432690204) (lf 14026940557) (lf 14026940557)) (node (lf 104466155389082) (lf 1144013269855109172) (lf 104466155389082) (lf 104466155389082)) (node (lf 977398781112287384) (lf 720660612170072076) (lf 977398781112287384) (lf 977398781112287384)) (lf 3350935)) (node (node (lf 50031738724379) (lf 1026933971449659420) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 1035930175722438714) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040484) (lf 720660612841160726) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3187075)) (node (node (lf 2751782949) (lf 126450682740766) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 116555749523540) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 936853186835775550) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 138547525812254))) (node (node (node (lf 1006739467) (lf 1026938371710943318) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 963864885774172204) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1022431475628900388) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 12013756563) (lf 837768490630152220) (lf 12013756563) (lf 12013756563)) (node (lf 1024029) (lf 1144016568389681206) (lf 1024029) (lf 1024029)) (node (lf 69825498701915) (lf 990906276626694156) (lf 69825498701915) (lf 69825498701915)) (lf 3359055)) (node (node (lf 52228882915343) (lf 1035945568885194780) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489772093574) (lf 1144016568390123578) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243941) (lf 990906277297782806) (lf 62129454243941) (lf 62129454243941)) (lf 9059942428)) (node (node (lf 12416589993) (lf 963882476215304222) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 125351842578522) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 120960239009872) (lf 62129454063665) (lf 62129454063665)) (lf 1135001673023848492)))) (node (node (node (node (lf 1597579) (lf 126452897726518) (lf 1597579) (lf 1597579)) (node (lf 3020251149) (lf 7516930078) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092566125297862) (lf 1022413881831981068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852564533) (lf 8560081975002093977638) (lf 7852564533) (lf 7852564533))) (node (node (lf 81000834017453136398098436) (lf 139646903238752) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101167217918100) (lf 98962086740020) (lf 101167217918100) (lf 101167217918100)) (node (lf 52232641372183) (lf 140752723673156) (lf 52232641372183) (lf 52232641372183)) (lf 3178773)) (node (node (lf 84022336846697872777953286) (lf 7516635164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228325425) (lf 1144039658134208566) (lf 4228325425) (lf 4228325425)) (node (lf 17047478486) (lf 1153018271159943182) (lf 17047478486) (lf 17047478486)) (lf 3473761)) (node (node (lf 12013887651) (lf 1144040757645852700) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 1144026463994642508) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 936838893184614436) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 125353386082332))) (node (node (node (lf 319495) (lf 102263641997370) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 810742498443296812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 1044959918052671508) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753059381432) (lf 990906279982137406) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1140973581) (lf 3624124444) (lf 1140973581) (lf 1140973581)) (node (lf 11511025036863824265240) (lf 954862083492184116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917328870719638) (lf 1044959922616074328) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326245)) (node (node (lf 10805780631) (lf 963882476215304220) (lf 10805780631) (lf 10805780631)) (node (lf 97926681115941660810297348) (lf 9371873833230728282170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 936836693356052500) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 8412490009117514285188) (lf 954862082686615582) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12248998395249496195084) (lf 1135020364117311566) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584194605) (lf 972874287273410608) (lf 7584194605) (lf 7584194605)) (lf 113258757996574))) (node (node (node (lf 1187973) (lf 113258624057422) (lf 1187973) (lf 1187973)) (node (lf 1071961176731369614) (lf 918828888426643500) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14295916739) (lf 124806919094328) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544365527102) (lf 1153043563685855302) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7674638256168252850316) (lf 918828887084204060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 483373) (lf 1035926877858742324) (lf 483373) (lf 483373)) (node (lf 12765696388194831515674) (lf 855771899526365196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195205)) (node (node (lf 12483518610) (lf 1144027563506122780) (lf 12483518610) (lf 12483518610)) (node (lf 98531217785703672605851654) (lf 1026922976333529146) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 828750302433181718) (lf 57731273252903) (lf 57731273252903)) (lf 3416479)) (node (node (lf 3825541157) (lf 918836583665713182) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 1144030862041284692) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211023) (lf 1044939577892864062) (lf 7584211023) (lf 7584211023)) (lf 94566925910060))) (node (node (node (lf 10403029131) (lf 1144031962022789206) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 94565516918828) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 1022424878693253158) (lf 121510599237829) (lf 121510599237829)) (lf 3547567)) (node (node (lf 46732801187861) (lf 963869282075574300) (lf 46732801187861) (lf 46732801187861)) (node (lf 8388976669) (lf 113257214492726) (lf 8388976669) (lf 8388976669)) (node (lf 53332690001951) (lf 140752253452300) (lf 53332690001951) (lf 53332690001951)) (lf 3490127)) (node (node (lf 52231030431767) (lf 6443188252) (lf 52231030431767) (lf 52231030431767)) (node (lf 5973286983) (lf 927853680941187148) (lf 5973286983) (lf 5973286983)) (node (lf 13282160193960214593576) (lf 1153043560464629782) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 98964972404764)) (node (node (lf 3959791659) (lf 963883575726948382) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 1144052852273938522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 120960775880792) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 954862085975212084))))) (node (node (node (node (node (lf 548875) (lf 98964972896308) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 1144027563506122782) (lf 11611234443) (lf 11611234443)) (node (lf 114912858267791) (lf 139646433362016) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 127558114082920) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 125353386082394) (lf 13624270987) (lf 13624270987)) (node (lf 3557187605) (lf 1144008871808598060) (lf 3557187605) (lf 3557187605)) (node (lf 990910679573217428) (lf 1022424879364341808) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260681)) (node (node (lf 117110136283283) (lf 98963563118620) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309023) (lf 1035945568885194806) (lf 4228309023) (lf 4228309023)) (node (lf 69825364451415) (lf 720660612304289806) (lf 69825364451415) (lf 69825364451415)) (lf 3227993)) (node (node (lf 10805772432) (lf 139646433181724) (lf 10805772432) (lf 10805772432)) (node (lf 5973352521) (lf 963882476886474828) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 972865490777735194) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 102263641554972))) (node (node (node (lf 106501) (lf 918836587625283642) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 139646433230878) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 1044959917515800588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 990896383437815856) (lf 7986798679) (lf 7986798679))) (node (node (lf 918813498284261508) (lf 126452763590758) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638441930775) (lf 837768493180338228) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748167) (lf 140752723689542) (lf 119311441748167) (lf 119311441748167)) (lf 3162391)) (node (node (lf 963853893275631750) (lf 954865381221548060) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 1144052852273938486) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 999920073085534222) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457381)) (node (node (lf 88253503491431971867082756) (lf 837764092583575582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107553867) (lf 9371900865823608832078) (lf 6107553867) (lf 6107553867)) (node (lf 1958115) (lf 828753601639153702) (lf 1958115) (lf 1958115)) (lf 9060614172))) (node (node (node (lf 1630343) (lf 927853682484691020) (lf 1630343) (lf 1630343)) (node (lf 16040468647) (lf 1135001672419295276) (lf 16040468647) (lf 16040468647)) (node (lf 941365585509941392) (lf 1022425977131155478) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072701) (lf 990900782826569796) (lf 2072701) (lf 2072701))) (node (node (lf 5436219409) (lf 117653515780124) (lf 5436219409) (lf 5436219409)) (node (lf 4228341787) (lf 98962489688116) (lf 4228341787) (lf 4228341787)) (node (lf 53332287332377) (lf 720654015100207116) (lf 53332287332377) (lf 53332287332377)) (lf 3162411)) (node (node (lf 14563877013) (lf 112157702848540) (lf 14563877013) (lf 14563877013)) (node (lf 125907840344261) (lf 8486457139288823463994) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 140748226986004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359091)) (node (node (lf 10846928731713944436742) (lf 98963563118622) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121510062301387) (lf 9371909876321398472788) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 855785095008075832) (lf 7315497005) (lf 7315497005)) (lf 9060433950))) (node (node (node (lf 1384593) (lf 116557293027412) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 954857685043019820) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 124809066578008) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 140752254009424) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10134659219) (lf 94564442800156) (lf 10134659219) (lf 10134659219)) (node (lf 8389091373) (lf 963872580610506806) (lf 8389091373) (lf 8389091373)) (node (lf 16913244372) (lf 999887087602483212) (lf 16913244372) (lf 16913244372)) (lf 3227975)) (node (node (lf 1946378261) (lf 1035944469373550620) (lf 1946378261) (lf 1946378261)) (node (lf 118211393151171) (lf 1026922977138868282) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 1044923084547358742) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 11342766245) (lf 102261024309278) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 117655261151318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 1044942876427747396) (lf 16040911055) (lf 16040911055)) (lf 954857687928700972)))) (node (node (node (node (lf 1204357) (lf 112159112134710) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 1135023662652096542) (lf 12550758563) (lf 12550758563)) (node (lf 122609439695047) (lf 1144040757645934694) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859763) (lf 140753058922600) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 9060614234) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 1035922479812231212) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 124809335144496) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 7822230218758660702340) (lf 113254932594716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216705591) (lf 138546787336246) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451359) (lf 936836692953399310) (lf 69825364451359) (lf 69825364451359)) (lf 3440987)) (node (node (lf 10805772432) (lf 138546787385372) (lf 10805772432) (lf 10805772432)) (node (lf 14027399367) (lf 9298122895628379537484) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 140748227035162) (lf 892971) (lf 892971)) (lf 116557158711324))) (node (node (node (lf 1155205) (lf 963872583764852794) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 1135033558256893982) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 1022425976594284558) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248886969) (lf 1153043562209460272) (lf 17248886969) (lf 17248886969))) (node (node (lf 9961376916589078724614) (lf 139646903238768) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855654) (lf 7896125296833490157620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1022439175163199568) (lf 119311441649815) (lf 119311441649815)) (lf 3490079)) (node (node (lf 1677910037) (lf 1026922976333217820) (lf 1677910037) (lf 1677910037)) (node (lf 14161600707) (lf 918836585008037946) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 990874391325884436) (lf 1859683) (lf 1859683)) (lf 3309929)) (node (node (lf 99517413499043) (lf 1026915279751708702) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758980235) (lf 963883577471844430) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 999890387479543846) (lf 1859755) (lf 1859755)) (lf 139647037456412))) (node (node (node (lf 598033) (lf 112159246516300) (lf 598033) (lf 598033)) (node (lf 12819193999) (lf 837764094731173932) (lf 12819193999) (lf 12819193999)) (node (lf 114912656949392) (lf 1044959918186889238) (lf 114912656949392) (lf 114912656949392)) (node (lf 17181941996) (lf 140752253911108) (lf 17181941996) (lf 17181941996))) (node (node (lf 14026940559) (lf 126450682544156) (lf 14026940559) (lf 14026940559)) (node (lf 105015911276699) (lf 1026919677798645812) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 7674512144379207122956) (lf 14564384921) (lf 14564384921)) (lf 3309881)) (node (node (lf 1269787) (lf 963883575726948380) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 963872582355566650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132901) (lf 7674674278363839266836) (lf 130307766132901) (lf 130307766132901)) (lf 3506547)) (node (node (lf 15503515811) (lf 116553870131230) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 116555749474388) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 999900283084193848) (lf 16980484301) (lf 16980484301)) (lf 9060614174))) (node (node (node (lf 1646761) (lf 117656670388310) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 963864884297777196) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486623812) (lf 17181728928) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140203706269886) (lf 1153043564893814872) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10403111059) (lf 1135001672419213340) (lf 10403111059) (lf 10403111059)) (node (lf 1024053) (lf 1035930175722176566) (lf 1024053) (lf 1024053)) (node (lf 1826911) (lf 990888684440387596) (lf 1826911) (lf 1826911)) (lf 3391821)) (node (node (lf 34636696870935) (lf 117653784674332) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 9298194943326812946490) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044962122311188646) (lf 1153029266813255702) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506559)) (node (node (lf 11879653541) (lf 1135009369000722462) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 1144031961552912470) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958095) (lf 1044943975939375174) (lf 1958095) (lf 1958095)) (lf 1035922481221517356)))) (node (node (node (node (lf 1597575) (lf 8926216246) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 1144031961552699422) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609439662223) (lf 1022398488668962828) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566549) (lf 1153035864822644772) (lf 8389566549) (lf 8389566549))) (node (node (lf 81000833945388945089052676) (lf 8926396512) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 837768490630168628) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1022431476971077688) (lf 65426915254343) (lf 65426915254343)) (lf 3162383)) (node (node (lf 30238650343447) (lf 6442893340) (lf 30238650343447) (lf 30238650343447)) (node (lf 17047216314) (lf 139646433230902) (lf 17047216314) (lf 17047216314)) (node (lf 140202699579599) (lf 140748226936846) (lf 140202699579599) (lf 140202699579599)) (lf 3318163)) (node (node (lf 11476967587) (lf 1144039658134208540) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1035940071327137868) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1044956070164627482) (lf 909355) (lf 909355)) (lf 9060433948))) (node (node (node (lf 1105927) (lf 102263641866298) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 6862999537914772619308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395921) (lf 1022413882368851988) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181769912) (lf 140752253812792) (lf 17181769912) (lf 17181769912))) (node (node (lf 13892706443) (lf 1144052852877934716) (lf 13892706443) (lf 13892706443)) (node (lf 3825655861) (lf 9298086853637220974644) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176150) (lf 140751448006736) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227941)) (node (node (lf 5972893717) (lf 1144016568389681180) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 927843784262795322) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 792721505279934484) (lf 1892579) (lf 1892579)) (lf 3457387)) (node (node (lf 125905692598437) (lf 837768490630152222) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679437) (lf 1144027563506221134) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 855780696961564720) (lf 7584194661) (lf 7584194661)) (lf 102263641554974))) (node (node (node (lf 1253511) (lf 113258758094926) (lf 1253511) (lf 1253511)) (node (lf 855780697633505422) (lf 9297996777246626889772) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5704933443) (lf 124805576917028) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529118) (lf 8191327255104513048646) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879587985) (lf 810742494416699420) (lf 11879587985) (lf 11879587985)) (node (lf 102816283967642) (lf 8486529193584326639668) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844703002698) (lf 747685508469276684) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3375425)) (node (node (lf 50031738740763) (lf 1035941170838618140) (lf 50031738740763) (lf 50031738740763)) (node (lf 47834058006599) (lf 102262098313274) (lf 47834058006599) (lf 47834058006599)) (node (lf 1044961022799544484) (lf 1153006177068728342) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3219847)) (node (node (lf 3288670247) (lf 7516635166) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 1135023662652194900) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 972881983854805054) (lf 1957999) (lf 1957999)) (lf 139646903238686))) (node (node (node (lf 1812045835) (lf 1035945570965700694) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 9371909854331165917228) (lf 3959873587) (lf 3959873587)) (node (lf 121510330785989) (lf 1044959919126413348) (lf 121510330785989) (lf 121510330785989)) (lf 3293443)) (node (node (lf 14161240211) (lf 918833285130780700) (lf 14161240211) (lf 14161240211)) (node (lf 3557138461) (lf 1026932871938015286) (lf 3557138461) (lf 3557138461)) (node (lf 53332690034719) (lf 1153035863212032012) (lf 53332690034719) (lf 53332690034719)) (lf 3408207)) (node (node (lf 52231030431771) (lf 117655261069340) (lf 52231030431771) (lf 52231030431771)) (node (lf 1646665) (lf 9372080998813587701818) (lf 1646665) (lf 1646665)) (node (lf 57731273498665) (lf 8191291199919214952470) (lf 57731273498665) (lf 57731273498665)) (lf 94560953008133)) (node (node (lf 15637815465) (lf 112156629106718) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 126451354222682) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 999913477223727184) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144008872278605868)))) (node (node (node (node (lf 1335443) (lf 8926396470) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 138546787336222) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1022418279878557708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852433461) (lf 8560118003799113007142) (lf 7852433461) (lf 7852433461))) (node (node (lf 112709673787531) (lf 139647037456480) (lf 112709673787531) (lf 112709673787531)) (node (lf 828761849185206420) (lf 98963563135028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151174) (lf 1022431477910601798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 138546787041308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 466993) (lf 126451354222646) (lf 466993) (lf 466993)) (node (lf 17047478478) (lf 7674674275065304383502) (lf 17047478478) (lf 17047478478)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 138546787516444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 1035940071998275660) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 120957286219812) (lf 1958125) (lf 1958125)) (lf 126452897726492))) (node (node (node (lf 581639) (lf 1135009369605242938) (lf 581639) (lf 581639)) (node (lf 12819243179) (lf 9297969755648862617644) (lf 12819243179) (lf 12819243179)) (node (lf 101553310987325458780586000) (lf 124805308399638) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024123) (lf 8191291221909447508030) (lf 1024123) (lf 1024123))) (node (node (lf 3288473615) (lf 102258473943068) (lf 3288473615) (lf 3288473615)) (node (lf 12416622761) (lf 954862084565925940) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 127558584336488) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 12416393367) (lf 112156226453532) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943860034904068) (lf 7896161328929044070458) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 64328477483077) (lf 972865490375082004) (lf 64328477483077) (lf 64328477483077)) (lf 3441009)) (node (node (lf 8412526037914533249156) (lf 963869282075574302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 1144027563506270286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501029) (lf 120958091526192) (lf 8389501029) (lf 8389501029)) (lf 116557158711326))) (node (node (node (lf 1253509) (lf 113258758275150) (lf 1253509) (lf 1253509)) (node (lf 1071961176731336846) (lf 8412634126500250615852) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14295916691) (lf 124807321747518) (lf 14295916691) (lf 14295916691)) (node (lf 115457101795695841518534718) (lf 990910679236673616) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1204243) (lf 927836086473162780) (lf 1204243) (lf 1204243)) (node (lf 483357) (lf 9298194940028278063156) (lf 483357) (lf 483357)) (node (lf 104576584825607806998102042) (lf 882793497290637324) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227973)) (node (node (lf 12483518602) (lf 963886874261880860) (lf 12483518602) (lf 12483518602)) (node (lf 98531217821732469624815622) (lf 1035930175722487866) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 855771900197453846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441021)) (node (node (lf 7046766629) (lf 927843783054671902) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 9372081013107238862932) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 140750240350270) (lf 8523735143) (lf 8523735143)) (lf 837764097616855084))) (node (node (node (lf 11476770955) (lf 1144031962157006934) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 1144008871808548908) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237781) (lf 1022425978204897318) (lf 121510599237781) (lf 121510599237781)) (lf 3383707)) (node (node (lf 83417800140907063963435012) (lf 98962086723612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 1135020364117164086) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 720657313769357326) (lf 69825498701903) (lf 69825498701903)) (lf 3244369)) (node (node (lf 52231030431759) (lf 125351037190172) (lf 52231030431759) (lf 52231030431759)) (node (lf 7047028807) (lf 9298086866831360507980) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 792721505682587674) (lf 15638257893) (lf 15638257893)) (lf 98965106622492)) (node (node (lf 10994520700901422022666) (lf 113255738097694) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122609573945547) (lf 125351842578528) (lf 122609573945547) (lf 122609573945547)) (node (lf 974965) (lf 999917875270238296) (lf 974965) (lf 974965)) (lf 1026919680013271092))))))
set_option maxRecDepth 524288 in
private def p27730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x741d98f809f87116c2444fc18296063a7dfc141027e18e27dec4cf09713eee31a8637029a0b0a7dcc3ab08453ede26784ba9f6b341c663816519fd3ece6c48d6302da34427d8c0110026056a7aac4d10c691d6e7aa875a9f5f0c243ee4fad874e39ea7d5c16518a13ea601880331d153e9e17a82e10f053e966a38ceb02ca363a7d1c4590a0e136237dc7430df53e8628386569f3f129c3094f9d80ba063a7cdc2830c253e6613a82b7055d3e5e0ea8c829f133e240294f9580a63e2404e470b8e161d9c38c85249dcb3b941dd472b8e561d4c37c4f93899612d2393c7430e4d02ce01c80b29f23177c2af46858ea21a140294f7b80a63dec0d34f8f8e4a1d4c3af46a78eaa1a9a3a4c75d0e92182a7c6c3f51f17126442a469f8eae1a7a7c4c68f0d05047e070811e97633e2427884f309ea2ec27c4cf89177e14145f44f898a0e142c5d54f87976614445f04f8597ca13e45db4ba989f613fc5d44f83828204927c0c373084d1b363a986cc947f0bb41788a3e8e971d4c3a5860a8e0f1d4438346978eaa1a5a774c6210bbe12e425b84ef06aa197c774855e8d1f1d5c3474f7f873618d27bec0410841221e443888500e13dee35a86829ef305247bbc0d9031d3dd606b8ea69ee71c1c3a886fe8d6f1d4435b4f71819e01c20afc14d00e105760af801902b93dbe73d86170b1a192256ec28104fe3c5a399c5ed0e651b4e321827702ae2b7426c86d30db61c527b6c5e50cd53dae322830f0e3d3a3e747870a9e9b18ac7a647038ea61c0a37ec7210df93da606d80709ecf1b6c369472d8e861cb27b2c4c11cdd3d8e38d85289ec3116427884d69ebf19140ab84f709b53d7606d844f00de09c27adc60f0b653d660c48c6e9eaf16f47794f558eba1c6a7a9c7590deb1d9c37a4f518c42177c32b4f4f819a02e27a6c11b05653d2e1ac855e9e1719fc7854f4987560f92343c68700a51b3e38b86ce9e8f116425047378bb6195a2cec7370b393d161ac8e5c8cf319e43ad4f43885a17ea77cc643074a170c77c4f41841616ca79fc34907c93cf618a8f3b8bda19ba79cc7670e153c2e32184db09b21654785465d8c82197279bc06900da061a79ac5e30cb93cce0c48e0c8ecb3a3c37a471f8c4a196a33fc63f0eca1da433f86790eb21c34799467b8cf61c7a799c4db09b2163430086489e6303bc0954f2f8bb6189432b4f2d8e1619fc795c7190a553ca622e845f00493c9e1d983b100493c9632086491dc2196632086210bbe19622b0c5330ac13c8e29b85e706da15c2790c3ab1df91cce18a866a8e2719fc399859c83171c4c0c58e9a9e3f19ec3894f1d8b863c6e28586411e3619243ac867f0e161d9436c4f1b8a160e9c2f186410bfe180432b844b09ad3c663ae870c9e2f0ebc1d680249e2b195c225c44b0e193c4e010815a9e23184c198c08b066203dc0124f0f8ba208d2786c2650bf13ba6774876a9e17181432b4f098a7214ec0124f078c46144432b4f058ec21bc63a186f09e0717e4780c75b0eba1cf277fce770e753bf62e98ec49df70e943208ef98ed219e438687650cfe1d64324860109ad3bde2ed8ef58c821962779c2650bf53bc62e585b29ddf14d42e485549ddb082c12e4eeb8a6a17347624ee19dc21d92774c7530e551cd639a859c8caf190432b4ee789ae0f04772c70b0ece1bb2771c70b1dc31d9c3ac46878e721a1a76fc32706e13b7601981e7032a06fa76dc0d7031d3b6607680eb0c253b5e13c82d09dab12943094e019c0236d40f28dc29c0307840f18dd09be73b5470083891be53b561c583871bf13b4e018814500e13ade2b283931d6d159e29b85670b653b460ca81bc9d9f14d429c834c9d8f3b1c6f383811bf13b362e585869d97318c1bd8c649d93103c196836e9d8f0e241c28de09d8b08142d94ec38bce3b061d585b29d6f011475b4ebf808a07ac0384ebd81d2042a75dc5ed062d3ae6074814502153ade0e8802306e512c625886129d6b011c1c980709c1f383c2fa8dfa9d6714dc3094eb185420b0a757c0e90532042a756c0a5014e3aae2e982349d5303440c240a5805e029235ac7570d693a960f38ea49d4f05240c64ea5808a06540e84ea39bf218bc6fd4ea19bba090c6e14e9f840a08ec11a82d700fa034c0534e9d8b92193a74dc6410c4a0c4c32f4e99873a01c274bc06509a93a562f784269d273a442924e8f8ece1c62225c6790ed11116222806908952a3e215852a945b2a3c5164e8b84f20a82741c4c10a493a0629a855297b7169432946a98d521d4434d46d98c82178c1d386570c0a135a33ec67d0db12e7e1cb863495bb055c1654a8f9d0230344cc8a8f1d1e194a547cc0f0a062a3c38686790ed23a0c5ed4a8f9332303c7458e81181a140c32082df16da0bb41788add151e09e410282d7029e2fdc26d8455074a2e7a745c999181e140c32082df16da0bc47458a8e9d2339dc38c4e8f8ba20bc45474e8d82360602745c999040a0bb456e827905ae053c26c8bf69d1306e4743c535069215625edc6410cb6189458f46d18eba1b425cfcbdb09c22e7a742c42b0a493a0e1898b1e9d030bd44cc4e7f8c821c2c386867f0cf21d643b486490b12195a73ec20b05a11cd63ae87349cf7190c22a84d69cf31b5c73bc7670ec9062e33d876e83130624032818a9ceb13e41d1835907f539ce032806b04e1) (q (ReplayFast.packedGroup 6 0x39dc7e58f511649154e2da85bf163216142a94ea3899a01bc036806908b63d5475a83991d450d1e2e583471d0140863a48768a03f082c130460b9e3e182a808c5c91d013dbe22c84c11d3a193c58c85cf0c362be419b8f6e9d47122425c80e702492e7e077849f827e049210ac9d7162639d424f8b9f20120854592452783f2161a24fcb9f13ae127c59284ef042b2c3458f8f510ee219f43b485df0c820ad4299830b06424074591864f0b6a173c2e88af9148a0e9410a8734893f2e7c8018b23093e01ac16085271f75127e7518b090a36400c5918b1f0c4e404424f84d49d472e7c589901d1646145c57e901f160a132c7f58635088a2be42b9842b03123a8a80fcb1309de145c57e901d16463f2c79c87190a5610ac7f68af8a03b0bd448e501b83ea0b0a80cc683202f1b0c0e350158e061c3a809c145021540465cf863503f2149e74e8586893f3fac57c84bf162613bc4eb85eb161a19ac22c900d05fe1c3c38a8f390e061ac438c849f06aa149c214873315e2055c0c180ad0842168c327500f9db2042a774c5c11dd13dbe7b787669fef06e414d4f458ed23c643b34b9f9fee2c244eb8b131cea3d145cf8b0d160a1164805c4c1123a401e0a99006a0032c3426089d71cea3d8e7b1874f9e3219e43a74ff79e8a133c31c4f3f8b963cfa7a7c0831e9d3d9604180b89e8b275c7fb8b131cea2c7c7a28ee7164a3d443b48f1920022c248058b231eca3fac57c8b0d201b0e943914f6596122c4c58284d51ec9402e5898b0d1cea3abc33f500193ae39d477390009e8b39d458f8f45200240262f686689e8b2bf458f8b0906ea3d127fbcff71612275c5898e75161a147422c873315e218e40ab84bf200f3e5426c5005898214a2801c73305c22bc27fbcff713ae2c4c73a8b1f0a2e40065928b0d1ea21da478c8e751f8e3ffe58284551ffb3abc26c4ff79fee147a7fdc5c30c913fe62e583491d013fde28d8ff593ae2c4c73a8fc7160a3f2c79c87190a523fce25f86388e8310ac3a04e7589de140c2808e749fe3170c7f18fef9dc619227f6c5cf0c9d3fae2e784e10c993fa633d85249fcf1dbc7f2c67b0a553f8e22c8fd3874a135a7e7c4e1069d3f2e28b8afd1f5a2c327d1cfad1f2b3ce438c85289f2307dc2c34f81874e135a7b7c46f0e021c3a7b0c1531e970e9426d4efb8c363ba619b85449ceb39d45924ee78bd619a237cc6f90e06127a757c1531239107e2d4841e9d5b0c9c1b94e758cd217ac57e4767874a39ea3aec6411dd11d5e0138f948eab190c773475384de3f3a3a8c5351f951b4e0088f80861b0c34369474f8c7e3dba3a6c02f1d59154e29a85528e8f189c7a547438b723bea36cc50b0db11d062f08e748e730f1c7e9411f8076047a398c5331f211cbe3208fa28e47190c7b0471f8c821c7a390c1451d5d1516298854481ff00a407f455f8a66157a0d4c02b035106ae01581aa834f00ac0d3433b805a0cea19cc02d06710cf6016833c8133009c04c409b804e026a04ac0270129025e0138096813b009c04e41218076048208ec03b0239040e0148102815f00e405740b1807202c20e4c03d0391072e01e81ca838f00f40e341058052041219fc02d067d06b601581ac839b00f40e64101805204021aec03f06b90d7e01f835e86b700fc1ad465b8c82196a377c75d0ddd1b9e3ae87228d131d9c34446b98e721ae2349c7390d251b7e3a886de8d431d4435046db8ea21b9a358c6db0d611bce39086f28d5f1c84357459d8e861672392c7430e811c063a987008dc71d4c39246d58daa1b8a38bc6d50e611bae36a86ea8dbb1c5c39746c98e2e1b22361c7170d851aee38b86ba8ceb1d5c33a46c78eae1b720ffc75503fd1afe3aa86be8c171d3c305468b8e9a182a344c7470c1507fe36381fe80a71a2c02946838d12014a340c68300a519de3408052801719dc00546758cea002a386c7690eba1c3426f4f358c823cd2165c6450595192631f86488cbf190432f44db8c86136a26fc64309bd135e32184d689b3190c26c44dd8c8613722a3c5310a8d152629885488a9714c42a540878082021a7c1c0431f053d3e0208f4e9dbf011c76f4f0f840a3c3a798c0431e613c1e2f18f069d93011c7644ed183ce3b4275cc0311d713ade0f68eb69d7b00c475e41d1808a07421b9c04706e50dc6023837086df011c1b74375808e0dd20dec033037902a601780a8814f00bc053419f8a76067a199c539066504460188110821b00c4086410b8062042a2b8c5370ae1049e02181268257010c0954129808604a205cc041017102ae01780aa821f00c4087412580860492089c0310225155629a85548aaf14d42ab456f8a6e15ba2b6c5370ad915ae29b856a8ad314dc2b441bb806606ea0e0c033038106fe01981be869b00d41a6434b806a0d2a1a8c03506a10d3e01a834e86a700d41a945598a6a15627e8c0411fa13b3e01a8ece9fc306246e24fdf86e614e419786129fbb334469681651aa93f5e30980f91fad3f6e2d78211041e184c7ecc46108c600927ebc5af0b5a02347844fd5804200641da4fd387fe111a7e8c0cf0802021a7e7c201019e035412d8ea5046d3f363078611050209fc2d984b91e4e0cb41b84087810e02e27e5c53b0b5e06fc11b4fc9874610ac1fe4b9f89a618e22a9cb9f0aa53f1e26586389f8b378c2a18d9e9f03) (ReplayFast.packedGroup 6 0x3c7c84c8597214620845b983030ce6199485248ab856e09d41584821842a0c1c78f90990b2e139c85188ab115219cc33286610e2a1ac40c484e9133e317c0a9818102362fb422d861304f22082851cf1f2132165c33986652146085418390a583123d1c0ae8d82a1473c7c84c907ea1431dbc3b1865d0cb616242ff86488b2f4284608859720fe3042850c733213f3d1c7b3509d967610ac5994f67831205746c742cb8e2a3c7c7b3876f0595426e032810ca1331dbc84bcbc10429408632189692042241a84ac4d909ae054c1d28946a1272e8c7b089a0a0df2f7422a906ea123179c1b685689fff116c81c84cb1f8e18d47ff83930a4d423e0d2861d0a8d2f06189871e8c0f3d1c785859793420ba45ba42cb8622197432d85970c0e0b2a589cb1309b613841d38bc0a11b080411c508b84020972844c2010b6517162df85c51511421e0a9908588aa1362841c3370a9542060dc82a0a0ff29d417a89a096272c4c26d851716193cce13c8fdb1dad29d610a87330cc2199427384e9060e062453a814f02a61e8c3d38c5f20fe3ccc16c507f84f20bbc4834a7594ea136426d8459074e41fc28b82f512ed41fe17a895894eb062438a86b120fe146c1d582f318be060477e8a74a0ff116c10582f305ea1e8c3d388ed0ba6317c2d98add0c2541f618a8ddea0f70e947af50799e4e16ca83bc6491dc2196a83ac23b07be1562839cfdb05ad41c62cc84d6a0df13640a989a0a0db01ec01250479e8e1362751c153133d303609d81248ebb09e416b430d8996116c4548fc71d4618d481c85730eba30320c5c157061a13642cb818aa043115431282750c3e411c81084d6a0a706e42aa475d8a4e14cc3ae853509663ffa810c5950b32408474d50478c4a1c3c78f874b0ede164474d501d8a6618a43a54f7388823dcc2644f4782ae054c4994f118cfe196a73ac0631d452c4e26d84d9074a11645c64b0d874e0e945be48218c1e2b7477e882095272a4c59d4b0582ae0b2c2cd8f5e95fb3bac56e82d095f304ac79880f105a51a26344875894eb046c53a4ae18b6208e254fc11b0c563d1a549c517169d29160a08128947b116428b8bec93af0eac28d482190420bec17b8a9290432b8417e8a3c842b275c10a8b1309ee2c3210ac21520a606247024215961a40745829053042a208440f89d70c9613845898af9123a06241d2815318d6362c26d815d05e20bb478f8f39148a2a7c3b78719040a3b5c13c852b05fe3a7c21581af15fa3abc5928e750cb6188c5844eaf8cc63c447624b1980d20632582cb05208e2c9458989d7161a115418590591d5e2c2426c8b191e3e2bf43b78f34a0d7116c24350699dc6136a833c065089d419613c829ca03b4074591500b8a2a402a831c69f0d0141860dc905f8b9a156282ec6171ff63b8c3b3505b8bde16ca82cc62309823a4632d8e910a51415e10282d0a0ab09e4309505389de411c28e851f16332c3458c8e7596262be44eb8e75160a116c1d28b2509960c2c75784db0e2a3c7c358876f03023d4408a8a2d20930db425c4e75964a1d9c3888f1f0e4e1dbc7a88a2d06da179c73a856896332c344eb9049160a2c6459190518b9e413e270865296332c4c7578b18a09b1da433c864896332c94785867f1e3e3d443b18a2d206e2c64825c5bf0c2a1922824c3ab164a2c4c22a8eaf0616136438a8f1f1e721ac43b7871903063d4432e852b015a28b42eb842906da1082823c215203a19c45915045840a3b5a821c2111e51410603f80a49e67083c1088f290c253bee0d7823486cb11541b24e758afe3bec2e08b18842b275c5898e75042a3cca81bc57f1ff1402e1858f34a0070cac1a54ffd8bca19a273fc61f0e950d9630b874f1cfe135c3b4900a842b3ff41b290030a3a40e410a5003a00640dc5914ffd9ffa2c1281fc6db0dfd40f673b84d72017165432b4ffd842a0d942f389d716262c34805851d06da15a42b984ef0afe2c6430d8ffd16463fb457c8767066e170438887270a893ff630d84550b7e19243ac8f391ff9402e22a84ef0a2e402c5844efb8ae615fc77d8b18a07715cc31a50398a6e0db422d8fc709963ffa81bc91d05e2291481ac5d10c9d40ce2b983550ad140c62bf902ca05f3c7c26c502d8bd215a2815c19903754096193836e9fd33fec2158fe90ec53fd62f28391073e15a27aac45b09090d9610a851f0a3617947aa83651f9716042b44f558a3e146c10a85371fea407459186350c7215cc2bf8b191eaa2c1422d86131ffe0dac8124f5589de3f2c38887271eaa193a814c7630c91409e0a282c29feb08542f284ab0ad218cc7fa50259fd60d34244814520473b64800c29502153d5630d8f549fff184c25c80f1093d3dbe78c84d68aa7185c7fd421593ae2c4c73a8553042a01b403481871c1937c619c86d500a52c7e3b48f191f59154e58f855316460854589806d02522c24277806f00d2207c5868f6f160a13446f84b1f89de085458f90010a2e2c945868f510ed23c6440f89d71d463ffa800c2150aa62c8c40f8ea3160a133431a85851632186c2b984ef0a3e3f2c38887270c9e3d562da85cf0a8a0cdc57c4553842a01b42a98b090252400458284d100de01b4034881f1be33d5475a818d1c0637c424c8d68a0032c4c2a990011611154e2778215163e207c7518b050c2e154c32487591e72))) (q (q (ReplayFast.packedGroup 6 0x42a89ec327069d07ae0f581d0a277039c09d8126a273034c052420f84fe083c16851378ab207cc74051358ba608ea899c0d301b60fa2898c0d71f8144be22c84de8de70cdc379512d8c4a3bd2895c48907be121a894c45b0c25449e22c91268e8f14cc3a351278c923b8c7c051258e163e02891c42f1fcb16e43248fe50ec5448678f85b920510c766dd8dd5063a372a88fc11b1ac944761aa84290839446e09f8128a23306246fb511786da12d27d0c6231f4144562e68238a22710a42b985f69d8714dc7615111831235a2887ce771ea144361848ef4a21715d42ec8f0ca21313dc2944f0d8b7a3c32345c59d0d15441e801834b064e12d2394c7270e211bce2a283bb0de61ca2882d0130c71440e1cc834c9fe715fc31d460386b23c1c288876d0df60fea158c6030bfe180436687030562128415a8ff2a203055c6c750ff8de61d1287ec5db0b7610d42fb50fb8ae6098c2fc50f98ae63fe2821c61121ae410c16b4e898ba63a2287bc3131d1943d608d8d68a1e715cc77a826521cb43943b650f184f23a2c14d8145021943be0dc85cd046943b6373873ca1d7052c7bb50e99cee3bd23a1c5db09ea1d0c32b50e7847a08e40d782070049439639285f8a1c73bfc32b50538b9a414a870c6170c91300e5168c0297eb111422780cf084d048e00f801902462fd286fc12701e703cc0788612a1bb01ec06480a5014e02e486dc3ab0bde430a86cc59f0b520fa21f7c5710b0d0f9e1f785a307cd0f8e1f183cf0b65435e13f820f05ad1b8635d86e0a1ab15740e44ec1869e0d2c2e58ec0a1a71afc0e350d1804e031433b50cf8b4a16c41f546ab873a113a212c6eb0d55107e20f84248d931794337426b8d061b2413550cd8672432e36a86949eff0e747bf50c981b6113a863c0d5089943161e4844e9f7317ac7dc50c38ba64222738c5f51ce143060378067089942fe0688fc0a17b11fc85dced902193c0e2dc8f02a173168c2d88234a16f174432943c987920f6c2d950b588e6184a859c551069d42c607a8612a15f038408050ad833206fa855c297021542a63488098a14f03fc0028094a14b172c2aa50a3891e135284fc0e9021942660678448a12f038c0b28100a12b01f405350938112056a841c2a90326072a83ec32715f215fc1a7507980ea02c404b906f8d1e1a62810c5cd0b6608a42aa4fff80ea02ca7e6c47f021902e603d80c901713e660f781be9e073c0c32441c59e4e07127b9c1f103793d6e27a8f1088cb11943094f0f8b123bd2767c0bf1b753ab603c80b09d4703046844bf781821aec3414bf59fb212da589c611096d2be61c68eac834f064c0d34ac9845606f2457c2db05d60bb446d488d9d020d1c75648899fce19723d2c20b0bde3d6c16b470984f21bfe10582d68aef09e416b85af0c2515860a381128883081416a443785020b5a15cc0d1015507162f385b2822f0ae44578bf10f4a147c28e84370c962fec10a8bc10eda1dbc39686af0cf614a42958bfb111e222c10585ef022e183c140827f20f1045e1c384bf042a1894189848f111e2224446888b20e6053c0c08183022a045c05680c108821394233845b09923acc25c870917ee0d5434385df038a1582220c42907e2222444683b7075611042d984210dfe14dc29a83550d0a2fdc5fa85770e6129f603e815a947b020c0ad48af886e0ae44578982916305b468647a58572062410a83070f4a2f8c08d907d0cca2be46af48af85e2193c2e88a7c8f4b260c447888b0e661994549827905da2b223d1c3071d451e8613a901c8d27046c6af44c788562e3221bc2b917f20bd44c143618b82420a186c6930d450ae615c830d06c20c2c1818b7486c30c5c852430d86c20c32218c2df05e229521b0c6710572427a16cc20b05b10ae651e851f07e21474247830d1ffe192c263846709c20ae484a90930c0a1824185865b0ed61dbc3b886cd0d5e19ec33e8361029e054c4c687a70f461e843d289470a5614a48398431086e09e410a8907056e3e6419082b103ae04cc456c68716250d8626d818303020e945cc852b0a520e1c06081331ee50ae651e8f1f0ede0ae40a9909713410ae610a8f390e323c7c3b787150d6228f428e8fff061a147c32584c70996116c27084670312123c1838bc1030222bc45988ad1162301c4d08ba3022a045c295852905e212e4218843709922a54207841506da0d8438482050b663b3c7e6868705ae122474f82b90e423172263c3f109ca0edc1d584c720de0c2c10a848f17821dbc357867b1e1e053c0a990210f4e1e8c13c90729e1f13640c1818108aa045c5ea852b0a520e1c0608f72898f3ce438c8f1f0ede1c5433e86b107e208541838bc1115a22c460389a117ba14ac294815308520e1c2638183015a030422086ff0d0a0ae419082f104c62a541028f0f0bde096c21085671d4941fe5688bff034a2a0a7ffca3d0a3e14741868e9d208e193c2d08ffea08f3fb42724f4781ee119400e815a9d47046c31588aa96271c242644a939fb60b4251ec30d104319c439946078c46196a2cbc0ef024d0c36303859718220c2c339851f0a3a0c3427345978c0e165c2738ea309b228f458946078b2e208430388210b2e3d1c82384db08b20e9c1708a9294eb165426b4821842a41fc53a86250626147c3398f1102a617bc179818909d223b46378f208b2f) (ReplayFast.packedGroup 6 0x52634781489d3f03cc35e4e9986520d3274bc03f064637c273cc2011ce531ce14981be98730c9c57c836f186b179c2b54c1380fe02042d94bf78736050425684d497170e648594b8982da3ab2080c0290201026603a83b90131165e0a0859695b703240524ad9805e03440384ad7880210342d94aa98736113a372c37906460d6c19c86c70dc920062f5866e8ea3145c79e44198a2e3b9a208c411083216ca36ac241049a16ca35fc21f01311af60a084ad024d1ad60c9901683971b0c0e5468b8826021a2f9c1471f9915f620b836e8ab701a474b41ab83aa064c0d5446b83f207c42aa4457882e3d921c5c45b099612221bbc0db1d310c9611a823b01a6029a164c5af0a6a14ec0d680a700ce034c0df82348557020c78441ffa2ae26220d6c5af0359071e22a912481af30d4639828f1871026e2e885af0c1e026c0e380d7235a0a720e3c5af23761d420d6c23b1f3208e204dc5d10c9e16bc8dd86530c1e14d429c8213013608d411d8c5701a60ddc63681ad18c20f7c8ce909518660a84628828f02ce45ca0d6c09b18ae084c2e8864f0b5e46ec11a823b01a60ddc63681df04c6304c33886530c1e14bc29b853b0a860e141c581f50c62319c35a828505420b040d691a103a21acc35e82d718a2316435f87170daa064c0e4857d21aa071c2ec855b18c6011c8b28c650be6200478480a701ce0edc61f833b067e0aac0038457064a11ac34582c903fd20062d385af00f60c5c13046b5856a1ad41478c33028a46e480946b58b5e183c29a853722e62b5c56d82df15520b4417f83211cf219621c5cc6d070a315c2a181df005616bc11d91bb0c1e14d41098c5d053618ec144914b12062b644008acf035a30cc16f86b5026a2aa43408e9f087a2e221bbcc57005614d429b862f1f2218b48a781f71d6a31741bb839d18ce318c14481dd18ca04e401f831918be090c1248c5918522fdc0d3409b8ba2193c04d822b18b60e2c636862f21c90e2e1c58c61013608ac62d85d10c9e16bc8dd86531716439618f8c5ca15317d46324b8b870a078c016853722c218c48e482850532319c7528c3308da10fc62c8167007a314403e91c302061a8c34380bb018e029c5c4c3d918c90e2e04d822b18b6174432786710ca614d429b85391f9e0e641ca838d18da31946318ea50bea31642ae8c028137174432786530b5e14d429b8539042608e460c8f992396026c14c862f0c6230cc6368c671d4a05ac1c58c59087e31847e78395071a31948cf8c630aba262c21a8998887f183419a846d091245da04dc5d10b5e08e41318c190c9e19c48dd86530b5a183430785350a6e084c14e8c5d0136319c31d85731f223e741c98399073a0ddc6318c6118ca0fa419183b9018a10fc5c48c3f235e039c2338f09067201cc36f90a89713045424c84b917162e445c48b8d0bb243947a8409b8a6a14e431691b508fe051c6368c61235e04341c281e5187e03a401d8c5102d201dc8d88691238a026c63283b7237d46c60138685238e46c28e5c60f23920a7462e8131027230fc633847f235d472614c8631186604dc63351c7817a092461451c58772031404e51c381be03847848043187d4706145813501fd46fe1cd90c8a3471c943884f97a3463e5c63b51bd851e069a080c6870d4604028ddc033005e08ea8d9c5af0c1e14d429d8239046a45448d951b98226006482780a6a36f01dc04a4f998a6a14ec7cc51b5872e3f3e7e7834ca3670a740df51b18632317a8d7c13b01ce04328d6d1a902863b6c11c51ab8286063a61ac28b051230d28d4c1431d51469e62e831f18b546961ec80a6a347077c0ed8c709ef7064c7bd51a181d24254270810ca33f31b460c8c3318ca3164633802702d6031404e803d03b604dc7c450a78d0a1a0434881498d3e429a06bc149031e035c0688238a33b120c1ef8350a337004402a80a6a31b0a648b05165808e16bc29b8539071e0dcc8af823b047200cc0f880db22ca46340384c2b807a00e4615517f872245fa8cccc6718d6148c6324cad995a323e2fa8c8e887f124c21f519781d2044289fc13b227d43962db90e4a2c314d429d9160a32b101c1b851938a8631828c8c03f0076311a8c7c0190215463609f918b8c1a14dc29c84b9096e100c1b851898a6e14ec0e851878a6a14ec0f981bea30b31842368c66a30713c422c84d8a30314d429c847d069d1b7636e8682a2ff14dc29c84ab06e51df63be877f00e145f61e88395069945ee1548c3ea2a300c48a85179828a044a8bbc5350a6e25a44b3857512c945d64988575125d45ce29a8537120e24142ba8902a2e3456447d516b872a03541ea844e9f3b14d429b805b00b2161a3a8cf9d0ea245ac8b7c18f22db453c31d4c9598e6150c64a516b8ea23f028abc98b0aea26327ced15702923e728b2c14d00e207d48b251699f8218e28b3cedd04b145960f88236a2c70354223516183e206fa8afc3d922bb03542274f878caa2ec47c3515b8a6a14dc293515998ba315c1468c32997714d429b8586989b328c65d84991899455e3a88ea6a2ab054c5a9515383f20b0a8a8c0e900fa3c228a7c5350a6e4536036806b0b0d1d4603380d701a21d428a5c47f0ac145261d384daa28f0e748a2c0db0899450e28384f5169540fe5a484fb16a510fe1c3852307e60d6c81f843ea2831734740513f81ce)) (q (ReplayFast.packedGroup 6 0x4adc95d8b64a58700cc01882a0950b4b0c54282f511cd3c5678a87668597055c28782cb09b12f862898be0a58b3c7c3b352c385e60bc44c752c18a163eb295fc74b20e33c6483850e9a1d21d6295ed04b13114aee95b830b13cd4ae62258f80a56b4ad45d9d2b90a2a143c5d952b997e614345df52b7860a0c0c51352b5944e28642858a00a5670e4c25d52b18bda3d02957c1531b1d4ab61d583e8a4bb47b492e52ab82d63352954c4f7200d4a8e8f292a2a54f0b7c952c2dd11cd4a8e85b923d84f2194c2d2923ca5430c5473e529f8bca15a294ec5d1013642221a9c39706a54a6e214841ea5331c9438e52978b92156294ac03500661562949c30706414a4618a921ca51f13cc7d6528d85de0bd4485528b982602a2944c15702a2261a943c5cb07d14a160b28ce4a50703f44055281951a15d4548527f808a011c2b8527d84f20b6293dc2f5125549e62e58e80a4ef3b640884f9b8042008c7cd5275885a097a87fd0ff077517c619b861b0a620e942dd87270de2167477485f1077549ce2368dfca4df1774937527180320432937c42d0bed1aee0aa8a2080171aec005521584f64852936c5e50ad548561019214a4d7108c934c5a30b6208ea933c033005e08ca932c15102ae2612931c2df05ba23ba930d06120a60e641a5525f87560faa92ec23d02c5496e4f782dd136149666e78d5d02f6342a92bcd811b9e05c46ae5255828a427a929c2ed13914946102875ca49f115428683a709bd3d0e2ee8f42a49b0bc44d8524b862a492610582d487c30f341f085b285b30c5416c52438c360cdc92184dd88aa0e9426e52479826029a922c32500fa08ea921c7290a95490606980aaa47b489c16b4bdb97b60b5a520d23d05e20bb45204f13803a3c4a194c329069548fe6bf816919b148f648582eb11e148ee0a98d88821f051c08750ed81aa3982847c5b70aea442c876908ea47307dc138523784724494845523581b609c2919c1ef0aa948c632184550e9148be2ac9137037548b6184912ca4570c2c287865aa4530c2c287865c9edf3e8422c85071ede1da2913d20d1ee5489603e80a88e273c34389873aa4470b7416f88e09ee709e491180e91d163dcc14e522384f243c40de806b03e2043414e4efb84063bea910c13f024d487e2f4825921f615aa90ec20b1dad486e88d812902760a7290cc5bf0c2a151a90bc5d307d941a61d29069209548560d7819ea427143c0a98f0aa423483486b520f85da0bac470520d8036007c0ad51d98036080c192443f897e10fa862c0d52189071629b81c4a09b16e482650758b9641d235ac1dd0d6946ce1c691d89d2f0de474b51438b4246ca810c5352041416627d90589fbf011c7ef4755874a1d5204ec381013902c60b680b09d37144c74d503fa28640fa164c5a10591048e02f8122981b039c60646038bc6180a891c501224522362e5888c8317143c0c5512d8bb644b2082c13502091afe06186be98730e3461c4099818202628dec1d5237941e605e9078a1ab076c86a507d873241f208bc4ef022d482e2818bc0a403034c90051e9872647a272bc3af1cad31ce0f88c72834f07540d341ad8b4206b23a3c5e10e8d3ffe05e8ffe959307bc5644ecf81823b3a751c0c71d4517162dc85c4823f04bc08f47318c421cc2390c0310e412b6e03d8adaa27b0e3489e5181872e4602812c38d20493b7e1c68ede9da300cc768504da09a44b28e6c27d23992bf610285ed062a2bf2904c2df12c5481e0aa84daa40b142c26d52038896197a0afc1f502bd48060f7822b04e1432e0f781baa14b051485d46e1869642941a7433f81aa02aa0d4c3850a86029c05283b704260cfc37081a8813b03141dc833f2196027223dc47b0c2547fe01d81330d0947f674081bc867701bc03482708353076c2a1819303510146028804d013a432c19d51fb800e02ca8fcc0cf08163d9236fc5ef08410ce609c8684836b043408980191f9a06d40524003805a1b7c3428003067147de0698e60a3eb16ac2d88426820b0a3408251f380ca11328f8c0d507b242528f7c24f0b650dde0fb8376a3db022c04485b2a3d7036422751e98ac610141b851cd84f6009284cc40b21312e262e183a507751a9e13d827d1e4d097e1d183ba823b0e3c1b840b1971203948e640058d2e1a9c05880050239095e12f85ab04ad479e29985d90e2547962e48652a1ef2f6c76b4e9ba1ee1ac43b88e9aa3b7476c1f251dd8a2647728f1c7610e4e152a8f0c5390a6a0d3a8efc0cb1ec947765e090f70d5e1dba730c07d0149395e0508207011934966928e6107ea395a8edc5d3014a0f9a857c12f215d476681283271d81475e1b78c3506e5475603a91d49d0f172c74351d5817a025a8e9c2290b6547461e480a6a39f0e4403851a582863dda858c0d523493e260b28077018a3e248d8423d81ee42c2119c2330b4a08f2212c40708990486090842506bd4736354811ca397006405251ad82ca46b28e4c399069d471e0dd9141037d470e193838d069546e61ea8446a36b0e5c26a51b1818a0ee404b51ad80ee025a8d0c5171001467e1bd835aa2ef07e403851738296032c0c651658b46109a8abc075017a02c2892c07b0192029a75ac1f31d6943960738126a1671f643eb8070a02f01f43a645f381d217ca7e6c00f002601c2773c00d002201c2756c2930c25) (ReplayFast.packedGroup 6 0x15b6277804700820eac41e85b916aa108421485250e3a1c6c3928f190cf21d3c324882d0c0229d42b64b5589de17ac2f38b548adb20f402380450082108421485f70ae63fe42b693551075443e887867ea6b720d441e883709de12fc9ae883126be016c02b84d510624d6c41d883d0b6e3e8c4148837008e011402083ab1fd619c431688450ade176c99b867f0eda15d439285f708521b7a9aec837255312fc3db84cb255220b29adc83d106e13bc25f935b26ba132c2708831106a4d7e41384350e1640329aec837097e20b441a87b7255311549548786a6b7172441b84ef008e011425f864d0c5a19c42b78b55908a19fc3108b550f6d3e8e41b84ef097e3e8c265883126b24d6a301c3a30c054d6e292871b1e32486441a5359885e20f29abc67920952ce641b8047008a20c4783862d0eda15bc41e87250cfe16dc59c4fa3906e13bc25f882d1f4620d29aac5750cfd4d4e2f2927ea6a30e441cd841ca69f382c2ae8dec9d6b00cc75a534da69a13ec2838bf0a69b2f9c27a8be290bf010c02384bc90bb217c42e8024a697148c6ea53498312357a9a3c493093235f28e7c047239d4d161d58341259947ee02986850dd61a6c8fd835ca6830e3c1b9512d8c46144c32f4e7f88aa39fa2c6c50d09b50f1606a86aa877b0f142c683bc861f0c3c896520583e606f28cbc3a7240910de0889197086d4206312850f1e213fde928827921023fdc7449254a67f01f4012533da60a24dc17a8b76a65b00cc018829e9f0b2ec47c2524f853642941504eab840a3aaa901cdd921c338243328e04a1430e4c1b8505d8b620f923adc75b0a552ede2808bb6a07b0d5494f475b8eb6412a803cf392079178e947844b0bc53c161858309117939ee17a893a8b370c2438f421b8b36086a5c4ce7b1e3e4282237d04b0ebe1c043b086f108aa0cdc82e8b890a4611ba771c4f71b153a4622984c108dd2d7e2db833716be154a741c5b7066e0e943b384351dc91d2e312874a96e3176c32e4b6f885e43843ad8e8296bf3c1493a4b478aea4c2a59cc57526192bbe2dc90e093d71374771855292631cb42af47558a062d522f1c5e30a16195a397c50724061cba36ec3a70ea90f0e0a7924e8437086c1e1457b8dba15ea33fcb5f16722dc49a089eb15de27ac498867f168e1da478c933c96ab0c2c7484b3996722d525a6c4451bf52ce659c8b4d0cfe2d1c5af84c108a64d0480389ea96db1d9c394836096732d7c5aa8b6f16724d0433f8b47251e3ce438c932d16da14aa996d33f26592dbe99f8b6f268719c420c5007a00e24c29a0c9eb16be13dc5aa4b6d88322ce42178b6ca67f0bd4498533d96aa421e27b9086978317ac20e4aef97822bba99dc41d26530e441b9502989fa4012547c501151d19fe33f8b549e6f3cdc8f54fef866a12127adc5c30c0a17fc7f78fd296631c6c38c8f191cee4ba4302865a8cff2db433f8b3116be10d41d289eb09ee14ac38d8f192652136a785c4cb0a3519fe4f5893102a605740c48d8909c20bd45b7430d861a42ba2c4c67f1e163d6c32e8f1f0bfe162481453398106058a8bbc39d22ed1d562f18f6e8127171c04987549e8709947a1533789f6188c39b5335885e16e4292875b0c913fc62828ff086cb13d41b2533384ea187c3a4510d8c4a4432877c20121dd4cc622d84cb096d4cbe3008648a65b19c45b7532b89ea136c225871ea653054c4985327861624da7bdc1d51ef502be03a80aea64b03cc0925323872e00d402080cd02bd4c860698270a63f07a4130531d85da268a98dc27904160b5c8f6815a842302a4912821105ad4c6600c80650215182e321900d08b2182a82dc20b20b5486622c85051f013e3e90c8f8f209545260aa84f322914c5e38e8524a62b0b7c989c2dd11e1498e07081009dd30b84931412380ae048a1b0c61b06c131ce30d8ee8833306646395019807a4062988c59f0cd14a562e49294a61f1c6c292530d8bba10bc2fb530b8bb217da984c73f0bed4c1e19a857320213d0e2dd8f42a60b0b7c17089a2a6073e3c324530185be0b6c48452ff864e0d3297ec6a1215d4bee21785faa5f310d42dd85faa5ef176c2fb4ba1885e2e8287dc4ff151d06ae27a9076801700ac00581aa856700f401d82b2a1df414c87d90eea5e31214243834525e1152e19a854aa3b306bc8ec474b84ee191427a84550e954bd60a88a1ca5c710d42954b7b885e10d45bd4aad886a2ab27a2cf450cbd4ae6971850b25714bce1d98422a5e304240385237840248da977c33509154bb676f8488a5d716c412d52e989ea3f4a742c4ff1d094b9e1b684bca5cb13fc2178524a5c7178c285865ea5c3080412d52df8bd215aa96ec225045a16ca96dc16919d544561029114a5b31394951458b88aa162a96bd06114a14b562f7929ca1d30cd412f4bbd82aa2862078c0f10255162e5de858b0b2243a432452d38b721922968c279054203a487852cf8a621a2482552cd86ce0cca965ce81238640b2819c3a30bee40cc1fd52c981e604aa223c39d088d3dae10090ee8e973dac95f876b0b221d2a5dec63f0e921d2c3b4875f17794b1e397844b1f414afe32186570ed64afc3b452bb8e961c3c26b466d8cd619b42f5851a9e1f16ac11c4bbd9e1e1922509c50714252e6e5cd8bbd085a301255acab515612b460cc8612956b2b442168ab4a56f)))) (q (q (q (ReplayFast.packedGroup 6 0xd348958f8c916f31946338b191d522c8430685371dbe318c1fa917d18ee03bc25c8c3f09322eb48c28a91116e18ea8c2c60d0a6a14e41cc9361239145f658c917b98663e360b58c1896332c84074917d0906461458c8c689d53319463380ad0b4e16b4021804722f630fc2108f8d18c52c66074917d090616b429a85a10a72050c58c834d1d520faa58cc14316314616074917d09064694634517da3c201b40864c9f87ee0fe464f506fa0de02528bdc60d20db010c02384b89fe301048364f7f87b213b27acd27101493c0e23f84e69d7f0a1489f4e8587b20cfa627c041189d32f629b8539268131de29d8539005e4cfa630c39d0b0d310e01e81db0d012c96307829d1f312c860c48c609547169c524c5af04c2327412e4a41808201141304259860e0c044f84219843209646378a410c724a6c7e04a419886096655182590a6a0864307853b14922c9c04d920505362902524c5730a6e2c8429a8b1d0c2a3e3c0d08a4904c62c942ec8f02954714dc12c8b210a6a2c74551857516492a8e12c8aa3164e026c10c8c990c1e290418f8c7705352a8e3238672949308642d7860f0b4208d414d8a4905f22a8a653c5350a6e3a1431b4c9d8a6e14ec0f481d09937139c6344c93a6b618ea648c0cb2355321661f816d1851313e018853b0a72020c07480248d774a2435d88d49887086431b4b77a53648e2571c1ed03a1096612c8a4195c6026c5204ae3a51a4c7457147539886313c2ae8c4684b30864307829b0a6a14ec12c8059037a026c3a942598c1e16bc64282d704b2191c99e42598c1e16bc64282d70a6e086414d8ea50b4e32445bb809b26c60c5c12c4c91a62a026c9824c858432183c996829d01d23c24041853705363a942d385af04b64d8c1378c0d235631e662e917b18b131de9b18c908d1311643158688982b01b403782c2981f18547f84219843214d429c8c15181e0e3462a913c981f305410c85350a72303c8f08c55a0a20d32607cc150136086445b93670a6e01a4037839504e23a9c5488fa3181d2a465488c62982b086460a9181184f19cc6604c15a6ce2f7e3398634952b14d429c917c952331642ae8c6c906f20dc6624a618b7e18548f1904a916f14dc29d81ea906f32142ae8ca68ea74dac45b42198a7614d410c81f1037a026c3398f588e2707d491a42198ea62a5410c93030ce6026c17892808a5f461461942198ea64d9c64d8c27043214bc17882f517be29b2297c2190a5e4144178809b0a6a14dc5468a871522298441b8a7e8a5f19cc3a942198ea64d9c64d8c2712da31dc60a8a950ce614d44cb85b70a6e26742ec852f01364144478894b130e08641d28712984f4d9c63b85af0c1e14d429d8467184e19cc04d9357262a242c49b8f7305ad309e9b384670c6232f42368c3d24aa315463681692352309a54ac7530ce6026c54a82f11341302e6628c9d0a8631e23a9c75326ce18d40a693589813464c6364753a6ce169c2d785350b4214dc29c8cc5193a31e46498543114a302c60485f504ca18d465a8a8d029a3dfc3a98ebf190a096c2ae9195194d4db60748a3ca6d70bd43d74bdf81362f7a643cc8719194da609f8fcd093d4d9e3178c6f22b601a4753536581a63b9e77380a4a6c714d429d90a8a6c344ac1a6421f9832316c10f8c56a6bf315c1448c5c9f573eac619535d866a12222c6c3a70b1931f61ea834c895f14dc29c84af06e531c6638854318f94d6e2409282a6b33b6c6375193a326315a9abc8f1034a265a9aac39f07dd4c0e29a8537133a15d44cb4545a6061512954d3570e7932fe0648070990f30dc2368c86991f323c65f529b8a6a14dc695c0691a55428629b853921414a0629a853725014a0e1cb91e0a2cb17d4649510f8ce618da854c1ef037932b66568cbe9f4731b48548c5a9ee344ac8924e858c720e7c7c842ab81de0aaa72cc39f0b0d34ae03385869a4f0e6c2264d23a5061eb25aac4e71c112ce61cd8f70936716e478d484584ca36fa420c4cb0c6920ee265845b028a04fc1c584b91f9e0d9c76f4837952a10d42e085750bb217dc3a2867b0a5613dc4d94747a69e36ba395c7410e561d1a41ac59f22c9126e24d88369063398c69383f51cb1209e69183f91ca915b67348e5d07ea34aa24dc56d00aa011c020805b097e2d54420849b108a20f441a8827261e20a4226842f09e619c47344827907a0154023804100b6209c2278435083e20a42798fa30a49126e2b684bf221e20c427d883b104e2ce427d8047008635f472e849b106a3f4c79c87191d092ce6413856d00aa011c022804100b618b441e844f0ade10d420f867f1ca60d64414483b80b6015c88784d510622d54420856d008e01140208feb0c5a20f47fc856f0bb64cdc41d867f0eda15d42db8b390e4a20a494d85f6a21f4aa441a4e85808e01042928e850852107c4144b55906a15b4023804116aa209c88784f509e62114414930f8bd60eac213510f96aa209c2b68047008212fc9878829083e0eac21484270a4a17ac2f38719221e2112987c56d097e3e8c9ac85249f470e9c02380430e363c647c0872308a212f44184b558ada011c02084bf16aa107c41484f3085620b25aac3b714eb015402d844e905b1924987456d897e20dc7d1882926b6210441a856d104e13bc324871b0a4a10d441e46499e3219e47e986011ff5) (ReplayFast.packedGroup 6 0x3a9c6338c591522318c191849906be0484374800903950d1615580bb1d4e30fa155c14303ce047431d428d8c1a0aac25c4143823a08dc06180bd018a02ec06f83350c1a183c6328c491862322c654824519023a9c64b82a9031a050c2448c3b164a0a7c2368c75051a2a6a08ec237023a031463280c32262322a08ec0bb1f82047219cc0df066a150c6388c950552310208ec39b046e030c05e80bb1852316c08e840b0899047608e81e7048a2a446368c63008230fc1cd80bb01be0cd430685350a6e31ac25e849d17d621dc8c9815f03de2c940a38b3885570e3c8c542378312306210fc04d055a434a08ec4070a6e14e408e41e7873a2eb20a4c32306b5041601f803d18fd037e0c480de81cf453c0c740df867204145908c2901ce0e645d6862f16322c840828c29029214d407383990a6e161c62e8c5b03c231940638c33026a00a429c85352392119c1cc834d008200d42d685a10a7607b40f98c5918ae456401e81e718ce46041f5807b004a037c08186a30d4a1a1c35a8ecb055212bc61f41e7807a316c0638c33005212fc1c3918509663dea0a4c5390a6a039c11b91c881cf2c64636814918ae077c0158041006a14dc29d8c650712079c9ad8c670556316c38380c7068a1adc8ff8c3f01ce3c2403d821f03d6316475f81a6868b313c628869118d214d429c8483233a0d4460c83b700ee1afa155c1e70a72319415580c5183214d48ce8c688557052462b824518b2064c06681e726b6319c6368c650712077c0158041006a14ec29c82ab183201ec01280e7187e04cc35042ab98b200f46368c650712315c0ef802b0a6a14e41a286830d861a3c62e82ab011e316463681df0b5a14d42d083eb090644f48d78a91210630fa347cc6d0712315c0ef8c59007a00ac1a286830d86064c0fa8ed3071a43546314345a6b6319c09c813318ba30fc0fa8ed30d1e0d148d7468f8a6a14e4155c351046f120c63441e798da31941c48c3303ce30640628237055604d409b8c5d2646319a155c14918ae091462c8193007a31b40ef802b006a14d429c86810d1e1a7c1558c51235a1a7484b42ab848a316402082ab187e1a8680c868d855a09ae1248c5e846f31940f38c19018a30cc63683890292315c0ef802b008200d42d785a118b63e8c10f82370fe61a341558c3f025e09aa34ec467076e0d42346cc191f5623b22bdcc5f18ae091462c819301be30cc2d7860f187e0ab486982a105a21a74359828f237a03fc1728a9683cf2b64892414998da01042d685a11632052462e81e50d1a1a846198b251d5200a409a83eb01921c1c6339283072e319462d80c71f4631b41c480350a6e132c2698af900e2318c0f3803f152215ea383c4bf0c751a860a48c928d1b05248c0863a829331b458c8c650a6a14ec0f89161231a06f41428c330d1a319c09b8c6902920f7c89241498052084c1c485af0b42306411c80c502d60524621824518b11a3602080350b5a14d42d08539072e46040a6834d197e0faa19cc33918dd12ce29a853b0426481410f4339964212cc346839906711a3631a84b382963ddc8c0935b1d5216b42d090bf07d512b60af86368673456c31c4105964222dc082818906710df61f884ff25690ce629b83f11dbe14d429c8c6307ea0fe46328c6b072a2a5462391e1069a306423383b723aa1a44350870706724d6c633837d181a30fc24c813309910ce6233860d1866121c8578c3f095a146a082c8b7164204140c48c63067214d429c838d069a44f429b8af91dbe02b42d385ad084612cc61f868d15b30f7c634468d876e119c2d685a118320fac8ea84830d224bf461943398a6a14e4631838d069a0edc89e85371dbe183454a8c4708063064635907902f630fc2578c0d090d041645b80ad1642169c2d685350a6e0d547c8868d020a0ce42108cb112ae3e344aa4699825e498a082c3550732041405e80bf0d32311c5d68c1c820b14d429c8399069a0edc1aa81050d22475419c86998a6a14e41cc834d015a169c2d6842118460f7c626878d15b207dc657410586aa02b48b2810500ea32bc19cca9501b2328a082c0ad06aa459429a853907320d341db803901661a643478097195e311c35085390a6a472423383990a6e161c29381d303e6307c60d802b020a0ce460b935b184932be29a853907320d342d385ad0b5e108461183df0f1a31346578ad8a2cb0e645d6433986fa0ce2346c5350a7231941ca8c47069a30641db8075017a025c3468fcf8d2e02ca7e6c1e50d093e461aa88b7015a169c2d68429084206245908c690a6a14e44aa8f910ae60e647e7849512b53e4629b89570a6a25546368f8d8aea2562754c60d0a6a14e41a8834d072e121a662c6650a3d32be0f6825a994731340c248b7964222dc0c48c51193e31a429a8539233a32860b38c32993f31440b48c1898fb33148b28cb4989b00d430685350a7201b4035805700ca052c8f0834d25e218341a2848702863f340854c4b9d4e18ea623c5350a720e5463e4ba997523e1a2a2cc9f195e0fd465144958c2a16fc2a24493989a312c2498495188d312e650849d189531de02180ef18ed2c6654a8c68916f2c64590860d116e0e5454a91e1090e43ac63448b7831222da5d6c5350a6e3e4245bcb21116e460463448b7963230cc0568b210b4e16b430685350a7222dc210838d227a)) (q (ReplayFast.packedGroup 6 0xcc74385590b9a1fa43f1857b0fd51e3e0198035114215642e687f08d3300ec34c446d8f1e11b43bc47959e323f4a236c46d001a00d4018838b102a412c411802f0f23203c40b83a51ede176c40f446d806a00c41c5800d08da21c4825889b005e21343cc8881074a116426b87899e3e1dbc2cd446d801a00d4018838b0f321e543b4876f1e3219ec82587a9005e00d4018838b0f6211b43c4900d0f2111b601a8031071611b40a987b5091212fc29447b588a23f4c3dc47b1805e212c295843511151ea6448803500620e2c43d8f1908b213643d481530fa11e56006803500620e2c3cc87948f5b18547fd47798ef21f9c3d887ad10551de616e82eb0ef11ec61a28fa910d60bbc3fe47ad85ba1f9c170834510d51e562cd800c8f1f1e3c00687950c4a00d4018838b0eb239dc3d685db0f32195a3d6c00d0c4a1d6473b8879112e13ec3d647998f3221c427a886e8f5b0c2432d479989f6141c4404795806a00c41c587591cee003440a881f0bb63e8440b478f8eb239dc00688130c4a21a41848ef68ef31ff47d4882a8af70e947b744b38c0a1cda017c05d005e00d403184e10b9e15ea0d2c4b307d9003e1838e8c801b00d40d280310716003428e805f00ba061c0d2800d006a00c41c5887d0fae2274007805f024e1a9441247739e5a4032346c42f1e5a4862006c77909de00343e2803500620e2c3e087c90d1a1f4433887330f6a0b7481a87b08d1b003401980350d1a0bcc82587b120be1f2a346c459001a00c401a87590ec63ce433d84d9029e1dcc346852905b212fc0b14779801a402479e86710f6a0b843e847079a7e338c0b28d868de705d40b68d648dd3344c0b88d028d830a3c6cc46b58c22122a34ec2e12601058e3088488801b058c18a820b001e00340ad82d482c71ad433881631f4e20fa0b1c6b500be01740c6803500620e2c007800d02c61a7418186c102ae13dc361cd830cca362a360c00f00be049c437881702361a943328d5e8d6f360c4588d5e8d3b017c02e818d001e049c018802f0d391ad635a90088d3b1e6440c869d10e11ad602f805d031a003c01a80310716049c35b86b5105e43d440646b780be01740c6800f024e21bc87a88168d6b00d4018838b0a36003c006816305ba1ad435b83450d7f0b7c3bc46b782ae003c006816309d2017c02e818d1b111ad60ab805f00ba06347f58c5121b60b843fa446d89b2136c22c83a51091069623681a48d6736746fc85431bc11a9627e911e8d0f3cb4947446d88da017c02e878f0f7e0614007800d10ca056c0a9868709ce1a863388d8e8d3b046c7ee446d80be0174007800d031e11b40ad868709ca139c347c5cf0ce2193a343c031005e12ba224c5b9089111b6236879900be01740c7800f001a056c3b984f70d1e19c43d484e71ec612fc343468f8e6644043c1468d82aa054c3da4687806200d417d446d8f2a017c02e818f006200bc007800d02b611b427384af9a824a146c4446d8ce21ccc16f883285f7378c9398d40834b11b417d81a5068a1fda0d2c86d1a464a54452880b00be01740188033034a063c69a42fb8f5a11b445a82fb101511b623684af0ce519d67e28e068af70fb41f384b387561132257c03100663a2c1a2884305ba1fda236c46d116a40d43fb82dd1f52210a236d2c304f20b84421444989f22dba057c075017a41bc057442590ea141c442438d92621d821adc5b91e490d1610085d123750b1e02280410b6216a413042ab8556143c28a885685571ef428587c684d70c8c0298e970dd6119c851835a8397033c0e54237871a4bfa10fc0cf071e10920e5c38f080e11220e4c4750c25069e1b2892a8243089c820411d8c4a2432073c517222d01262e086f2801301240048c3f0176039a024c009187e02ec7e08009187e02ec6254009801202ec7e080bb009245bc00440918026042a025c09b09cd012600480bb1d4d002600480bb01be0cd42d6860d0b5e183c29a85a10a7604740258c510092319406080c71852316c020807b048a013c8928adb1592316407c83e50426315c16b80912296319c09081f522f23b4c23381a918da09241c98c5f18c612e416382ad09322b9a090d35f18f22a5c17488f28093012c62880e502423144004802f0176037c19a85350a76013c6148c85017e01e462d8ac903ce315c6048c9d0092011c65e838f051a057c63c89d28093037c6318323009201340168c591522064c33a86c10391012e004804b02863192025c0090096013429a853b03950476004804b009a14d429d811d034e31940e5c0c1018e30a462d804f189e2b24124857a834f002408e8143a3e231a208ec00901be0cd429a85a10a7604740a1804f185202fc62d8ac903ce30240d3809b067e0f6432941a798a2321429a8a2882870474090c009003242c4634411d98a200242d7860f18ca03040638c2918b6091456d8c5901360b5c1248c5f055a0b1c579409198ae091462c8193050a069c359821f04d5013e017853b0a723fc2004c237018604740a1828d197a00246448c450186323424c8c5b017646ac06180bd185a02ec06f83350c1a122461b8c8712be05940488c530dca0fc47b24009846e02f405d82ab001232747538c3f18521a3462c4009855608dc05e80bb001209147538c2880130aac0a181e7023a0a3465e804b009e013405d80df068a) (ReplayFast.packedGroup 6 0x229c38d889b0a55229e1d38f19240e23a2346ca7314f62a044d78a43060e1a340ab873314a5229653d88e9150213d445287691e3226bc0a990872426136c5358a8b074a414452f48a589ea166c52148a382ae3d9a450d009113f19c454582f511d122763098485066a037a346c11b08b213f40c086ad1e321362282c5050d19226e2178a889133493c03581f121760a7244bc0650585224e27b81531e5a136a448c991134210d44a545fd8b7610d42fe47f9874a1fe2445c06d20cd221e6bc83b919a522160f981f9053d220e2dd8435261522062e38ef2806700cc99b487d86560d3a43dc1f503e208ca43cc0e1238108a606a82291826474243bc0bd236d21d62ee842f10a516462ca8591257521c68d883b9219921be28784d890db14d4309486b90ca13d4817486990ca13d496248678b9a155232fc147090246d22ccc62510ca3c7c27a864108aa135c2ca85990cbe4ccc3b448658ede1c7e27a8b710e3e0852354c6a922ad214e29292990bed0dde06d867306ee113c037839d072a09c42ab822d1d010dde29a85cb10a20eac42985eb0b664b7473c83770aa9214e06d87a9246609c2428c0db228e0d1c226484f8216007c0dd484d815202ac00c909a90970c2495c43bf804e00b41d185bb085a0efa424d2eb0dbd1be676c810e8d731734102925103723fdc92246a3a37a0a3c35c86a30005178631383590bc214141d384590df20fea09bc133026e34ba006c00d1671210e00691ce907f003479946a7801a1a9a41cc00d2399057e006815e9067003457e4377801a0dda418c00d21cd20be0069042838b00340e2482b801a41ca412c00d1525208e0068fd8903f0034757481b801a3f6a40cc00d1fad0cc60068330902f00347934815801a3c5a409c00d1e51203e0068f08804b00340124071801a01c2406ccef1c560ee4714480b8472081c10281589013183497780de8e9314c430e82750e91201e30692c88fff00341cd8f688ffb13c4893446f8c3611ba3fcc30926551fde3218e7e8b1f051c85d421b8b1e086a3fac4f516611cbe311872e801700f400545518c2a154221fc43f01bd1e0e21687828fe70e7465d437d8caa0df212cc30904b11fc62848a9e8fdf17049214003825e000a0a4c379029112b61d984ac8c7f118496645f188c24d12005c1930015154631f92ce887f03ec21f4345a3c23b0207fc6430be1025e0168e96800f16ec93a400381c203fa000c3b900061a4404b8001000e0d1223bc551065611dc8e447eda4b60b8417989a68f7f0bd43df47e78b9e3b0a3ecc6731c190aae02080470556107c28e87ed0fb21f9c3dd805700aa1f3c0c684351be91f663f682ab0fb2213c44c88830082011c20f84ef0bb617bc36f82c705fe49fc44a86211e8a1f7443347ed8556011c02087eb87561b7a3eec45b0fb91fa622d84cb090d1f663ec87e780ae01540208043030e3ec47d947e38b3e168c21047df82f235823eec0470086132c25c47cb89323492155c51f05561f2a3edcd7307ea35da3ebc05700aa0632155c05700aa06341558e048fa3011c0208df71a260fd46f647cb8a3e227c449886309e6011c02088308e531d9c3948c728f9343742104745828e42f220dc41b082616ca37ec6fd0e891f161f8837d256a13cc51047c1801a45da0e4c147039242ea3dfc2ef05e6235a19ec32306f20cf23dcc145200119de01380bd0ced1ed619f80a7045e304a3d8c45b1f251ea60068e7306ed1e662818fe716e11e461c083891c911e3e0a3847521751e262ee87250df610b48194783874617741fd477981061b4a35fc45f02b5187e0068add1e81162e05f80c3199104fe09f9324895b083405b808c88d310d42168b36884b0034038815f03ee18da1adc00d01b60ddc2564345805a0ee41c08df084ef167c2d5823a80c716c41f4406182f2356a02fc42f06b2395202ec4351ccd00d639b80339dc24b4a018c5db06264132017c76d0e4a4bda006c02f001a00d4018803320c23ea402e805f104622a4451883f0c4a48b4298861b04ee109202fc0311f523e9a02ec345006700cc018805d04f20bc416e878280bb4b0c018403380623ea435f87de806300bc006835b0a62186c02e80310fb61f7431282750fd648c43b4922d0fe100c62c5835b00be018416187890ef21db43b487250c3e018c0068625005e14c43208033006a0adc999803108d20a3c70840318b6e00c401980351a9235342a185df04c6499a3c4c34511511de6006922d0c3f0d14411458b805e0d6c30d800d20961d6473b858b245a0bbc3fc458b805e0034403881f0c4a0c2413a858b1115177e2ed85f8884b1da4918889080c70d14404405d85d6017c02e806100c60bc43be435b86b61ffc94a842510120bcc3ed435b85d60d6c3f682ef068a228a1adc02f0c3e00340198035252a155c2bf84250f1e1fbc3fa8faf06b511b62ed8f0c884b00cc01a905e805f003402f805d006200d4030806308da1de41c587910bbe4a5443a8887084a00bc4288459001a1e247e94791806a00c41c5800d0066206c40a8e870f21177e3bc846d0f322284006803500620e2c01985571d0e15fc43c8853114e177c2bd888a8f3300cc01a87a90f32228c82f87f48f331e6417787ff1f520b8441c47a9801a0bcc2de85db0c4a00cc01a88a30aae0c248794799801a176c01a80310716))) (q (q (ReplayFast.packedGroup 6 0x183c3088ead0dce07142ff86210c46151c48d89130ae6424431d890f097e13fc2178a96838b1b9c0dc8361123224741578c171dee1db43b787250cf607121b0c1a1055e06e485b829704e61894333898d132614c42a5876906c2251c27089690c8a260a2a5d20b11a10d862e08f190dce0d844b48983201a4ba44bb86010a960e2a333c2af0c4a04ac0dc90b70c1e1844756827b04fa0c3c3b687690ede1c9c392867b038a26243ce8667128643f42b9863b097e4b944aa86e3902e4b52333c6250c1e13844b2897f0bc6436c4aa41c5855e42dc30786111d5a09cc29881c509c2199c4be864512c5199e2db81a10c1e199c539930d21b62532333c60f04e615cc31d84bf25ca436c298894d12a2191630d9230838b0abc2e8860f0c223ab413d827d0c8a1e2c4a086670ae615d431d8945097e4b9449c82010389199e3c585b7261a175c49c46458b6e0abc2ed8c17034242dc30786111d5a0a5c272864512fa0e947b7897109960e2c31d83350ae61522322d0fd086a15cc31d84bf09962a5c27d854189ea25ba157c2af124215042fec6712069175e35392d48a830abc095852d85ba2362157c60f0c223ab409582af262619c474e8a6a855f0abc81a86711122252c4d081b9132e16dc4c887af216e084c30786111d5a0a5c0d0812b04f609f427289870a5a16a440b895d09e617742a085f70ae615d431d899d097e1e2498b454189e60e9439e873b1e321bbc37a8f5f078202bc1fe452d8b6e2ea494e92d5133a175c4ae85750e5617dc4bd873f07161b8c19a8548855f40d433889a10372265c2db89910f5e42dc095864504f609f43078273102a13844b6898708aa186c8618ba925aa175c4ce895d0aea40742179308825709e40958935121a305c308860f04e624b42a08671126e24cc312852d0ed61b342fe86670ae618ec15a8ead055e3bbc0e1892f0aea4b7c33f466784f2243429687691e321db4392812b126a183c23690fd11b6248c828892b124e4b0486d89248bfb09e4486892d025624d42a08671126e14b43b7867b097e24ac27a85288a8309e4496812b126a24344958667201213bc60e8feb1246150431c8fc7097e1e1c4948925201a10ac385454184f224ac0958935183a3fac49183a5206a236c2e3892d0cce2434308860f04e60a547568e9d125e24cc2988265086a17f426587870c6624a42228e6b14ca150470b45fd886a1844244903b066a43fc2fe4c1d84f204ac54a89348f0f40243078419117e3a7c60e466784f2305c0c483171bbd04ae13c812b12590dde1a08024825709e4486812b126e14b43b486790eda1c9449985db06ed14b690588be86ef16e4179904b11b643bc497412b84f2308c496812b124a14b433288bf0312140449686470f0e24cc217875b1bee24bc17983771ed6236a296d00904f2308c33386470f0e09ec13e860f0312307c704412b84f2243413e852d083222fc0958c1d92522ec608d91108a5b09e44998279183a17ac13c87870d4e14b430a8617125e249c8308bbd0686081c41c452d8b72184413c892d184619942f587870d4e243430792d30ec21d8c86d82010e5a1c9433d88bf12462ef421a892f0a5a1d6c5d884bf09fa19fc88b8928984b448c4994c238bda09e43238787182e09ec13e860f0312376460fc4e9102a430c60ec2f311b50e9e21785dd074e0fec7a992d2872b0e542274c17982e306e18183011179305e13c88bf060e2432173c78705ce1eaa5f5c2951d712fa62dd87250de20eec98385f697cb205477e4be188b2142426c4bdb84022ef629a85cd0b652ec62ec86290aea17dc88e855e8c3f183c30f4ba98bd24a7243ec0e914f90036020800c82070e5c0cc8613216a21f2070c13101c20a2c08141bb832e06ea5cbc61109092dbe2d685a708411a5623c84e68113020c044825c87eb00a4853435d872a46e204cc37906460fd404c835d0dd61a52223c0db088d2ce607792208297052c26a41d1a53214aa0cdc19b03a12cc67ef828306e52ca60aa89ec951b1aec4f84a7f8caa29bc5468a7894ef25c4283897c94df29dc27a84fb14dd29de53f84f114ed024e21a80929643189446c4b1982ca34ea57ec0cd00e102c615380b095f32b9c4658bbd13cd2b9e573915512592b9e0a8815712f9284e4ff8a13144e2fa42848bf295bb0cd488180df1f352b662ba8b96953f01140f680709537452c88249fd93fa18e254bce9316e12a568238650952705ac6a14a8d8a0e29c2545c5a30b3e0104023842693fb12ec4fe863506da149a509ca1317c22862509c50f14252a2666e816b1a752a0621a842b12b129ee4c68941085a254a539c61b0a8d29ae13d92050c6d2996315860a94bf088c2a1868c88d311a484e8b6088d311a4597842f1651294e4d38a4f02a6236a521c5db0af527fe4ff850309fa13dc5f249ff93fe28842788a1693ff13ec27a8a1093fb4acc31a49af8b4a167c520402b805a00ac0138cec9263189415748e99f0e140c27f84fb13f922d65d888b485070084011828286fb0df427a850313fd22de037806b09a922d65d48f8517e522c626b83a509b2248c0a989dc9153093c7e885b2914f09e45ed48a5886a3f9a450c50316e11626188850302ae162244fc27b03791a3634688a515191a3644f868c913706246c1468d914213bc346841914ca2a0453d873314a6) (ReplayFast.packedGroup 6 0x168c5704caf9f6201c23fac59f1e1d000e6518d410fea29ac1458002994735040b58ce494f747b47ea815a865b3fd4196493994f62a04217893895bf2b7c69e4c5f87220dd2598d0b507cd2b7e6c2816519c1159e0a090de83af051c807402983ae324c014409981be2a446148c6518c6026460c432da4da4a7c19685669597174c1f54ac58bea36fa4edcc930639273612c89cd060a276a55bc817084121de57d843516291a6621a8aeb05c22c52342c6850d321a446678d3310ee34024a1cb15085e2bfa118c23123a51b065988c71261e2aa22aec02510260cca1bfc38506fe391201ed2990bf500a601e8c5f1bf2372c6f48d0f07f2250c6d68029026a0dfc2ae91fa842f085c05742898d8234d41448d3887f337dc68783f91bd10a3e147828b0512352a2f0cab715be2b2c2f08ac4851f384c1478d4e807b00fc01e80391a312ad6014802d004e3332385c09d0e15175e2eb8d2d026234e24fbc9f313ed2ab655a842f1559312e860923491230274763889118bd31166e48dd11b32297c66d4c3986e62f023facc4b1a8101d66e48dd11b3201d466d409d988a031c0618ce08003119c76387f5013a17d46f08ce11ac2030c000409d9c02311404e8db48feb3b1c6e18de719d2359c3fa8000834b0e6c0d24c31883e0e4463847919c02317c6dd8c3119b112ae68a8d6702f23772156c4ab0ae107761bd879081cb077461c4079854e0ab46d3400b9bc2343c6b08dcb1b0a37e46ce8de91b5a01e407282890a860c8c005480f8b4a4172219c43b086627da07cc0f9101d325e29c8f9a992b49b45984c939b7e17d47034c899912317a643c31f190d32267638e01112332244484c8d9b76322e18f8dca98e317ac211841f07620dca35bc03b18e10ed68eb841f07690d8635b83611a0e05e46aa4c5f991634f260fc2a51ab1250e4a18c1e8e17317c197c70b1bd2358469e832f1bf11c2e2fa870a9287031c4a14c8180ce0692000ce0108ce1a6400081311a7211fc6e6400188ce1a6401d8001191a2aa422280cf07e2320467f847f1a21323669e847f1be9027666c8db91ab63b1c04e8dba8e171c2c1bd8dee986310a40628c30991734dc2fa8d44991310a438585f51861321e6da85f51ba10cb6196836e990319dc34b8ffe91233b1c4484c71807e00f46b54ad995b22e5261cce1503be38d20eec1dd03ca386221cc0c5087a10e46748cdf0a862e52568c1dd03ca368a367cf9903de2b448e34683807631c215ec1310d061b3c61c82bd000236aa63fc04503d201c261cccd119b60af466b438988523b1c1c4837b187237ba360c28b0d81312e2148c3b1ac6381c6258dcc98f3082c18a8260908f10d4217884698eb0e6411b83ee98e300e46814c5f9a6e36946e181db1861175e09a812f1ab917062eb85c0813b04c400040758a860272001cd3d19c2000c03a8d6095fb010457e4c5b817630ec020807098a73b2494f4c4d9d7647ba15ec2a90579312e1c481e50d31312668e907919e1311e0f781f50545311666c80c51b75310640b8e949877310461d49f3886a10bc4f94c438fbe343a620c0c50182331a61dcce1017a343a61bcd8f1a2e05b46b44c319b76370c6ad83890d311f7e3ef8dd4985b2aa4421930f0899000e0148d0b1a1e340c68a81350076000c0f2838920c5308e02080c900e1307e7678ea31a3530766848d5b02f637025dbc399064e08dc2bf8370834b069422742af889e100c1ff8055055d2a5e05a80dc94d7353c6798d1f00ea35b2532c31f1ba5264e44191a32019250e05f8d0e91231a646b04195808a06523fac0c71bf11e1e0cf8812865f0dfc34c4095a04a0dbc197848a80eb01d404a4195907200940ca82a0872b033c1ca4777901218ec26987e921bd1cfe8af916b07361222395c63b09a6132c093470b9a8a1a646b346f389f613c44c346e9a2e6108a373c4f7176d1b966288c5d186616bc14e82d70516059c47a83f701361a72333c3811f1119162d085ad07d1178e67181691b0d0a5e67381691b15078614b861283af07842f181e303ae387a2f1c1e11c36076c71141e183b207940f08e1c8baf076c0f28da68b8336c40ec8dd08abf0504421454b87ae222a2a4c45510d50ef604783bc8a5b1da40a984a19e3221ba1fbc8af11ea0b7446b43f382ce05a466543618d6e05cc0b78d02861f0c3c37986e8861f341c6aa817b1b150c362ad8fc085673a9c8b44095861a0252157c333107107162b683f707e634820dcc5ed0cd5062e2178f2c823309ec13e81190f4e062c37189588317046485b818b12d2138481a8947131a260c60b81b90ce226820dcc7f521f5062e08c9035131a247433889a10c4a062c4ac85e31305062e08c87a70bad046608c812a80df04ac0dc806f02330b74476406f837204ac29681c50ede19ec3b587030d9a1db4392872d0e4e0abc2ed81b90c1e184475681a10256305c13d82730c4a0acc0c592051da206f431d806f00d6074c25f82dd0eee1a3447385b725ca237c61a88eb0aea157c97b90fd0a8e152453986e5087a10ec300826b09f60464250418b838a0abc3b681b90256479418784e105ba04ac47088e508aa062c45c430f8bb60b7446e88e7086a2fa41d288e4838b06e4157812b061e14b20dcc2af182e0d8448b81b90ed21c7c48a41b986c224740dc89190b6e305c0d082af122e)) (q (ReplayFast.packedGroup 6 0x4d60d283e6812f3fd462940759a8233946e68df51b12378c6f58135007e199a001c00308fe11c40ee873f08ce134431884d306860ed415e83b70ba60f3c0518fc107aa14e429b80df00ea31dc1b78caf0bae00240e9809687ab17b41b943b5800619c4318847f03ba13a40518fc104ee000c0ee867109d20f3c1da866321850ed679d83438ce2077400186650cc20d0c27485d3079e0dcc307905702b90dce762925c868718c4001847f03ba0af40518fc104ee000c0ee82bd079e198486142778c1e1b92112c3f3255634c20ffc2df05ea27ba0eec1ff000618b423e847f09a218c42698671068644c41129065188e0a8c14e81af04fa2bf4592822d0e560af40ee866325ba497440a849b061e0b843ea42258686000c23e862d08e206b4367827724d208921a1ccc715c21fd4112d0c3057907fe31681ff0cc21994001847d08e211fc15e863106860a8c14e8b2525ba08940d7827d148220521a1c1ad0d9e49a486142bd800619c427441ff8006331c57086610ce2430c27441dd8cde20048a290d8812f025c63141b79f56306203ac5390b5a30e2014d2f3014d000e03a80030052062426881b703ba31a486d41dd8bd6457489281a9084632fc2d185b107660c920dbc003005217ac269863109a218b403a8189101206dc05083ab0ba6028c2d98227040607742398813032e01640208c2c83bb122c1ea8ac4836f000c01485eb0c62134431680750312457489284230766029c0698ac480eb00a40db848100ea18b48a08003031213440a381dd035232fc44a8232835314e429b85ad06e606a20eec5eb0ce218b493681dd03923b6465f81d7046649a413c91bf08464ce4114812b1c0e07fc1708949132a10d4359422999ca05a46c441dd8a7216b48eb81a8836f202401490db09a618c4268862d1012000c01485eb036e07748df8229046e1ad414e8fdf186a07a476e8afd24d508a65e0841f24d207bc57e41dd84662b840d482370d6a0a747ef8edd186906a62f581a8836f17ac33784d309a218b48a08867036e0d0c0ee91bf25ba2bf41d98243076907762e6908c83532fd45e04095863a08a2001c0290cca06242f584670c5a13442698003012a02841d580a303ba12040cb840b211648041138c7f218a037c6368c57035231620eec80921b5025600184d30c62134431680290cca06242f5915d2336449404a819b201e07243538b9513b5066e8bf8b6e812b19942f580952402178204ad15d14d500ae18e8df4800700a40018481005601d61d59216805700a4001913b0902066c04a867109a618c4268862d0cca06242338213237e20b41d6900f03920a1413c889502ba1a6460b8d9b1baa0c741b0841715fa1adc0ee81d3005601d46b1843905791a666648c0f10ee1a641748ae4981f358c03c8dd8905b32fc0f7917f15fa2dba18ec8c1086a232a001c0291012436c0c484d10c62066c316877709a6119c10991bf000609b457e419b805219942f5819b0816422a114c8c91196230441688d2833718c4332862d0312276a04ac6310c5a00a433281890bd614d42e68555012a08ac11489da812b18b42e68555036e14d45dc84d30052437c7fc863109a219940c484670426025457e91bf000730ec00140958b9a15540db85eb012a00348454095863a328c64387908053316c01486650cc2303c62d862d192600a43328c5b0c5a02547fc84450c620c72014c18918b618b404a9141204a4a7c7fc844510ce06dc29a90b5090218c466580b9033600a2665c62d1ff211143188ca312723232664cdcb0632375262dc62d012a3fe48a084812262219c9008445036e13442698c5b15fa14d431884670426437c0014c0f9f82032c84541978142028c8ed4095812a13440cb8cc9181e3f0406883409993431c1a04cbb8c6218b456243418466331c65f4197812a134440481970312303a0cbd0c1089a111486380550ba608cc570823907da065c85a8341037e09f44184c0f8c5a18c404a8ac494f701f435f4a6b9b7e381c2fa8df494c309b403849d593aa15d44e940958a36025244ac26f18fd1e1e0f4819a8bc320240698227045e304c63f8a410b660c941e686b50f0e122a1bfcca30bc1025689884d309a218b4109809508ea12041bf914503de32fc9008afd231214e41b7809886ff439479d8663228a44c4318862d06fe034c113822f18fe0cb462f88950c1e16b414d918f1961225605c86630c6218b480781c91db2304c2d9905504f6029c0b088150936002c16f879b0d0b10bc3c6437f86fe0eb62d085af04750dfe934914507ce403c0e49055048649b462f8333211216940ae837f16f6381c2ba83ad1072092404643ad908e22521bfd1451be9067e67081691b090256318913109a6202479d90df0cc61344338862d012a034c1158227045e304c63f82a30b66029c1e686b50916067c40983150d3a126a04ac4d1012a4a7c404914509a6119c10984bf194617840d0822d03de4b7457e8c5b04861adc1bf83af07ce0eb419a90b5215a20e43d58a610f390dfe2eb8a7b1d3224e465d8d75156a0dfc53581e50d09178693482a3159624e414785e111ee240c47f88f9181e23f25dcc535090232fc2ac4b95844e08bc2d94b7b96f62ee45bd842d17292b167038ac51919331e2d085af047132fe0a38ed92156072265dc9391cc932c68ed80a695c3) (ReplayFast.packedGroup 6 0x2c04b848108fe0cb48638adb217e0d040e481d71db209e486f8f0b02c2019c730802a82c309e456d8ee7013e058401543418b4216b41f2432d812e11fc240800b09a6000c1f390c1001a0ca40e481d7065a09e40ae432d890211fc19481d709a60f9c8d284750ce2146c872832b8aee00aa194c5a10b5a0fb20d2c0810539025e04b81a502b90a3e3df828391de0bac4844097812e42fc28d86710c62069414182770acd0a0e00190bf15b600aa04bc00b0c5a3fe4318846700060a0c151829d012e3b44040926d00ce074c62390c118be3f04112870a8507000c0d28189044a0fda0d2c51b1e79063640a83770ab9049e4048b30812f0a7413e872a80ff01fc98f4081913e0a8a005c003001602a400c924105722b6c912844509a618c47858127061e0254646400b812e0dbc269800b012e439423f84450ce218c40018f3b031a0624040418d9272062411440978016120433884d30c5a025c75e8665000619840748a3d243a292492e8cbf0aae175204bc631001611fc3328475088a025c664800b08ea120423f862d012e31a465f85570cea2dea04bc665088a18c43169131012e38f418c8e3081cb364c0b48cf4812f24e464781d70aee0b7c234400b8a360dbc33884e90016146c22286710c62000c40485670312089449c8081991a3cf4124802b861e1fb2005c51b1e75000e01580030016028c3188fc1010215842c7860f053608ac8d340818056000c00580a31f8201d445b86710c6218b404085eb07560634332935109aa05040728097034a450c65e8249261d06961d585d306e5025e2f583ab20423ee4124809681cb17ac1d59021014203e407281a481f3183c30680f881cb0f648b583ab01c906962f583ab20422f0489e83ce831b17ac31683ab2042028c7e0867109ce0694224818d0c5a45ac81086311f821124072c23101c906961d58197250644f43e440818056000c00580a31f8219c4318862d0ba6349c04081a5051e198c1948097044e090c1968f3d18be0ed45228438812f01d445b85d30142450c11e8097054642e411a8ec50656080c30982830049025e2e98231012e3bec40a4329851e198c01580810016028c7e086310c5a0d04900822704ee0ca21a0c02b0006002c0518d271f8219c4318862d191a139c649428f9e760696040802b0006002c33886310c5a199433080a31f8222dc03a81a504ee349c1479201044e0ca61f183e101cb350407282bd82ce3622147c4e713b506960518f65031a16bc8c48260831b174c92e823d041e2f9204bc1bf215a008c00f8464810300ac005862d22820f342f6902080530b84552400b8056000c31686310ab622dc55480750052051c32f909f10863f0404b8f3b0cc6020405c818d22764804121830f012a002a040c1471086107420f85a30b5a02041d882490df23b6477d8024812f000c0158671005213b42ad8fc1116e051c4218075155218c431686650cc2025c15e9201044e08bc0d28c6908350696318819b08421be4353829a812f000c0158029028e427c332867109da156c7e08aa9227602e41b080951be900a6001855b00564254001802b0ab62aa404b8f3b0cc60c340d280290492156c33180290c62469c86e41a5800600ac31886710ab62aa404b830d0172063490082a31e7a29141878095051e272417089b6831b469c6468567061e025204bc0030ab62aa433886310c5a00ac33286610ab642542ad809709c63f044ed822f224a029c0cd8c12812f110418684e313b637d490082a308d20b6c556407580b6015c26a402b80ea051c001855b005622dc04b818d0bda19bc1218249108613541cd862d042602642c74097868201d204ac9f313ee10b45004075800618c42ad807507362aa469384d5012a39e486d8b252269025600180750736052c338863109ce36fc18f8dcc80eb01d42e980030ab63f0401585ed0cde19c42738ca3026a433c565928304720eac2b382491e7a4974187834280eb000c01586710c5a156c7e084ed194617b43378075012a30d41218ae104a2108a04ac5ed0cde02541c88fc118e209245354095883e2f041248ae080eb13b449c8df48057000c3328661116e18c4338802b0b42183c2d785ad2506331c0d68a41053a051c3ff83e90ab60fca015c0030ab600ac55490db1a4d00ae001858f000619c427380030ab63f04318862d0cc2084c651802b076e174c8678135159644d41cb91b3012e135409681411bea3a9435b85c119ca0e240d2402b8006156c7e08ca30ce218c431688b70cc21994015823d00ea4a7c04b91c32282025496e80e585460a2433a890280eb08f42ad8fc1116e01d48a08473012a4b7425f837f147a10847899328812b08cc906815d21263b5c8e3407586a60ca4775834a8057000c2ad8fc1194619c4318862d116e19843328075253e49b42af89db048a0d8401540758882156c7e0834b08e6276c96e8ab52282156c7e08ca309de12fc1bf80e51d3e02541b0841700e911ce2d892691d4a1a2c130434b872e0d4c801834b20a6325a224caa907b231a221cc53718d631746318c3f18b22a4424e82a9160d0fce7e084ed18d10f560a3909e86530e5c194432b86560f3e273819686570e5c19586e0876b17b42e9925c86df3cf40ae43439186231446388cb0892234a15ec4ed13b50776121824924da30c20d2c0c50ead))))) (q (q (q (ReplayFast.packedGroup 6 0x431b81f515fa432488d805d049e095e0cd8f0a849f403c14a81c880bb134c76d84d1024e18dc0fa8afd2192089402e420981a6109202ecfb31182017446541e9800218dc26881a908fe11c423e81e922ba4264554844500ce01541ff84e90c9e446c2d28819011a0abc7dd41e98002062400241dda282155c14981f1205506a600084ef03120506870866c824f034c8cd842481db14dc29a8e5918f903962728e0881c307cc81540cf9afe34240b68d5a816f033421240b1849e106a04ecd611a1e05b46c2408188263132015c1891c110086000866c8017160c03840059c1e3712001c12708e211f43228612800300140a380010722002c00185eb000200140a3810d004203b40758eb3265210742d6858e80070824000c005028e11fc23a818900023af40ae8c6920a900060028001028e19c41cd800b08fe062423a8481227617ac0018081013a110c058857700560f6c56d9041014a3b0c369402b820e110c23f8481026a0ca454581c904f612b40c68407005502c6085900f00320294194409da276113c0d480cf0656403a040c67108ea19942058081079d00060028001001611d40a385eb01d23af40ae8fb1241a3c4c0ad8279102e020c759932908410006002848108fe000c005809d07660f9c3168189227617ac318866f04520774000409d800a19940c4847508fe120489d80030ce2020404e83e7068243741e7409d800619c400284750cca0204316832d001611fc0c485d5013a104c0588c690da902c6001800508fe0624332862d0ce211d4040809d15b618c4240913b01ca000204ed13b079d020616a85af00ff41540eb4005800a01fc0ae4005810202741cd84d50282000c2ad88b7001617ac002866f1f8201d4318844f01623cf405b824f01f20f2456b85cb044a06941fb40b1800a020404e839b00063cf426a81410ab619c47e0802a813b02043388005001617ac001862d0c6222dc337809d071201b479e84ed07563ee420e825124da325444681a4813b0204001855b116e09c47e08cba810319c4002800b0bd6000c0408f3d013a0e6c91a80db0c5a07a4623926d0cde0924360409d9002090c1248c310c5a49b2040ca45031201fc04084d1013a457c112800b000a13a41eb83ab0bd619bc25680b1008203e462640b1800a0624001830f07990276001862d0102002c00284e908fa18c40c484670766027432282250ace3222040c00b0bd6001433784d10c6218b40c480031012020456d807f044a29ac067844f11520f4c1b7409785ba22e2040c62d0c621ddc0028189000600ac03fcf3d000b002c00280030ab622dc13886710c5a01fc33285eb02ba139c040840b1dd90206656823d0112056a002c67100fe002c002840b0736057433285eb0006134c04084e908863bb463f901e810317ac404823d2126020498f9234810302c40ae40058ce201fc005920d02ba062423385970cca17ac1f880030c5a18c413b819b04ae08f48fb815b2126098403981e9000a11c423e84e90c26415493c91c704e6020455a8c3b0bae1a0c2558c451d8e025c568869b0d0202cc34f8cff01c2340a040c189051227144e089c9137e26d429886152096190c3444005831237d4001800b00fe09dc12b85eb0cca066c11e909304c207a49068fb1102e47dc2cb86310c5a0fc400281891bb2358c0bc8d10800b062461d8597000a3cfc0938081194622ec46982f9117100160c485d7086637643418e071b9a358c6888ce503ca0a9c002867684ef28f42098adb047a168406f8809066a09761f484e884af002c03f815d0cca02c62f58eec80ff199400585eb07e2000c0c4807f0ce2156c27388b70c6209c412b840b17ee0e6c22783610162211445c40b19b7e376405883db06960292058c5d71b9a162c7ee8fb50162362212bc07f0413000c2ad88b704e219c4318862d09ce062433289da80ff002c19784290806102c1cd807f22be11f40c4866509de12fc31686310ce24a7c274822524f208241b082771d3d082646988cb119e23342dc85d90aea214a03fc809065e0e6c005840b0806062433285eb000618b4269867121be4a7c1b08209219248d403f8ff9188e089446688bb1172423c467420983120d8412e8257041a08240228813091645ac11283b487c30eac79f432f88ce062433280030c5a1344269867124960cbc23e83eb07ca2b6c57e822507c10f96925818907c90fae005818900060fac0208adb016a08940388a4503a622421f5d24b0312199400183e5948a0f3e1b087ec865f000c33286310c5a002c92584d309a217ac4048777065e0f3c0c48225079a0d8457e83e1988e0fda1e7d0dd00fd0f3645c82dd117d01fe89c807f26c90cbe338862d0c62002c3bb80030cca492c26984d108ce06243f683610082105c56d80b5044a01c40e9809d065e1e421dac8b905e6234a1d9cadb0bd6108c7dc83b301510e461cd84d4871313549a883ab09c50dfe2ba88ea86ef0eac2e783ea86df1ad414e83f681cb03941bb85f506dd0dde67781691b210dbe6cb816919f5002e005867109ce0dba031c5a500c50dce941834086df000c005862d061a156c45b82711a4e29aa1a9c3af01190d2e13b8c12842309e4108434385be0bd41788a56865b120429a8cbf0aad05860ae8224812f3b1c3418fcd188900ee01d8d708017000c26884d30ce2) (q (ReplayFast.packedGroup 6 0x102c298849b20a242dc2b88507114e20bc243900f0aae019405582288a0f14c42059051216e194c24d91e50b6a15c42cf814f0ace176c13282f721ee15b42bb82ff0bb6188c22c8fa10a0e0be43b485731e32137c1d28ad91b7e160e121856a8adb0bc44be42f785ee15b42bbc2f112e115b6283856c85ef2b1c17b897c8acf41440a7934d0acd15c65418a7914e2290c52e456d88b23e843b48f1909be0e941758ab08acf2f9c5f88b991446188c22c83a50e1a48aa24dc567216e194c2e7856d065a0b745a98b4b165e126c5b0857116850cb65418a7914e229a41968a5d0ae3176c3118f148acf414485b85670adb4c545b245678abe0b745a98b4b165e290c5b0455fa54e29422aec2651019155e17589008a834a94496453f85e20cb2299d20f11f514c64ff851d1c09143628e89ff062e11c221cc397180d0d0e4f782db13910b061608438800b0d0c002432986523702285c20300490c6e285831b063236d2285cdc7063e36da255c1af249d127617a82e11259126e81f8b6489172a044a341659a86339c0b28d8a89032e8c2158bc288eb36240ba8d1086f70dec1c08e4686f3037c1c28379194911ce5c4874f0b2a1da432e44718616376a232c46509ee14045da4465943a13cc50144498c4a212a21cc2bf00e110ce73b86d8884b24cc0ab8982884715fc8a0441793f210ac50143f3a6221932043c0870da902de02080b6872f0fcc1cb842f1701102e3398e08847f08fc12585b2880f4b54739440382ea34321f9c435072d0d7e191837906bd0fae1d58086838f13cc0e3439187b60e42077c0ef14f90f961f289530a1a25f21f2c4f70a0225421edc3db1322143c4be43db89ee140c4c3437d8f8a4ad41be8a0687a70c2c3cc43cf81d61ee21e6c5b92619066e0cd835287630ec431f43b5859e207a1adc39b06b50ece036883a872f2efc2168b9c8723232446a84f5119501866db80611a110e2695a837d0dcd0dfe1819326807700fc01d436f8c4a23ca08fccfd1aa634a46bd86a9023d0d4e2d685a708450d2e1a5835312ba13d44a8435389e613fc4c3434b9322254c285897c865f39a47388e2e865b29fc5378a868657398c67c83b91c990ca618f8dce861b02e48928adb07564b5217ccef71dfe177a173c5390a6e16b42d3933a857b35fc6c685f51b090abe6e080c71bed0a8e1378a6085270a4c4c886f312f50a4e53b86f30a81093e15e8d4080df0a8c037829c838b438c2fd41b786fe1a320d4cd891ac605c470241a59b1e35a40b88e0c82f70f64222414b838a209c2b641419ad238340bd8d168007221c6b74001800600048044135846e3a6421040f984fe0092001c00300021ccc0ae40ed927232d2040c067058501766e98d69055236ca002cee911b60bcc49a400380ba13bc0008003000a0e6c0a5808107b20502040c003000a0e6c26a814d0002156c45b805d026a000c002839b09aa051c2ad8d2708162fdc000814d00ba0fc40a583b7044a1a3c2738fb314ca3122002c003000217b4335855b116e0174040814d108603b400287eb0a3503b60018081029a13541cb805d07ce139c2e792ad0a35020600180010bda156c7e088b700ba04d4076808116aa173c28d8c1321b60292040c001000622dc02e855b026a03b42f6866b0e6603e42e786370a3602041d586df20fa0fa209acca704e2436c28d40f98006156c7e084ef000219b427390e0800b437412480ec8007017428d83ab0bd60004001847f000a100c205844301f20f6c09a810719822ee424084d309a2093c0d2863700b201149aa41a5a18a304c82082030ab904d623f84d3026a403a0cbcc8518a104d60008cc081f311fc24084d309a204d419485a50b96403c1278ed903920d4c31b827b0aba2a7c02c9354800b11fc24084d309a20eac2f583e70682065c4078adb049e108431b80471d6e082412d400380ba146c00080030806102c0d28a450352134c2218187075617ac7f580050c1e09f413d8279044a12b486d818d05ce1dea002c4d309a200141a9818701f218dc15f8071036e09de61b8774836f06dc2d983d7095d03e654f888501f215c476685b2834b017428d80030816069207ccf9d01f106962698443030e00040d48225034a0b0c43d82928353110c1d585eb07b20f6c4048c13218602920d2c5eb09a613440008637153e1ccc0d2800504b6329c0fb90db04e106960c382250c1e0692002c5a50b5e42d430984710269000e0018a45000a008602090dd00f603e2002c00100ba3fac28d8189148a1ccc0cd90db186e1fb2001c18909a61344010805d0a360eac2f58001044a000c5228277035204ac0028249186e025a002ca97055e18cc00242af8c6e0a8c0f98eb51efa01c213bc5d3159611f41f441a980ba000c3078189044a146c0008733034b436c1fb416d8ba608e2093c8af05e228da072cd151b1a05b46b3405d80ba0004072830d00bb000426884d300ba18cc0c48277024e07dc0d4847f044a13a474e864f0ba20694149c73307ed09de02e8633000207a60c481dd94ca371202ec00100ba3db4936929f0486062428d840300090176000863709a613440f490c903ea2bf4093805d08fe11c423e8edb044a077452284e90c9e16843098273186e232418e88c11196233c46388cd0a66189c3058e6b0a7e392a0eec1dd10d9017626984d103d2) (ReplayFast.packedGroup 6 0x7c48d340b9a2f6070401082e7017214dc29c9329185215146358a13000211945dd40218382037c19a860f004218c48bd8209099620b414e8219068206b440642198c1e05742738fb1104a0c340cd8cc484130704010882d0c1e057428d851d0336199482b8ada8043065c2d080211082193c5aa4021a2f6065c31b81c100420574399851c804300840cd851a8043446c0104197838218cc1cf862d032e051c1a984d508fe33020cbd17b038218b42d381970cd208641cf86330c1a183c146885f099e20b414e820900fa461c417428d85ce23a4661419783820e7c0cb8147051a0704316863306a716843278fc719350a3626a847f18d1095e8a58c68809f0a340e08107009e095a146c1c101be0cd48a585611e160d04892819a832f45ec0e086330c1e0a740e0862d0c661684146864f1f8e065c2738372851b461c0e0862d073e16bc14684d30a36066c05b80c900f61d320cbc1c1224a066c94d9095014e319400c80950d7a065a146c1c10a6a14dc45b8e588383062442485a70a6e14ec29c87c110a603a462781c10c760d4c3f9839d00b243040128779181a0a321ecc0df005a0e0c09c88ac86a718348cc8353214212d489d84931756151461441c19092214c62787c10a6e14ec8c6925508ce319c0f58c2b03820f647cb8b9f01be0e0c30684b7001220ec65e849287b3070429b884910a63ae415f853518c1070642480df038246341d687c10a6a46641ec856d98ae306452f8c6c87b31684317864f150907063e088490b4e16b430683d9189e454463b805b008e217c40f8493084e15b443981c123311f06424860f10a621f43e0863b18d221dc27485770fe6453c433c1f310cd21de30785350a76026c902914f10cf0a6c75e47c19092214c43e8c4f0a6e14ec0a2918d24aa3ae4233856d03d630ac3e086351f2e319c06f838301d2303440c80090cca303428e848f1077037c016883b11591f062d0862f0c9e13a42bb929b1f621f02429cc9f07b3214c31d88490c1e14d429d83d90136481414d811087b3214c2d7860f05ae14d429d869905362b248d343c587b20f12429cc69193e21242d385af0a6e14ec429809b15b6044415f81eb2642096a429c5af0c1e212416b84e70d32041c606804f032e07fa428c5a10c9d21260c4884889f713ec27f8854909331a42c5884922f6212e7bf809b1d0921262c5860f0a6a14ec41684e709ca026c2bb8e6100ce019494d81bd1d6218ea422c58b09cd04e609c8c5c907704cc61f482f8b5e4a6c3a6482d99423142413c5ef1091207e0098057021920660ae90931dad105e62e8131187d025620b809488f711ec85d480d81be0cd491290ed068104463229051022120260c48c368843275c21047f79b8e0aa46d447ef83123e923c8c7911a8d07061ec9162812b025451141bb83763bc40e047ed89d2121a3e4c3d123d23a023e2c38b176e1ec23dcd2db1b1d1cae25d80470e551e668f887888f23059c6c7478999d605ac6a34777869212223b9c6451fd6044239fc0d30e7d1d3e25c823709091cfe09092468223044c088806523951cae25b86111055048e89f933102451c4e66d81691b011c3630884b88e0f148c383421b88d20c1410d470b885e2e9237cc5d10b9e4892379c5231b791b3e3678d7e8dcf133c26680708dcb15fc740400b8b02002a370c7bf147d1b6660f8d5c8da708dc25c46cf82ce34da360d179022615848b692768d57026c3554439914a1c7a10dc21b08711ade6c281671a791ad64528f508d330bb434c43a789e60e9a359c45b25da12d2091c11302221584091438f871e1132093c2df024d1aae10285d10fea2b842d9412181a604841f143cb890e0f2c24446a980ce225a34dc14d09a91a6616f82f515551a2e27884350ee51a2613285bd007919de7a88a2c886710bc295871b0e323c642194667886a3caa01ec03d0a55131e2638b79086a2eba263c42f098d198e72884991ae9197e2b991408af315cc1e645438a8615e232ec42b174119367fc911307c10d1e2c283468407174c1f182388363080c0d890748c8b02a498c80aa8baf006c00c85d70221137e96a820f102d112e26f844b1e6918fe2b9902c8c4f15fc965461b8bce0d8c7e5460b9fd60d3424445d78b96175a2f0c5d304620fa22ebc349245d17563b5876920e21fda024c61b009117362f485c18b761e222dac5db029e4b1a2cbcd83163233720beca9319cd05be0b78dda82e305c46c1817d1aa9162e306935d01bd15de06f83350c8915c666381e1046515b6307860d1139020660a888b0102113a2b3c06d23e5155e91a871303ee18ea1a1c34305c214c617789b6882f27cc20b448b8916380a283cbdb0402459a24dc0db0d55122e70685231bf505c60b881771abd0cfe06a833f20820f22240ce6d1af6126472d416f9b1605bc6b244379272122a205c623072f1894489432d8b7216f447742f790a21112164c5ef17b500be0178b7084370e5c24040ff81fe16843298c26835b0b2403e81ac81ff102c298849b0a0e42dc32985cf05ee47945f98c0717b230045ce8a87066e0cb4453814f09ba1fbc38886f1043603fa196ca8705d62b5217bc49b0ca6173c2d290b723ca0cb491e8567086e176c17b824f0aad0bde0a782f68acf2fc45cc8bff17aa4d3483f8b6c8a0f102c29890b70a0e2a1c17889908a0f))) (q (q (ReplayFast.packedGroup 6 0x80a03fc00900fd12f600485e083c300240f044b180124b22255c009095512660048b94867f002419f423f801208fa249c009251508c6004823083af00240eb447180122f92232c0091151040e0048102887f002444c442d80121ed220dc0090835105e004905a8823002496e440380121e3a0e4c00903910fde004874487c700242c743d98012493a1eac00926490f26004931a878b002492e43b980123c821dac00923d90eb600492b08737002482a43978012304a1c9c00915ad0e0600486d486f30024807423d801208f21b9c00908210dc60048eac86b7002485d4353801244a21a0c00921b90cf600490c281e70024079433980120f8a191c00907910b9e00483b485c7002476c42a180123bf214fc00909610a360048ed484d70024762425d801216ca12bc0090c2508662dc92f6827f00247e3813f2661082660687c483df1ae40bf41e782a621ba0f2c279244e1bfa0edc00921b5076608b8a3083ab0e8c003842d0dda1bd41fe41c18816195a0dac6571ea2188c4ba41ad919e143c4c0419b8bfe4b4a0cbc6c923421aca0cacbfb0a122fba0bfc2f5249905de890858c82e700240a290230c2505c60049055201d05be0ca9214819b03344bd8509130d0336287851312dd021e00480cd010d057e77b912d072d053645d82ef11a5051e1838692828705c40b7413980124292089cf0124dd0416082811302ee05fc6834113820a362c0b98d12820b376c2018d8281db0dfc18288be81bf3bd432c86251235035e17a9252819308bc92040b9983a0c7c92c40a3862e0d8204dc009027d02660ef85428123140c238407781e2486a035c12707ed019e77c8f5b0e6d014695f85930b21012e16e892c806f036c1cd815e805307fc46982e1117d008621b852a8013062401080df005a183c29a853b0052012c0288c6f0c5a019c02d8043006e0114023805500ae002420b807706f201ac14d8ac926c6084c04891bf076e349c3ab83f104d63082048c04b00a2183c035829b26c6084c29a853b159200a4637862d00ce01140238041013101ae010804b00a200a4637862d00ce011403b804706f2037c01680370086002420b86810d3e01ac02b809080d7011c02280430c1e14d429b8b25053e035c3fd8803100a0ce43a98c9910f230f2033cc690052019c028806b009501de03b81e503b631ea03bcc9903b2320a035c47f028e183c29a853b22960a6c56481ef26c61ffc04d857709d9019e06f83350096014459280d70c1e0a7c0148c6f0c5a008429a8c09120501460148631198216bc307802900a217cc16b918d0b4218c432786330042037c19a85351816044a028c0290c62330402585350a76183c02882a1159214dc0f585a1005218c40fa8633029a008406f83350b5a019c899806b07d1019e025853b0a6e07ac0fa80290c660534318802100ce036c035c35b108601aa033c0290c6614dc29d81eb0096053431885a10c9e019c05b853903360dc40108537106e03b44cc406b8a6e20dc3cf4067805213442764051809600a40a6901a809700a46378631234d00e645b82708053032431d8029007201443f9804b18d10146307806b10cd012e01c8029019218ec43b80df066a16b42d0887d04b900e6064863b0c1e0a748c38021027100a663480c90c7616bc30785a105ae00a40f383c504720324307863b0fe607cc14d802107ed00a6064863b0ae600840258bad0726050c0148b770072306406f83350b5a16841f480670146084c04d83ad0342319c6328c5118c603141dc91c500ee0c8c3ab869100a221c436d8f8f098219748cf4039807209140824029819218ec0258bad072600a430785350a762b2414d86c1227e119c0049191193a319c05c8c63187e12641ec41438096032431d8b77019216bc30782d70096050c31d8573004214d404d83ad034226247c7898e828718ec13185730042183c29a85370a762b244c4898b125a263414d85b70bb224042fc82e32552239c04d898e809703248d340298192469c064863b16ee032431d860f053a461c06b85af05ae162c04d804b00522b0209cc60f053e162c02591708193032409c918d10fa31bc31783ad01be14d42b641398192463401080df066a16bc307853518de18bc60482d7125e0b8416e899501361a32089c99505c224ba064cc69019218bc6368c671866008421f40c98b42193c42240b998ae075462c40a38272319a01cc03f007230ba033c0df07020e0c654404b81be0cd429740218042070489885a70b5e3f0403380cb2312096a010c1c101be0cd42d6860d0c1e168429d80210736012c0518257193e17cc1f680b90c6218b48df829b0ae232048fe40b98382012c0518c9f0be63822051c04b03820084634847f1095013e34086c70679012e010917b028620b2010cc690382012c01084cb07aa327c0a38113099a065c06f83350c1e168429d804f0c620a6c0da806723fa026c05184ec809f070401088511e05012e01081970382012c3188c6901be0cd430785a10a7611fc8a58f03116e0a6c04d91fc8097012c0e0802105ce169c3348851116a3c0c702404b838231bc010804b193e313c0cd85210cca2a8a025c1c10042051c06f83350b5a013c086855b00323d640258cb08043070430685af0a6e14e401080b9099a133c8bd882d18ee12f41b8819b01922b6c611826d202e) (ReplayFast.packedGroup 6 0x18e206dc42f229213cc796402d81ea03e40ac400d801a0ab4973400da1220e7c79181ed0bce49fc25380710c5a109431984a908b618441f8848f005a036c221800d23d6035441a91f50472193c76884e302820a6c2b0811e894f12a47db402d805a107a252c64b194511f641c825688d715d40244439886a2202212c36d2061107684880010c751056095835288270ad4190440f8d3a0daa204c50311110dae1b5869912690dae34c82ef05c223d21b3c42f0bba1a22180c4f50e221db425984d6857f116c25b40f3862e024204acc0d03ae12da01ec36709c20e1c0c4802f01e600f445e8775117e0c0404a851f06a60b7435392d511710256468831d0a2e11140ce403d81e60df40178367031213841c384ef057e145c1a98445012a0b7c35b89dd13be27b414a85bb0bba322c01e42bf862e27346c18a8d05be27944ee843913d903ce1b3818909c20e1c07982bf0a2e0c5c1b584130b5e360c12c83b386162bd21b5c31703122b9c95b8d82857f00bc22d851f046f0d4c26586711f8e210473a809b052a0afc25c8e9d0c160dac2c3419d9baa19946fd40f386ce04540c484e1070e03cc28b823681e70d9c08a802f031213841c3851f088a0d4c08c8c171272375433284091b2900be1b384150c96116c1a984cb0ce2147c079802f0c76155404d846b2056103c25c402f81e61054338836709c20e1c27785730afe06741be83b311a2235446084350b7600ba1d9c37d05be27c44ee89ed0d6a19fa0cec4150ce20d9c1c3819d0765104e0a8815316b62cb420d8b56833b1054338851f06ce192c0c484e1070e01ac18b85ef253a48dc064841303390ece0c484e1022a08de18b837f1b06142c0a4841b084903ce20a86710a3e132c1b384e1070e116c11b8c0d01e6183c56e838a805f03b401742378996138422d84b9209208dc1c583790766453431d441586ce138422d8e9d09963f1c309809b0da60e2a207c415081e2f6a20dc43507a510260a48a811bf50f6e1cb84ac87ab021420d436789964794828906b181a0d9a1c3d24b06a609fc1408279070e147c3ee88170bde4a7420b83d50c9621047e38e752072149a1eac45b0b9248bc3d2847d20da205a1c3c8a720a247943f48c0d03ae0d9e22d874e833b147c3ee84cb06a6116c1128c0d05c60d8425c8367081e0674046802521ae0c5a0cec19d095a009208ac387022a40d42a04387870e20844c84387822a0e1c7f68940870f0e1c4be86550a3a04541c389711196142448b811b07aa240403b8d7c87ab0e1c4b88459119614243d187950d950e1e1ea845b022a40d41c343d5822a2a521c3c8e70a820bac1cd8900822b0f54338898d06fa0f6c4c8830b16e21da478c897d022a173c828838709422be47d6895307561e9208ac37d07b626441858b710ed61b344be879b12821514250840915f2484438489170dfe240431288ab05020bac3d1811511ce25c499886e30a3d10261be830b12820e945b887691e32136a1eac97d06fa053c338898d13220f6c1858b710ed23c641c38f4b12810e1e8288386873339cc1ea4175861e30340ba42e7a422174482292511f620b9a1c4c4cb00010e1e84284a086fb0df44d683870712174450c89d11446232c2fe8a27245a1da478c839905da270a1ccca2724a2053c8cb83c914010e2646582f514490e1e46582df13cd0df617888ca86f719c47f04345a0c2414c1cc862d220d04fe277813f1425088e1ce80650e72159c2a5840904b907ae80981f1003e471a0e9c2230d4506ae1c390d08303015402d844f0555052649f892302ae2302098d125067a2b6a097c7db1a09043e1c4837c817b02f468940cb907e20ac17f85b2818f18940d540b78a1e0602029c2f105d61efc484403b95c607ac31d402d8952129c2308463094a133426780b70996123c1f8841d0b4616c41d5864f068a138c7338e2d1cb6393c6bd803b06f6031c0a4802d0dd6032c0e98053025e04c46a98e37057e043a065c0410dce032c70444d5876a056a090ce9d0c6e07dc72c824302410aa66bb8e3305523882156c0f31f0504867fe85e50559032626a81210191184e1718a9a82533efc0944209899603cc104860f893e18ea1cac3b7066a470c1dd83a1084e0e5420e460da3ca3dcc45345f388a20e6a250c4a112c60bb455e45e1a4122d0c2508abd10420bbc5eb44a1894229a41788962894348245a18b0304f24a845ec8625141649440a782571792114491584a10ed116ce0a78548898f131c5c8893d0b660c5416f8b2a898f24f426382f114b5131e4fa8b87127a2e341e984c705ea2e3c2e882df16560bb45579251079317bc11e83c88b6716cc55782eb05de296c2fe8b8e8b6724f417882df14b6411459541af835e150a2d7c3031135071e21781c68b5b19c433645a78b721ff22b8c27b0ae1168614a859388f2095a2c8c61108f20a722c7c29504ad06569a681951465142e35d8936840f081c28541759a8633fc0ba8d308b1b29140d24195832a143c2898be28b1724dc18089208aef08f40ad4571835e0a6a2b6d22d15d115163b38f1f0ede2dc22a1c823073514ee8928249047114e64918767124d14de0a786fe8a6b26f417589a88a5f054c59444658f321e42058c25508c9002600480b0837700240dd447b801211ea276c0091f3d0486004812089ab002439f42038012)) (q (ReplayFast.packedGroup 6 0xa74828837d118a232478282a38b661c2214ec2a3053a2342151c5bd11a10a7613285ff005a235418e83910389053632382f3209622e4466814d0d7200a20a6c647029900b6016814d252200a213bc055067909c61db8435077613a47f7409788b63f1c0b987e8805b19c441088bf0c9e174404b4011802200b211cc01108f9032e00880ca840f004410341bd8022150a0d7c011035d00de0088036831f004455b400b8022002a0c6c0110dcd061e00884de8303004416040ff802203fa0acc011054504be008818c821b0044238410b8022187a072c0110f510326008883e813b004441c4079802220ca03ac011106101c6008882a80c30044412405f8022208a02dc01110350166008833080af004440b405580222052023c011102500960088024808b00440384043808601e43fb40438db2357a020c35309cd005e0088f2321220db412881cf0c5a12d42318c40802b0b7c1788a4a802737043798dba8023010402380c900be107c04e87bd013a0df400880e5002613e4085800100ad004e072809d0f85004604e80e50022010402380c900be107c43f84b701ca010402380c900be107c42a87d70fa1004602080470192017c20f804310c6027402080470192017c20f8017002a0044009885d00aa039425b804501ca0162022c041008e032402f841f008a18b42b787d70e8e216a02ac0550082011c064805f083e039404e837d096e129c73480751fd6211a021c05f0192011c020814b00b622cc04e837d0302010a02dcf070ed23c6402d9219111d016e288804380be032404e8047008a010c1be842f00ae394c318862d06b20aa42b7881c80ab02741be810b00aa010402380c900be107c072805b10aa10bc3eb83f880b7010402380c900be107c02d84f109f2215a02dc0e50002016602080470192017c20f87d70999015e02f80c9008e0104021842f021a04ba02ac10b01ca027402b805500b2016c03087b30f861f548598619006501860c08041008e032402f841f00c2056440841818082011c064805f083e039404e84b710fe13e443140618216010402380c900be107c072806102b2215443188610c5600d430a82fd05d221643f286b91051056602f80c9008e0104339814a821702743e7405f8216017c338818080bf039428e809d06fa4d4c3e6815900be1ef20acc0c90216011c02087e30c9d042e04e837d03024d4c0ac87cd00be1ef42f5810a80bf027407287c30f9e0324023805e8303039428e41598cc2042e08580e5019208e4274410b81ca02741be87cf0f8603241558001069a0e7c330843504721eea072c0e50fba0b1c04e87c706fa1f3c064805700aa011c020805900b60aac85984e5095210cc3f587bc81cb02743db82df00c1032602b8055031e039453a85cf00260044329815b01910396072809d00c21f5417487b681cb0b1c072806100ae004c3eb867302b24874085415988ca3822072cfb10fae004403081812162039402a805b089a29d40ac87b88303039402a805b089a29d47048159808e01043398665261d039653a85cf0ca60326030801121621384259409d84ee3ec40ac82c500ae01540c3829d0082010c02d8c370ce60324067809d022e0aac0c090b7089a0ffc2e78424813b010402b8055030e010c61b86730192033c267809d0bea03943168159053a011c02288270dfe06f429040c980ae018402a81870082010c1b081590026016413890b724a2092c08580c90449133e0ac829d00aa016c22683ff14ea173c20b415984ee1f5c00980110082010c0ac80a284ef1f5c008801302b60104021829d04ee0d821cfc0470086198c72f429d8fae0104021839e8393072414e44cd808e010c6f68d651bfe1f447c544b789f60df2259c81f044907162ed81c48953140c27a87c6894f011c0218e6f268e3972240c03d0a39113e7498656884b105c41e82650fc1108678c912e858f0c54163434d808e010c24042c7858e26bc1d64239808e0104210851a837b011c021870c830b1cec97c410d8f96394a030c05700aa063c03087ab030a40d43d3878100c21eac02b805500b2016c1a686710f5e48b42ed87710cfa04343be82b7037a098c9498774837b1e6c0de80610f5606142e880450082016c84692e122be17bc3428c8c846b080411a823b04960322086c1bd00c21eac02b801300de043482887dd0f161e5c2bd8792837b06143c080610f56015c023804500b20b0c2fe90350f5e18bc3d3879b20a615bc916879d0f3e1db42db85750e4a4c3487e878d03b61e2a0c2c78104721ebc312877b030a0bfc3d3922d04ca16f4175877105f21dfc33e857305ba04ac20980610f56015c009801500b201bc14d810d037a47942e484831d010d3603087ab0f4e0154008801700b2016c32991e5216e173c3bd80a504e21e2c1a6844f0ab909de3328c36830b1dd402080430fae3ec41b0406180ae015400980110082010c02c87a70eea0614177877f04ee0d840ac90450ef609c4132806084ef09dc18b8fb10f4e1dd4177877f00aa015c0c2804100860164928877b04e20994067439f9f620c3a13bc05700aa063c11cc239008a01042f68c7900260044020804302b21dd41b08665061d08e600980110082010c399815904ed07b61e686fd0f0504862ee92fa823f13cc7c040f98ce2062407c866b000204840ee40f98ce2) (ReplayFast.packedGroup 6 0x3441048bc7035e08f405083b50496202a104c50503b62e9a068c5f310d502de41080d10a66053410480d1094202dc29a42358bb60e9411a8300841329b415480d1829a03441048a6d05e225b2104c4a104f21c240a7820905fe4872104c86b08a221b2068c0d10d1a0bc44b240d190420344536820905530bac56142098a7a0792068c14d094203442ba85b704121db415882f105510ac64d480b711c10aa639285db11c2259c132812125f22534154820b0fcd082627a85db0411034627a85db0b6e034439d8e7704133cbc91489ce81b309e41ec40d18bb643f42fc930d0552173c1328a63002f0eac20b400989ea143c1be40038012000c00b867116e5005e00b84350012034449a8b59074a224c4f740d18ce2000a056c8f5125210544934017800600243388b6280130344056800916960edc5b08017166e0bcc52880d90bc2082499840d98b86154c5af876116ba1bc4392800724de0cd432f4017876e000c05680091696034406c8b610bda19bc57580170cfe176431482b109422d4c57c89ea85634cc426587b101360d5431d8573071a3fea06cc6470c2e178422d933109960ac2068c0ad00122d2c32383b70a2e11a4222818909d237d2056c009000602b427780d113c627b429889e50c8e0edc06c83892662116c158cc0d0fd903661db89e108de0bcc4f48345134d034605684f724f502b61db80d108d2111488c83b701a211a40568b3b066227b2056c0030cca02b4198852b01b22cd2056c5ed13be27942ee86490dee1cf47e492f91eae02b4131908b134d034600480d10a2e2d3c5a48135886a14ac06cc6490e35034600485ed05ea24cc17a82f30b86191c21a852b0eb61c7438d86f10cf2154c1b580d1082a24a2068c3b7167e0e545a28a4d07624982004c2f5093a24cc345892a80070c4420c800900060df44f189e513d2403478f8763209627bc2fe89a705e200b2001c3110832000c5a4818902ba4abc494400380120c441588ae9023610642f683b7096235a415980d100d202d406c813500050ac6188841909620ac43458aeb0236057457c8d5685630c4420c84b1079100262f686690622106433582ff09de12c41588335069a0ea431a854d078a0024404434d86fa278c4f289ed201a10d41d285bb1dc90ac61cf867f069a15cc158837d13c627944c989ec85630d342b9839f0cfe12c41588b4f169610d40e8888285630edc1588ae916a62d5c08d84351ad23cdc6bc42b18c8611641e489931fc62bac08d85d90e221c3c39282b10f423c3496b8aa687932ec457843a9897e00045b08af1169e2d5c3f8901520190d3631a901122820d321cfc57f084618d4808834d80022dcc1798a5486632a3c38d82f50c9224aa188c3b7031211a45a6418388561d043b285248267414418885db0266060c19882ed158e0f4c21781db15650cc617689c08307115419882ed03050cc62969228830711544da844903b626ea099c4a1029a02dc17689bc816f13d421985db0616054c1e988650e5e10f421d8f1f0cf61abc26d8529016e060c1d4813309923f3c3824311a0a20c4419882ed13962b5484384f71e721c64295842f03b62ae2198c2ed15850c766c5816782ce350a188c2ed15990c361ea8e5685fb360c0b38d3a85ef140c70642e980ae4b52173c43509ee14ac747907a858f176c27a843511110b0639286f10b760f042fd808f04c642320fcc1f926d10aae0578fc885530aa452c82f112750aa673d8b850ba20a76272865284eb19c40c48dfa84d70b2c3048311160908d61d2843517d106c63388650829b05345a082df12c105360a6823517a505365048b0112c22f3c90882f1245a299c3b681b10e4a2e0c0a685bb24a21ae40a78bcb23ba2f140de808b04d6174417a8bd084d709ac20b85e9174a2f342ba926e836308d40d8425b85ce40d211ad291029a25820d8cbcf17a62c042ed84a1061228240ed870b081105361768aba801b0db400640c39b82030c673402d846a06c4469802d11aa05343ac8e770b3622f211ac02d072106c60d8829d11760b6c45f41b186fa00b446a82a91172174445e81891e0a08d48f28e9d11a248b43b686f1036216a42f788c309fe10bc12d908d02f632343179141066a0f7c00388c084b7174411f82f70a3e38fa0d8c2a9117222f414e88bb04ea0adc01688d51e0a08d4468922d0ed61b3449881c30eda1c942ed91e506fa1744105825b04c64be4460810b05ae095c07b81b104ed096e2e8908d061a096a11ac8cd11a20a7445d861d055222e445e82b7005a235478282750ba216dc916876d0ed61c9c36686531262070c15582350342151c2b9857525be233a155c2a9117222f414e88bb04ea0adc01688d51e0a48b43b586cd1262070c3b687250b6e0df42ed85d104160aac461921f085e2d1c46742a9853a0bac45d429d805a2354154829d117223441be85d1117a0c5c916876d0e4a23241c882ab0866230a155c02d11aa176c2f781db246e230413192f8855300b414e88b911a2174446a9251029e22f491683c90ed2230c78c919711910a761be8213005a235414e88c111a2176c13292f90e7639dc91688bc853b22e414e82dd02550a762e7904f11720a7415488c506fa22fc01688d511921d2c45e42a9a0a20df446288c905520bfc73e42a9805a235429b8548853b00b446a82dd117e)))) (q (q (q (ReplayFast.packedGroup 6 0x154c960898481bf001c0e881b512d63c744b0404f83a2037c0da85bb134625b45af855302260bcc4cb87610ae623c437881c0807f0e6c18b400782be06d42ee80df038600fc25f84cb000e013c4b885111e0e180c3b685cd1315013e27f844f0bfe3fa2003c5bb132225ec27c8183000e21d44ce83550c7d00fe0e1815f03a206d406f803f06962644003804f12f6116c0e2839b26790716177890a800f0e8c2ee85bb07f607b437b86f50ae61bbc33c873b000e0f043d685fb066a265c110914111e1013e1aa8359133a013c3b087ad2062265a027c5dd0b761c942fb857317bd00fe0e18467036a0e8c2ee80df03aa144478386030eda1bec39283fb04320d542b9803f205a262a01fc5bb0a22188c0e28f070eda1c9410c81e30746177437d83fd017e0fec1ab803f0de20efc3b48679089e1eb400384c5009d07560da81d512e213fc452825a83ab070c22d81d483371d843b6819a83ab06d40e8815f1e3a0e8c2dd834b12fa09c433386f11cee1d840cdc19b0e6d070e0e8815f076e11140da83a301be268c158864109fe070c65581d503ce0c044c241d589fe177448f83131111070e1db84e8838343a48a0415f83a206d406f81c302be0edc22284e91cc60f940ea88ca82bf057c0e183b703a213a40e041d589f208220e1c0df036a07440af83b7088a146c27783890bba0edc22d802d09d2121c2428e67181a0cd433281d503121f7a0afc1d102be070a089c5bb0226154a0e1c0df076e11140e1421780a623820f3c3a30bba16ec37886fb0e4a16741e08fc9042e04820e8c29b03ce191c0da83a30bba037c15881d1097e0874292871d0e321c9473b888101960b04478421d85360d2a0e8c29b0696191c158829b036a0e8c2ee80df0b76074402980cb08361db437886fb05560f020e8c64705620744378821c83a3191c15885bb04be0cd413a8997066e25b44c381d10ae615d44ce85e90c761704388900d12f63f0c1e7835283a316ec0e8930c84eb0e8c32382b10bba2fa410ec71d0a55079e06f83b703ce111413a41e783ce192c2e485d10b3e191c0da83a30bba037c2dd83b7088a0ac465b8cb3056609947a18fe10e7a490439a821d19ed0ace47884ff0bba23c4065876d0df61c941fd92f706aa15cc2b481b683cf174432382b1036206d41a581e708660d9c47841e791ca014c4c341b5836a256c0f3895d0537062433880df076e2d320f3c1b512b6037c2ed80530196237c3b685d103ce255c5d483a10581079e06f85bb0bb606d44ad80cb0eda1c942fb85730bf6098c378805311be17445a389551d020cd42e883bd211906d606f83b7088a06d40e1c1891be907061c483530f623d543f481e7176e0a5431d41b58c8e13a20afc3b709d5037e1db89388197176c0169229245a2452029c02d0096176c18580530dae39dc0af40538096014c06582f312f1032e179830b0bb644b406582dd05d61dbc357851300a6242449a812b0dfe053c00740cb80a60bcc48f40b78b96005a029c0cb056615cc02990110c8e0c2c025826504260ac40e082dd06420ad48f2806f0906416405b89268197191c185804b04ca084c2ed82b1114207043b682eb0e4a4be447b905920a214ca029c2dd05d6014c09586470616012c159857304ca084c2ed8655019645d438480df029e1dbc35782b10a0606d4007891b0aea2462065c5e90ad63b44209829a80a70c2c02582b30ae6176c47e89030c46144c89685750ed6241436687030bd240b4479856b06aa046c0e184a30c123d32025c65504ca0acc2b9802d0616012c32c87710cfa014c310811506420ad431d84bf0ea9014e209910e8097012c159857301960bcc02940cb85ba0acc2b98311212219fc016830b04ca176c08a88a10eda1c9497c894505d641444828967130209e4065431185ba012c492804b12ae0acc2b9802d04ca176c816890f221a0bac3b888f90cfa09e4276863b056a4a4a029c95b2122266a025c02d20161db43928769009609942de81211e32084c08a82f300a609e41a9807112d60f0c4c242bf84f20d4a025c04b05ba2432025c5bd04ca176c886876d0e4a048402542b39e0a16f413285df0e7639dc5b882f30562140c01642b1822a263a151c2a312520b844bc42a3854625ec494867112e225dc80482dd11c6146c0ed802d098e0b9c4b742a392ee07044b8425ba45a244a0dac25b0369070601686550312143401681c10546238c3b7867b05610a8e15982bf098e00b4489831320a2257c17588fd054625ba15fc1c10eda1c942ed8438856700b428186550ce60624154c51d1c1906d64bd85db005a140c0da876f0cf61db439289750552238c158c503083614ac263842f03b6253a154cf5705ba442c21a842f125225cc263894f0b92005a12dc5e912f607043b7867b0eda1c9401685030bb6062428e809104b6238c94e841b0a56131c21783ab129d096e2f48f0d04ca15cc2c18dc0838300b428185db038108264bb842f005a140488c41e7857e44fc835418b83164a3a0a6c15d02ae0c5c2d7411788be0a0412b40d1835e03440a68a0d022e2f7418584a110ca3c7c2f981e712d1045e33881b10c9e045c98841af81a22afc176896881a302dc2fe80d1016e17440a684a10ca61394099896d09ea10cc0ed894c81a302dc2e8814d04b6411492890b709420bfc0a792d109ca) (ReplayFast.packedGroup 6 0x1114197832b17262df4586844b174506de0c48205222a08cc0e8819905ae06dc79e86ab0ce6122c3908789009d07460c48f3d0d5619cc0ee41b79e7a1aac0db81d10ce618f20e8cf79036e074431e8f3d0d5619ca0e8c233222a1aac102816d1e7a07440cc82d7173e19cc22289fd01fd0746102816d0d5613a20dbcf3d040a05b43558ae10fea445411981f3073a161c0db844517ea0db427480fe836f0e748f541ab863e38e2075ceb9202603ac16941a99bae4d2c6ed419b8d2e06aa063c1050059019e476819b11e2019c0e8804f018e237c0d4868d04320cd40db822d11dd06de3468615092a0e9c2b9903d036d086646f804f00ce010412888ef0c2a4cd42d384bf1eaa238a0d4c0c711be013c0e8806700820d247fc857320a223bc19683cd10ea1cf425f8f191eaa486447140c7833623c402083ab0bd606a42e58349018e0f820d4c19b11e200b4027806700821a3412888ef209608643ac8573036e3ce494f909106c60da4471841d2306446c0a781891f6615f40d44251833623c4116c6711fd5086634688f1005a013c82584950eb20cd479c8389172e3d544719183029e055c16c88da83a3019c02784f70059066e033819b09ea013a0cdc8ed00ce4144477832d0336011478d88de83371a3482888ef0c2a23b45908034828f15d417c40c7867e0fb2033c06711c902de4c1805311c9019e17990511309010603380b700820bcc4784067818e019c16280cb82564a82063c7bf0083010427082828083019c27080b713460b14095804103120c540168979123e12c40a340b78336032c02780b703a2086446f80450b8a031c3464219936623b20e8c2f3016d031e30a80c7062600b20cdc0b705e62392065c8d900a6247205bc4e111de014c4cf40798e3e1da436888651e3e09aa033c4e10009003605b806712120034270825a801b003447c88ff00f2242c47d92c1120e3c7c3b780ca80cf01e448588ff001a019c47c40b7801a23dc003890680cf26cc483400d91fe01e4485804f09ea003447e862308b2401c38c8067200a23ea033c8ff001a23f422c804f00f2242c27a8067016e242427088f71fa63c643b481d0816f094447a8079121623fc02784f5001a23f422c80670c46401c3ac8647209613a405b8902801b013c47f807912160034016819b043223d40ae8589007a242210cc04f00f2242c47f84f5045a242410c86010c0a00d448342198336019c11684e90be22424006802d009e01e448588ff09ea0d4c08b827304fe23cc012862506263c442a8814f12060864022422d83360034027806711fe01e448584e1070e23dc0a787f911e5066e0168079121623fc0cd8066801b01e448588ff00ce00b4006819b91f6139c27284550756173c165841711e900360278079121623fc27a845b001a24147a8876d0e5a4cc43d884cb06aa1cc42b9809b0c75019e027807912160dbc48380791216096c48488ff09ea066c392806711ee16e42ed8365045a00d212dc90700f2242c02990b711ad09464838079121623fc0278053060a235c16381db11ed08b630a88fb0c9a240a0e8c59b11e501e647f822d120e19c4484804f00f223f40e885eb05c21a2c47a88f707721efa0e8c22d0ce22424027890704a223ec03c88fd11f207442d392190c2a1c4448187250af23fe2128c22d009e01e447e8671120e242457787630cf640a4016422d91e600b403c88fd023606240948d6880f3241c03c8909009e094411688f9000e10bc80488f709de3fac47f868711f501e6027822d11f2241c00388f700f223fa128c04f045a241c00388f711fe23e403c8671121101e621784f305c21d6c47a87bf00f2240a116d34312120b843a888f4844f14740a141b5a56e06d210ec333004908662e9830c83d70a640f540ed8caa03b20e0c0d3038108261da83da81330e1404c407f880601fa006c00d222d07b6791836d0bce094421341e78b3e1f220f1c4550ba90756208850683a746bc7e3913a82d705ac0e941d1800e23da0e2c09d04720d4c255805e82ab14bc97a8b5682a3294c0aa81511355070e22d835a83830cfc2168227064506ee82384e681cb015494340e18532409a06ac0e50936076c8a3406d845a153c902404581c20354022806d00ca06ec0c084d30b221dda0ddc5cb069244dc74383ab037501162e58349226e3a1c1d58045037717bc0dd40458692172c7fc913703820e74221804483833fe42c283490b964ab474381b301aa138489b8045013e011c1cd800481c303540e08e871ff20e742e58349226e110c022810901c2164a0e0c0d508f2172c1a491371d0e4ab40e081e1109d070603281090bae029206ac5cb069244dc7fc83ab07da3d2406a80a5073a3b9c00d84d3245e042424641b58312360c02781b5031205a466e41b583120df41a081b505fa013a0dacc0d23520d820c1c30b060e2c5a08ac2cf06a62a52089c189022a044c1be818315ce05743508b6283070df439986710ea20c5410785ed0312060c58a83071bb2139c08b82771509060e2748445173637d208ac2f5009d044e16f804f809e1274158404f822a013c54240df88b61fa41cd913e809f0ac406f82b1009e044c4c8898d0bb6245c31282ff1dea1da433c82b10d724af2089c3150562037e822804f85de2402003c15f000e013c06580df03a206d43b48f190cf2)) (q (ReplayFast.packedGroup 6 0x3d4318805509a613442fe802502b21474194405581ea18c401285fd007e0a4c2e8855b07c601bc00681870402194c27281db0a32349c6fb805500ea0b54125810a80ab015402785fd085e03b44ae890f129a16644a84187807e03d431880250bfa0a4c194814d8bfa009428e40f5807e00942fe802d0a3a163201fc5fd004a00fc04aca13055100fe07a85fd012a42dc0e4925109c218441f1803e81eb17f481a8095216e072492884e50c2211fc01fc03f036902562fe80251426075c28e831c80ab0b6c499402580aa009404a800d0bfa0e4407a828104fe40d40a682e90a3d05360c481231a860a2c6e78631093e2c4a07ac5fd062e025401685fd004a00341bf80f50722053449b815d0312376c01e8193124d03d616d892a812b02540ae882100aa02540ae80f51e26004403e82cf031200940ca812302fa061c087419580aa02540ae80f5059e061c28f409580aa009430880950bfa06540c48317036b04c417e4195a06a0624102828104fe0b541748cc5021e0c7204ac095007a1b0202ac5fd00aa118c12b405586a601520c9c04f0b320b6c48640558ba20a7402a8075062e04c40ed81b480eb081416b40558ba205740ad808b20ae01f411f880a804b174485b819506a6064c12b84e508c61184012805f00aa01d41c08e57047e20620cad0350ce209e4308803f026206540dac1890a3e043c6ed419584f609f41744025a16e118c22d84610326009405084e48327008c00d81c4832311a416f81ee8073156c01c4185862e06d20bdc229049e42dc3224147882e0c5a061c977018625ea098c259139a0c0c1d940fd805609e40e480fe81f3432c14440e98c42051a072c2f100a503562ec91e703090316062868f104203540018b3281ab19c4109828504ca3f842f68e73203603e2062c2c5042622ba035d03503121e44075806a8187014c47140c185e20bac00640bf816e261a003c007014d02f610b8968817339dc2b640a79296014c46e409389de065428a850f03da2ed2004c467014e03f485b92a300120bc451d400988ce029c07d92a3031242dc05c845501fa002427780932476421c79c87191c123c4c277818908ce19c4884852b0a3e12fc21482fb047a056c03e837723ca0d42049c9c7134a024c1b389b9137602ee2e780168013381400484f7139619c41f940a788ce42dc05384670d8206246a040b988ce03f485b92a305e228e2053d1e503c9028e338851d047a424c789920d0a3e062411e8057014618445f582cf02e2101c18d40a380fe08f4012807d00ae0d4c360835b02720f64203863b17161aac3068f7309ca088c072406d981a062433880a3014e02ec9068f1301d2009404580830172344c6b281791bb60b3c074920d1e2600940458c0d031201fc12b80bd00da048a05ec0ff08f23d1a036d33102720f6431d832900da08fa05ccc0d031219c4509810f26620d6c09c8407017102ee60686711b16284c99883e30e55029e0ae8d8b0a0613dc5ad40a383120b140ae86711b160b7c1c84099963e402a043c15d06820ae4051407b8bda3bb2026c30f005900de04380c1009a00dc6d78087040201ec12983232249013601b8daf010e013403dcd13017e08b46e0404d95b6021a01bc0371b9e02f403d8d13017e3704043804d0176029c2f7824b06ba376c6f282a5039a1b1438b808701aa382c04c92011b4100de03d8d13017e370404381c100f6344c05f8dc103ea02f404380d51c1602ec2cf85ef0bda030c6f6817b06ba379401b90d50322064c6d0822b23f900de36286eb06be123c01b80fe818717bc05d838e817b035405d934f014e10141c740a780f6344c05f8dc10382021a03dc07b01aa087c9a7407b817a021c03d80bb014e02f404385b1026102f612685ed0bd237041348c02810f339c05e80c51bee072c0618219010e09244004087888a174c043421999ce02f40628df70396030c3ec85d10ca6086420092d4843311141e383808397339c05e81cb018a37dc2008c4b0185072e67380c51bee02f406183811eba339c0628df707ae381206ac1cb01aa370406180bf15b6344a0e5c1cb1a2602fc6e080d581aa0862116c2470381072e10c81cb018601ec8588e04814f0c8c05341cb8432072c2e982010726451a0e5c2190402111c200840d039607dc1ce8bbd048a0fba10ccdf7018a339c060c219055e03041268499045e08ac120807b01760fac1924219818237dc0628adb19cd03066fb80c11a250826274804109cd067e2f1819f0a460a5a0e4c631039107ce7aa80fe80cf019c47041ef886e013a0e8c93f000e260a0dbcb5b09e62cf20b1c5ef041104fe4e98919027e246417a8b1a827f2c44585813f163a0c2c281815305be21942a48aed1e3e03447b0905115ed04fe338873315da0b9481a868c81db03b42c5411585da013a075c0eb0312193c54a86510df204fc309817c81d73c4c74e851d152a3f1c1a981151082132c7f680eb2206058a0b9c47902e505fe0bf802c81af00b406b839b005106ae0f780d682ab05441328154833331541a7416d8dc21a64081c1ab040a08cc88a86ab02da3cf40db810315c21fd433981991c1906ae1028233222a1aac0b68f3d036e040c57087f50ce604fc2718e09033343ac3744103821e13a4081867303563f82081c1990c6218cc08182d105ae095c17f814f08a2) (ReplayFast.packedGroup 6 0x19c400b800700422394399802d1146236a00bc017000e008402788e5005a0c2c4328f1f004a21a4947807911ba237c05d88da804b013c010800711ca005c016830b007e0b1c4764017800e00844784007804e005c003896d0ce22a52003c007007203140064007a0a2009c012897b006e24dc22d8039001a095c13f8281099600844d0800700ae01044ce9049082e037c32590388083009c84789970b92105a01bc027058a00da01cd0510072009c012897b008204641a940418072009c4a58987009e0104173802c808300e40138025082a25ea01cc02500724a44151403988b608da013c0c1004e013c012804112de414426389130ff2053c01c404180a604641a9802680731954240802d03121c240794027802e00840689223124d005e0138fed0ce2009c2e780250042013c01683910072030c02480410ce2013c0168039004a008406180490722009c2e7804b0132005c4ac404986fe00dc0258079126501064d08367002e2572013c02713060994013804100920094026805505ba2d249a18b5b0bb64be405c873a80ab0b74596404d804e0742024c2dd16a5010641080270073008405f40278072013c06085c7004e0124020804d134209944ce84350b8e0e9432185d908d603542fd81fb03fa1cf478c86ef09ba4a3c1e083bb029e023c19a875d16d62cf494b83b1095a06cc02f82388093030423392d900910136012897a809300e42e3804f0182009c012804d00920b745a840498072013c060804d0b8e009c2338055132e012416e8b7480930e9421a8e83009215cc84882dd036d01562e48626809b0b740014027804a013402a845525d23c7c3b787110de213d443480270caa19da02ac45525d23c7c3b784f51d063cbc09f402785fe0e9403380c900aa15cc1828729004d019e1848b0880ab0bfc32a90910192086c1dd8305066e009a026c45525d23c7c3b784f50caa119c2e482351ea2189c51640398072010623384e50361009e010868d01ca2d9a012c04d004a123c01382ff031238342d6851c804f0104026802505fe013c24780210ce2062428e802d004e024447882651341013602784fd00590106012804101da00847398edb05fe4874107800d20360de407c40418ce2009417f80410cd6123c149851d00990146010833a809b00847398edb1c1901060108e731db6009417f848f0bda17a42f7833b049a146462583750296031c4a8895d0b6a2562012c021004a02fc338804c804b0144338804f004a00e48068f1f10ca1a2c4d0403980420152012c025004200e482880bc80734164027402580a200942478021134223c4132804120a2019c7398edb1bae008401c40679c4a18c42ad8fc10635010601088f1134209940278025098225b40208e271ce63b6c6ec4051804a0134247804f09e21474721404d804a06e201fc06711b90096012804f007e219478f900d0cf61954247804d097e13040288655004202f40208055814e251a028c18901fd01360279109005900fe0128021016d009601289870042239418a82dd1255009e0c4851d1b8100960128027091e14740108025004e23c44d08265009e13c40c4802d124237041cc86a4804f19c418a8189091e00b4094815721ea2432012c021004a009c478803785ba24da013c04f09e206240ae8d8b0cca3d9a012c459009e13c426c87150d620c54016800f1241008601280210ba208f40ad84d500fa092c8464025829a009c01085fd004a084c0c4815d1e26284c59c904520ae3ae40088d651bb6020c03e8d1319ce05f40bc80ae804f17f4012851d004e06242fe80251426373c18c8dda804f17440108027047a1352013c0250bfa284c0c4824b065100860c485fd004a147402682ff01ea013c2fe802500de0a14509803f004e01d486b828104e600dc320840b0cb61dbc33d8051035e4144174802080a31da40f1896f122a13042298cb9266500de013807501ea17f4012897b1242013c012802d01e21a92013c02501ea0a8c02682ff004e013c2fe806f142600fc6c58dff1a86038c26084c5098600dc36b8e7705b6181c49b4037806e0b6c3c289330202099c15d8320809b009c07a806f007e11040a680c7009e17f402680ed0351013601282a30bfa284c10f804d1c82354471d849709220b6c14882871256014449b404d8bfa03b2013c0f500de0a1489f80550ba2193c329806f050a44fc07a804f0bfa0094509803f0426053402680fb20a2120c892802d00da00dc6ff8d6519ce37948db802707061a448ff82bb0492495c119862f03d503ee2fe8025142604e4124832881eb0bb4037c06f020e03ec2fe802501ea14745098d8b02d2339c1a0817506fa27044df89c70d1604cc4dc41078bfa009428e8a13063903d607a92510bfa0c5a07ac5fd004a147492885fd004a284c0988dda80df003401280f5021601bc8d790b709ca17f4083410ba16e03d427280250bfa446c083c10703b61462083c04d00aa09541248201040503d692890b7009e00fc2fe80250ba213848ec80f501da446c083845f08ba0ba41038519088a013429d81a8820f42dc07a85a1004a446c2e884e123b217f412b837104fa041c02682e90a31041e01f85d11ee2080411d40f58ba242dc27091d924a200942fe829300de041c1748519088a06446fb40558bfa0094113802c807f17f401f80250526))) (q (q (ReplayFast.packedGroup 6 0xa8c22880df0712039c33f40eb925601c4056892f20961d6479c80dd006a24dc3b1867b01d6145c151802d09ee116445885eb067a0012075c0dd005a24ac27b807102ba062429582f31b1610d446d81db029102b649580dd006a24dc01680ad0bd601c427b92d30ebe1d643808f3901d6249c29c806d0756172c12e80ed0852203c92f833506823a447dc8517054503b60568fe500e103ae056807125a61d8439280dd006a24dc2dc85eb01d6000e00180d881d70eac7438ff9069240dc02284bd0ae619fc214930a815b037403886190c2a185c006892f124e02b4499892b0d160364744804481bb00d449b807101d6186430a8617001a24bc493893302be037406c40eb924a00b4612807081bb3a24002403580e224cc2dc8035124a3c6c495403580e200d433f8621125603743a180d8806b00d449785db01da40dc2bf8923212203ac1514035806a24aa06ec0ed00e224ac4998035125e172c1a486e5008a19fc8308621001a186406e403580e213d430a811d006903b60388927023a069a075c57b1255039607284ef0cdd0396072802d06fa03ac17a809881d70bd40248069031601aa072c66f0a36116c063409d84fa09ec04e8327025d038e0c480131be9037e2ba88831e021eb206ec4f5006903665968013124627740ae8189247500e601c898681af029c015403985ea00e206ac4c1038d034e25c818f0a350346036912b002501e60ef83f4803f2b7c38381648037006c00f816e80a7014c03c408d841a0232003c0070411033e00381aa8193001c14740c7800e035a062c00702fd030e003816c8183001c20740bf800e0762014c007005102f600386e08177001c1a140b9800e250a05bc00703fd02be00386948157001c93240a9800e1f4a053c0070ce502960038af28147001c587409f800e285204cc0071409024600389d8811f001c6024087800e261203cc00711dd01d6003891e80e3001c49a406f800e267a036c00709cd01ae0038a1e80d3001c5074067800e2c52032c00715a5017e0038a3480b7001c4d14055800e2bfa028c007164d013600389ee8097001c5174049800e28c2021c00717d901060038b22807f001c608403d800e2dca01cc00717f900de0038bf8805f001c5504027800e2722012c00716fd008600389fa803b001c57d4019800e26c200bc007145100560038b688027001c2744005800e0012004c007148e0bd446c4007802a004c003801701a213940044017803a062400b801304f200641a980fc8033004c00b80070042009400e8015042206240138a13003205f2013c013057e005a012c013003a005c13c851d06a6005400992d9002d007641080128033042423c8170802b005c009839b0026082c00b801304f200548288f4705ad005600b801304f23fb403890510042173c32992111ee60e6c07b84d508c2016c06c843f039200541e881e723fa18bc83291af0386088c25d4015802e004c13c8fed00e2414401085cf0ca648447b98347039203241cd8059047e15dc03e808301b206241f480dd08ee060431d4013831205740098015003a0fdc00c401d800e008411486530b9e490200cc013002a0084739835b0026005400c818500420144003905124824324240819e8033005c33881b1037611e423f858f0c71005600b8007004208946239320802700640178007247e1b3c009801507ee00640108007247e3f8401786cf0026005456d801d09c246bc067837c803b192c00b80210156213424984790b42120c00b863b03c215642f48d2a802b008432991e50b3e173c01b80a9109a01a400e819903e60084265837d148a021a009c0191b7e00640178013002a146400c80070d9e48fc010802501520294270806506b5009600c8fe10c96058a00ac02700320084003923f1d0a36ec2178fe10c9600bc00986cf004a13841ad8065014a058c00380210029009601e84e48027001c367923f0042370429f8025002500be00c837a802736fc742801280330064013c007004210c200cc0190042009c6c78d89063e3a146c0862f0579009e132800700420542012c4cb07c50066010800702aa335411080270abe19c411080250032001c112802102aa3b8c2408139063e1c4a013c7b9000d0096003802105be269a00cc00700420b7c5274017802e19c40124017802e001c0c48019044a1b04003801703120064112913f09024cc45098296804b00ac30980070032005c3f74019803220840ae4019804e00940ae80a3004e009411e815b0032147a012c1890042009475e8eb9024639cc5098328804b0094013c00701d60572012c007002e06240be810f047a056c00cc163002e001c0c484a4802f005c03e8576802f005c3388019004e1aa401b4019805e008401c80a9003200940c4803f06721bfc166831a807f008401c80a90b9e194a01cc02f006e005c0038189072e027c325817a806f008405580a50b9e0e5a017c0170ce2009e00b80070042062401385ef198a043c6c5811102cd009e2d582d500490066012802115b6062473980512402490489c80d318fe4c842e78019075e0e5c0fa81f7024a058c11f83ad0bd23bbc1b08043021e147c10a89d51c1500960038021024d005e00b80270a3a009401086a90d1e02aa013c017152a193c37c802e804b07a40108fed2481005e804800700421dcc0354007802e) (ReplayFast.packedGroup 6 0x4c016802b002e03040c48029181a0d040b28a13021e116c7e18353096a0f7404e808506e500be01680290312303400384af0682021a016c017006900ae1568028802f06240198029055a00a46068017005e004c0c48031002e00bc0158341031200a46068007009e00b42588597032e060a00bc06d002d00be0c4802f00da00ce0008070805f00cc014402b831200a4606802b002601b4156802f009e00c4019c45b100d00c624483d1004a122a017c02b000e06240828029005e201c016c06d00520ab40098189181a00b2017c02b00da00a415680130312001c0828c0d08b600b6016912b02c900b60368029055a004c0c48c0d000e122489583cb07ba0f4400f8001028e2eca015c189010e001a014c0290312001c1878063006900a600381890002029c0d2400b800e38243c483410282002c0684027800200d2012c001014d0086036801307be0e2a00cc1890129005e00080d680170a3428e4007801a003c00580170122013418486250c823bdc3b48007004e1d2422880c6800f00a413c8019000e0d4c019809f009a176c035857b0042076c0624019809a024431283091dee1db439287270016005c2db802900d20094016804b005615cc2368018805b16dc8858575003300645398c7303423aac010402b805209e400586ff047a09e412b85e9205a15ac0e780591e8e0a7c7b9806121e10096003804d012218941848ef70eda1c9400580170b6e098c01e82f9009615cc1be8121014e022c31b86350c36424434d400b8052033c0164001862a003c01590450bda00fc01d800b00022ab40714001801600ec00780892496053c01590450bda00fc33784ef20ae0a0430882050426083c28b80570592000479881d5004a098c1368499008218ec1618f75204e04b401b802f006237cc18382451d42366c66e8a891a761a0c61d8078806f01945638ab120d22b3a018c02f060e366c66e8d5f1a7605ac6d4402f953a00bc0188a98804b415c14080368017009401590570502003c044924b208a17b401f803b022a002c04d86a91d4e28f46218435001a0072005c66f20ae0a043089045040a083c021851b00723d3c136826f04c206343c3863b1fe6159400581bf01a604f409d8288808700fc337905705021844102820f001e145c02b82c9000218ec0208037947a00da020c05704da09bc020826118ea020c22b821c8083091475b86de8077492c01590450bda00fc337820523f20204222888b006e09848df803a804b022408a802b208a17b401f866f001e0c1c15b82ef008206246e3819d013610bc21a8d5f004a046c28b84c680833cdc0408dc680574874015403f841e415c140810c8077083c31d803b0b022a7c0ac80b5211500f62db80e8806f0c5403d402b817a0322007c00d00de023c007803f05be00f40538049031200ac05f82f6801f00dc00780931e7a01140c480bf24060c1c0204037806e012427b808e801f01040248093001e00fc021811b062a02641839348813303c479882d8801f00dc021851300de054c0078e9b0d5a16542104093807a0b7c03740898caa0034026407380da00aa031c341044a3034648936d00c6050c92480b680c709241a0936d00e6030c031800515c21fd419e801280c70d0413c806d00260b5c24185a50162018a039cc9106824db4114405f83e20382026c00700bd00660068018800f01240038021009a01141be809f0d1601aa026c0930099001e0168007013e0114026837d00920b7400c81db0116036c03540458bda0c543a880e4800f01ac24780451e7a146c0038099004d011605d80078156123c0148049000217b40548f3d04160c5439982790736045c93e90450a36275c0c4825d041e056c044808314f6006402283f1000e42a40398e730aae34446728c3b002e12c41f38dfd1b3e37d405981a308f604dc0cd40ab86fa13c403484c11f2a012406a808b03b6006404c80272306053c93e82dd009902660ed82eb0031024e16f802c8067022c2908033013e285c2dc8f1b142100ce045809300660df404584f9085e185404c84450026398a04cc5b901323c1c5108a2b01563fe439e8578813316e43b687690e4a02ac1e690f9143500ce1be808b0126169c0198a208127017c36e806a8117003404c4061882208c40814039a4960c5403d91df1eca1aa418d403189ee04d2006c2f5005a00c403082f505c20bbc056800d02560bcc37f814f0116239400488f10a1e0c2401c408b8dfe053c82b86b905fe25fc09f9081132d00e63128f1080630bd417082ef015a003409582f30c2a00c403088f10dfe00e40a7904b0eb2268479c817717c225744bd81db06a6252c4f5896c80c30bd405682e105de032c00640318c2a16fc1858f2505ea195418586150b7e00c4066840b20ed00c605682f505c20bbc006812b0dfe0c2c908848f037a0364030808b0c4a195430a85bf20ee00c404981ac81b30c2c17a82e105de003409589151226143c1a98473122102b617a803481573c6433c932f023d001e33285a5000e18441684007873602f4003408788ea3812038c0a71c1100d605580a700e2021c027802d09ee00d460d8071010e02ac016818902ae057436140ab80e200d401680ab1ecd01c61708035809e24cc06e8035126e00b403880ad125e24ac27b904b0eb23ce407583a107561c8c26b80d90a72)) (q (ReplayFast.packedGroup 4 0x3c0c4800b00060014000800702e604e2003c14500fe05c40e180fe800b000c00580c1052a051402f8189000a001c3179053027211ec2d082df001a19d400a40078006002c06082950312095c0578e088007002c00180a703a606246b48dd3000e01741538ddf04860772001c00b05c600042f680c1000a0b7c2b882770005002e0c480130002005c78980a70f123824077807d00da004435f800a8027057412780170026001200bc017049e0894010851c80270004060801900da0e240c48161002601b406880a1008d0066011801a8013003c00e80350002002400c401d806a002400f807308b60e6c00e87be803f009c01a805b0012014c039801d88b6025c7e3884109960e6c009861307963054354915303f21ddc1508fbd0ac6149a004c0250069001e003800d00ea0074028830b003e019c2818b710ede19ec97182f10011007e006801d000e014403380b907a50076006800f003a000405280a300aa019c06d8074803b00340078001014a019c00380a305ba0b9c004c00903b6007200bc029181a0624015802d005e004c0368031002e0d0425881131f860f4400f4017805e01b4009802b002e03040148c0d006612c2018c02f002e0304014802b181a00c403b806d00260304019c45b1f860d4c06883cb011a0272018c02f00da) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27730 : (runProg 6 (evenMask 217) (s27730,get4 s27730 0) p27730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h109 h112 h120 h122 h123 h124 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4291,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5005 u79 79) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2007,(R Z5842 u112 112),Z2007,Z2007⟩,⟨(R u57 Z2917 57),(R Z7481 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4622 u109 109) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z5172 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,Z3351⟩,⟨⟨Z462,(R (R Z4792 u78 78) u112 112),Z462,Z462⟩,⟨(R u32 Z1554 32),(R (R Z5465 u91 91) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2410,Z6895,Z2410,Z2410⟩,Z3710⟩,⟨⟨(R Z728 u16 16),(R (R Z4878 u78 78) u109 109),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u4 Z1831 4),Z5662,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2700 124),(R Z7296 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4356 u91 91) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1090 30),(R (R Z5035 u79 79) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2026,Z6002,Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z7620,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z264,(R Z4678 u120 120),Z264,Z264⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5325 u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2212,Z6634,Z2212,Z2212⟩,Z3415⟩,⟨⟨Z517,(R (R Z4812 u78 78) u91 91),Z517,Z517⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5502 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7021 u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3763⟩,⟨⟨Z864,(R (R Z4900 u78 78) u120 120),Z864,Z864⟩,⟨Z1871,(R Z5703 u120 120),Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z7408 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4416,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1158 87),Z5087,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2053,Z6178,Z2053,Z2053⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7788,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4739 u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u124 Z1436 124),Z5380,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2243,(R (R Z6698 u46 46) u64 64),Z2243,Z2243⟩,Z3500⟩,⟨⟨(R u68 Z581 68),(R (R Z4842 u78 78) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1743,(R Z5543 u109 109),Z1743,Z1743⟩,⟨Z2575,(R (R Z7078 u16 16) u46 46),Z2575,Z2575⟩,Z3829⟩,⟨⟨Z916,(R (R Z4944 u79 79) u109 109),Z916,Z916⟩,⟨(R Z1948 u46 46),(R Z5748 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),(R Z7431 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4086 u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4548,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1181 87),Z5137,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u121 Z2123 121),(R Z6318 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3245,Z7834,Z3245,Z3245⟩⟩,⟨⟨(R u1 Z389 1),(R Z4758 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5413 u120 120),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2391,(R Z6787 u16 16),Z2391,Z2391⟩,Z3639⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4860 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1796,(R (R Z5568 u112 112) u120 120),Z1796,Z1796⟩,⟨Z2639,(R Z7196 u16 16),Z2639,Z2639⟩,Z3877⟩,⟨⟨(R u4 Z987 4),(R Z4969 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,(R (R Z5789 u109 109) u112 112),Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R Z7462 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5013 u79 79) u109 109),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2011,Z5856,Z2011,Z2011⟩,⟨(R u57 Z2928 57),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4633 u109 109) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u30 Z1299 30),(R Z5179 u120 120),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2186 u122 122),Z6466,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3357⟩,⟨⟨Z482,(R Z4797 u78 78),Z482,Z482⟩,⟨(R u32 Z1560 32),(R (R Z5477 u91 91) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2414,(R Z6934 u16 16),Z2414,Z2414⟩,Z3729⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4883 u78 78) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),Z5674,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R (R Z7303 u16 16) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4380,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R Z5045 u79 79),Z1108,Z1108⟩,⟨Z2030,(R Z6042 u16 16),Z2030,Z2030⟩,⟨(R u57 Z3014 57),(R Z7663 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4714 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1349,Z5334,Z1349,Z1349⟩,⟨Z2219,Z6654,Z2219,Z2219⟩,Z3425⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4817 u78 78),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1692 65),Z5521,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z7033 u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3782⟩,⟨⟨Z887,(R Z4911 u79 79),Z887,Z887⟩,⟨(R u53 Z1891 53),(R Z5717 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2744 117),(R Z7414 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4478,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1163 87),(R Z5101 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2079 u120 120),Z6210,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7801,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u30 Z1455 30),(R (R Z5393 u109 109) u120 120),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2266 u60 60),(R Z6727 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3550⟩,⟨⟨(R u68 Z589 68),(R Z4847 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1755,(R Z5551 u109 109),Z1755,Z1755⟩,⟨Z2583,Z7084,Z2583,Z2583⟩,Z3835⟩,⟨⟨(R Z940 u23 23),(R Z4950 u79 79),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1954,(R (R Z5761 u109 109) u112 112),Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R Z7436 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4094 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4574 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),(R Z5150 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2145,(R (R Z6334 u16 16) u46 46),Z2145,Z2145⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7841 u64 64),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4762 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1510 30),(R (R Z5423 u91 91) u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6791 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3649⟩,⟨⟨(R u30 Z660 30),(R (R Z4864 u78 78) u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1803,Z5575,Z1803,Z1803⟩,⟨(R Z2660 u123 123),(R (R Z7201 u16 16) u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3882⟩,⟨⟨(R u68 Z1002 68),(R Z4973 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R Z5801 u112 112),Z1973,Z1973⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7468 u16 16),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4328 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z5021 u79 79) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2016,(R Z5871 u120 120),Z2016,Z2016⟩,⟨(R u121 Z2944 121),Z7514,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z243,(R Z4642 u109 109),Z243,Z243⟩,⟨(R u30 Z1307 30),Z5186,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2191,Z6486,Z2191,Z2191⟩,Z3375⟩,⟨⟨(R Z491 u78 78),(R (R Z4803 u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1569,(R (R Z5488 u91 91) u112 112),Z1569,Z1569⟩,⟨Z2418,(R (R Z6942 u16 16) u46 46),Z2418,Z2418⟩,Z3738⟩,⟨⟨Z811,(R (R Z4888 u78 78) u112 112),Z811,Z811⟩,⟨(R u68 Z1853 68),Z5679,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R Z7339 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4388,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R (R Z5052 u79 79) u120 120),Z1121,Z1121⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R u124 Z3097 124),(R Z7719 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z303,(R Z4719 u120 120),Z303,Z303⟩,⟨Z1364,(R Z5356 u112 112),Z1364,Z1364⟩,⟨Z2226,Z6666,Z2226,Z2226⟩,Z3467⟩,⟨⟨(R u4 Z554 4),(R Z4821 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1703 65),Z5527,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7053 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3800⟩,⟨⟨Z897,(R Z4919 u79 79),Z897,Z897⟩,⟨(R u117 Z1909 117),Z5724,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z7421 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4050 u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4490,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1172 87),(R Z5108 u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2083,(R Z6234 u16 16),Z2083,Z2083⟩,⟨(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z7819 u46 46),(R (R (R Z3207 u94 94) u122 122) u125 125),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4747 u78 78) u79 79) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5399 u112 112) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u124 Z2282 124),(R Z6749 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3591⟩,⟨⟨Z602,(R (R Z4851 u78 78) u109 109),Z602,Z602⟩,⟨Z1763,Z5558,Z1763,Z1763⟩,⟨Z2602,Z7142,Z2602,Z2602⟩,Z3854⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4959 u79 79) u91 91) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,(R Z5766 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2788 117),(R Z7442 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4114 u79 79)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4594 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5158 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2163,Z6350,Z2163,Z2163⟩,⟨(R u124 Z3291 124),(R Z7852 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4767 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5427 u91 91) u120 120),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2402,(R Z6828 u64 64),Z2402,Z2402⟩,Z3675⟩,⟨⟨Z718,(R (R Z4869 u78 78) u112 112),Z718,Z718⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨(R Z2665 u123 123),(R Z7274 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3886⟩,⟨⟨(R u68 Z1010 68),(R Z4978 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1977,Z1977⟩,⟨Z2865,(R (R Z7473 u16 16) u64 64),Z2865,Z2865⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4342 u91 91) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u30 Z1081 30),(R (R (R Z5029 u79 79) u109 109) u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2022,(R Z5970 u16 16),Z2022,Z2022⟩,⟨(R u57 Z2953 57),(R Z7562 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z251,(R (R Z4660 u112 112) u120 120),Z251,Z251⟩,⟨Z1328,(R Z5315 u91 91),Z1328,Z1328⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,Z3384⟩,⟨⟨Z503,(R (R Z4807 u78 78) u91 91),Z503,Z503⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5495 u91 91) u120 120),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6964,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3758⟩,⟨⟨(R u65 Z845 65),(R (R Z4894 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R (R Z5689 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z7400 u16 16),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4398,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5080 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7731 u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4733 u78 78) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1399 32),Z5372,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2239 u123 123),Z6677,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3493⟩,⟨⟨(R u4 Z566 4),(R Z4838 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1734,Z5537,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7071 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3823⟩,⟨⟨Z908,(R Z4940 u79 79),Z908,Z908⟩,⟨Z1937,(R Z5732 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2755 53),(R Z7426 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4074 u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4532,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1177 87),Z5128,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u57 Z2095 57),(R Z6298 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3233 u64 64),(R Z7827 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4753 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1499 u125 125),(R Z5404 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2318 u46 46),(R Z6781 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3619⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4855 u78 78) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1782,(R Z5564 u109 109),Z1782,Z1782⟩,⟨(R Z2611 u122 122),(R Z7189 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3873⟩,⟨⟨(R u4 Z978 4),(R (R Z4964 u79 79) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R Z5773 u112 112),Z1965,Z1965⟩,⟨(R u53 Z2807 53),(R (R Z7457 u16 16) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4606 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1268 121),(R (R Z5165 u109 109) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2169,(R Z6398 u64 64),Z2169,Z2169⟩,Z3331⟩,⟨⟨Z436,(R Z4788 u78 78),Z436,Z436⟩,⟨(R u30 Z1518 30),(R (R Z5450 u91 91) u120 120),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2406,(R Z6878 u46 46),Z2406,Z2406⟩,Z3683⟩,⟨⟨Z722,(R Z4874 u78 78),Z722,Z722⟩,⟨(R u4 Z1822 4),Z5654,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2690 u60 60),(R Z7282 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R Z4998 u79 79) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,(R (R Z5833 u109 109) u120 120),Z1995,Z1995⟩,⟨(R Z2881 u64 64),(R Z7477 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4292,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1056 117),(R (R Z5008 u79 79) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2008,(R (R Z5843 u112 112) u120 120),Z2008,Z2008⟩,⟨(R u57 Z2918 57),(R (R Z7482 u16 16) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4624 u109 109) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),(R (R Z5174 u112 112) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2180,Z6442,Z2180,Z2180⟩,Z3352⟩,⟨⟨Z464,(R Z4793 u78 78),Z464,Z464⟩,⟨(R u32 Z1556 32),(R (R Z5466 u91 91) u112 112),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2411,(R Z6902 u16 16),Z2411,Z2411⟩,Z3719⟩,⟨⟨(R Z729 u16 16),(R (R (R Z4879 u78 78) u109 109) u120 120),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u4 Z1833 4),(R Z5664 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2701 124),(R Z7298 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4362 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1093 30),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2027,Z6006,Z2027,Z2027⟩,⟨(R u57 Z3011 57),Z7641,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z270,Z4686,Z270,Z270⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5326 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2215,Z6642,Z2215,Z2215⟩,Z3417⟩,⟨⟨Z523,(R Z4814 u78 78),Z523,Z523⟩,⟨(R u1 Z1663 1),(R (R Z5504 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z7026 u64 64),Z2459,Z2459⟩,Z3776⟩,⟨⟨Z877,(R Z4903 u78 78),Z877,Z877⟩,⟨(R u53 Z1874 53),(R Z5704 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R Z7409 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4418,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1160 87),(R Z5096 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2060,Z6182,Z2060,Z2060⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7795 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4740 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5381,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2247,(R Z6706 u64 64),Z2247,Z2247⟩,Z3505⟩,⟨⟨(R u68 Z583 68),(R Z4843 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1746,(R Z5544 u112 112),Z1746,Z1746⟩,⟨Z2576,(R Z7079 u16 16),Z2576,Z2576⟩,Z3830⟩,⟨⟨Z917,(R (R Z4945 u79 79) u112 112),Z917,Z917⟩,⟨(R Z1949 u46 46),(R Z5749 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2761 53),(R Z7432 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4552,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5138,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z6322 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3246,(R Z7837 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z392 1),(R Z4759 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1505 30),Z5417,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6788 u16 16),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3641⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4861 u78 78) u112 112),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1797,(R Z5570 u112 112),Z1797,Z1797⟩,⟨Z2645,(R (R Z7198 u16 16) u46 46),Z2645,Z2645⟩,Z3878⟩,⟨⟨(R u4 Z989 4),(R Z4970 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,(R (R Z5792 u109 109) u120 120),Z1970,Z1970⟩,⟨(R u53 Z2820 53),(R (R Z7464 u16 16) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4310,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5014 u79 79) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2012,(R Z5859 u120 120),Z2012,Z2012⟩,⟨(R u57 Z2929 57),(R Z7486 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4634 u109 109) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1300 30),Z5181,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2187 u122 122),Z6470,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3359⟩,⟨⟨(R Z487 u78 78),(R Z4798 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1563 32),(R (R Z5482 u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2415,(R Z6935 u16 16),Z2415,Z2415⟩,Z3733⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z4884 u78 78) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1838 4),Z5675,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z7304 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4382,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R Z5046 u79 79),Z1114,Z1114⟩,⟨Z2032,Z6050,Z2032,Z2032⟩,⟨(R u57 Z3015 57),(R Z7674 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4716 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1355,Z5338,Z1355,Z1355⟩,⟨Z2220,(R Z6657 u46 46),Z2220,Z2220⟩,Z3430⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4818 u78 78) u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u65 Z1694 65),Z5523,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7035 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3787⟩,⟨⟨Z888,(R (R Z4913 u79 79) u109 109),Z888,Z888⟩,⟨(R u117 Z1900 117),(R Z5718 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),(R Z7415 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4482 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1164 87),Z5104,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6214,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3198,(R Z7807 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4744 u78 78) u79 79) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,(R Z5395 u109 109),Z1473,Z1473⟩,⟨(R u124 Z2271 124),(R Z6733 u16 16),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3574⟩,⟨⟨(R u68 Z590 68),(R Z4848 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1760,(R Z5552 u112 112),Z1760,Z1760⟩,⟨Z2585,Z7089,Z2585,Z2585⟩,Z3837⟩,⟨⟨Z941,(R Z4951 u79 79),Z941,Z941⟩,⟨Z1955,(R Z5762 u109 109),Z1955,Z1955⟩,⟨(R u117 Z2785 117),(R Z7438 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4098 u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4582,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1205 u23 23),Z5151,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2150,(R Z6338 u16 16),Z2150,Z2150⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7842 u64 64),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4763 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R (R Z5424 u91 91) u112 112),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R (R Z2399 u78 78) u109 109),(R (R Z6792 u16 16) u64 64),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3651⟩,⟨⟨(R u30 Z669 30),(R Z4866 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1805,Z5576,Z1805,Z1805⟩,⟨(R Z2661 u123 123),Z7220,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3883⟩,⟨⟨(R u68 Z1004 68),(R Z4974 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,Z5802,Z1974,Z1974⟩,⟨(R u117 Z2846 117),(R (R Z7470 u16 16) u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4330 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z5022 u79 79) u112 112),Z1076,Z1076⟩,⟨Z2018,(R Z5895 u16 16),Z2018,Z2018⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z7516,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z248,(R Z4648 u109 109),Z248,Z248⟩,⟨Z1316,(R Z5188 u120 120),Z1316,Z1316⟩,⟨Z2194,(R Z6490 u64 64),Z2194,Z2194⟩,Z3376⟩,⟨⟨(R Z492 u78 78),(R (R Z4804 u78 78) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1572,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1572,Z1572⟩,⟨Z2420,(R Z6943 u16 16),Z2420,Z2420⟩,Z3739⟩,⟨⟨(R u1 Z814 1),(R (R Z4890 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R (R Z5683 u109 109) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2727 53),(R Z7384 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4390 u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5053 u79 79) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,(R Z6110 u16 16),Z2042,Z2042⟩,⟨(R u124 Z3098 124),Z7720,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4720 u120 120),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1367,(R Z5365 u109 109),Z1367,Z1367⟩,⟨Z2233,(R Z6669 u64 64),Z2233,Z2233⟩,Z3488⟩,⟨⟨(R u4 Z555 4),(R (R Z4822 u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1706,(R Z5528 u120 120),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3801⟩,⟨⟨Z899,(R Z4920 u79 79),Z899,Z899⟩,⟨(R u117 Z1913 117),(R (R Z5725 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7422 u16 16) u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4060 u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4498 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1174 87),Z5109,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2086 57),Z6246,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3209 u94 94) u122 122) u125 125),Z7820,(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4749 u78 78) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5401 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u124 Z2284 124),(R Z6763 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3596⟩,⟨⟨Z603,(R (R Z4852 u78 78) u112 112),Z603,Z603⟩,⟨Z1764,(R (R Z5559 u109 109) u112 112),Z1764,Z1764⟩,⟨(R Z2607 u122 122),(R (R Z7169 u46 46) u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3861⟩,⟨⟨Z970,(R (R Z4960 u79 79) u91 91),Z970,Z970⟩,⟨Z1962,(R Z5767 u109 109),Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R (R Z7443 u16 16) u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4115 u79 79)⟩⟩,⟨⟨⟨Z175,(R Z4596 u112 112),Z175,Z175⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨Z2164,Z6358,Z2164,Z2164⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u65 Z428 65),(R (R Z4784 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5429 u91 91),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,Z3677⟩,⟨⟨Z719,(R Z4870 u78 78),Z719,Z719⟩,⟨Z1815,(R Z5582 u120 120),Z1815,Z1815⟩,⟨Z2666,Z7275,Z2666,Z2666⟩,(R (R Z3974 u78 78) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z4991 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,(R (R Z5822 u109 109) u112 112),Z1982,Z1982⟩,⟨Z2871,(R Z7474 u16 16),Z2871,Z2871⟩,(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4346 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5030 u79 79) u109 109),Z1082,Z1082⟩,⟨Z2023,Z5974,Z2023,Z2023⟩,⟨(R u57 Z2954 57),Z7567,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z253,(R Z4666 u112 112),Z253,Z253⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5317 u91 91),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2204,Z6622,Z2204,Z2204⟩,Z3385⟩,⟨⟨Z512,(R (R Z4808 u78 78) u91 91),Z512,Z512⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5497 u91 91),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6976,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3759⟩,⟨⟨(R u65 Z851 65),(R Z4896 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),(R Z5691 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z7402 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4400,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5081 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2047,Z6146,Z2047,Z2047⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7779,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z334,(R (R Z4735 u78 78) u79 79),Z334,Z334⟩,⟨(R u32 Z1405 32),(R Z5374 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2240 u123 123),Z6678,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3495⟩,⟨⟨(R u68 Z574 68),(R Z4839 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1735,(R Z5538 u120 120),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7073 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3826⟩,⟨⟨Z911,(R Z4941 u79 79),Z911,Z911⟩,⟨(R Z1945 u46 46),(R (R Z5734 u112 112) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2756 53),(R Z7428 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4536,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1178 87),Z5129,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2112 121),(R Z6302 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3234 u64 64),(R (R Z7829 u46 46) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4754 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5407,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R Z2319 u46 46),(R Z6782 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3620⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4857 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1787,(R Z5565 u109 109),Z1787,Z1787⟩,⟨Z2622,(R Z7190 u16 16),Z2622,Z2622⟩,Z3874⟩,⟨⟨(R u4 Z980 4),(R (R Z4965 u79 79) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R Z5779 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2808 53),(R Z7458 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4126⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4614,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R Z5166 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,Z3337⟩,⟨⟨Z440,(R Z4789 u78 78),Z440,Z440⟩,⟨(R u30 Z1519 30),(R Z5452 u91 91),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2407,(R Z6879 u46 46),Z2407,Z2407⟩,Z3684⟩,⟨⟨Z723,(R Z4875 u78 78),Z723,Z723⟩,⟨(R u4 Z1825 4),Z5657,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u60 60),(R (R Z7289 u46 46) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,(R Z3980 u78 78)⟩,⟨⟨Z1023,(R Z5000 u79 79),Z1023,Z1023⟩,⟨Z1998,(R (R Z5834 u109 109) u120 120),Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R (R Z7478 u16 16) u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4296,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1058 117),(R Z5010 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2009,(R (R Z5848 u112 112) u120 120),Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R (R Z7483 u16 16) u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4626 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,(R Z5176 u112 112),Z1288,Z1288⟩,⟨(R Z2183 u122 122),(R Z6446 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3353⟩,⟨⟨Z466,(R Z4794 u78 78),Z466,Z466⟩,⟨(R u32 Z1557 32),(R (R Z5469 u91 91) u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2412,Z6914,Z2412,Z2412⟩,Z3725⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4881 u78 78) u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1834 4),Z5670,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2706 124),(R Z7301 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4366 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5040 u79 79) u112 112),Z1103,Z1103⟩,⟨Z2028,Z6010,Z2028,Z2028⟩,⟨(R u57 Z3012 57),Z7655,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4690,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1346,Z5330,Z1346,Z1346⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,Z3418⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4815 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u1 Z1666 1),(R (R Z5505 u91 91) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7028,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3778⟩,⟨⟨Z882,(R Z4905 u79 79),Z882,Z882⟩,⟨(R u53 Z1879 53),(R Z5709 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),(R Z7411 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4420,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1161 87),(R (R Z5098 u91 91) u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6186,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7797,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4741 u78 78) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨Z2249,(R Z6710 u64 64),Z2249,Z2249⟩,Z3506⟩,⟨⟨(R u68 Z586 68),(R Z4844 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1749,Z5545,Z1749,Z1749⟩,⟨Z2581,(R Z7080 u16 16),Z2581,Z2581⟩,Z3831⟩,⟨⟨Z926,(R Z4946 u79 79),Z926,Z926⟩,⟨(R Z1950 u46 46),(R Z5753 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2762 53),(R (R Z7433 u16 16) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4090 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4558 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1197 32),Z5142,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2131 u109 109),(R Z6326 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3247,(R Z7838 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4760 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1508 30),(R Z5419 u91 91),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z6789 u16 16) u46 46),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3644⟩,⟨⟨Z657,(R Z4862 u78 78),Z657,Z657⟩,⟨Z1799,(R Z5571 u112 112),Z1799,Z1799⟩,⟨Z2649,(R Z7199 u16 16),Z2649,Z2649⟩,Z3880⟩,⟨⟨(R u4 Z990 4),(R (R Z4971 u79 79) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,(R Z5795 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2843 117),(R Z7465 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4314 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5017 u79 79) u120 120),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2013,(R Z5864 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2942 121),(R (R Z7487 u16 16) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R (R Z4635 u109 109) u120 120),Z225,Z225⟩,⟨Z1302,Z5182,Z1302,Z1302⟩,⟨(R Z2188 u122 122),Z6474,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3372⟩,⟨⟨(R Z488 u78 78),(R (R Z4799 u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1565,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1565,Z1565⟩,⟨Z2416,(R Z6937 u16 16),Z2416,Z2416⟩,Z3735⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z4885 u78 78) u112 112) u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),(R Z5676 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z7305 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4384,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z5047 u79 79) u120 120),Z1115,Z1115⟩,⟨Z2033,Z6054,Z2033,Z2033⟩,⟨(R u124 Z3095 124),(R (R Z7684 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z281,(R Z4717 u120 120),Z281,Z281⟩,⟨Z1358,Z5352,Z1358,Z1358⟩,⟨Z2222,(R Z6658 u46 46),Z2222,Z2222⟩,Z3462⟩,⟨⟨Z546,(R (R Z4819 u78 78) u112 112),Z546,Z546⟩,⟨(R u65 Z1698 65),(R Z5524 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7038 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z890,(R (R Z4914 u79 79) u112 112),Z890,Z890⟩,⟨(R u117 Z1903 117),Z5720,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z7417 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4486 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1165 87),Z5105,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6222,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7812 u46 46),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4745 u78 78) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1484,(R Z5396 u109 109),Z1484,Z1484⟩,⟨(R u124 Z2276 124),Z6740,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3575⟩,⟨⟨(R u68 Z592 68),(R Z4849 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1761,Z5554,Z1761,Z1761⟩,⟨Z2598,Z7120,Z2598,Z2598⟩,Z3839⟩,⟨⟨(R Z942 u23 23),(R (R Z4952 u79 79) u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1957,(R Z5763 u109 109),Z1957,Z1957⟩,⟨(R u117 Z2786 117),(R (R Z7440 u16 16) u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4586,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1209 87),Z5156,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2151,(R Z6342 u16 16),Z2151,Z2151⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7845 u46 46) u64 64),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u78 78) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5425 u91 91),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6798,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3671⟩,⟨⟨Z716,(R Z4867 u78 78),Z716,Z716⟩,⟨Z1808,(R Z5577 u120 120),Z1808,Z1808⟩,⟨Z2662,Z7242,Z2662,Z2662⟩,Z3884⟩,⟨⟨(R u68 Z1006 68),(R (R Z4975 u79 79) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,(R Z5812 u120 120),Z1975,Z1975⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7471 u16 16),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4334 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u30 Z1078 30),(R Z5027 u79 79),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2020,Z5947,Z2020,Z2020⟩,⟨(R u57 Z2951 57),(R Z7518 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z249,(R Z4656 u112 112),Z249,Z249⟩,⟨Z1317,(R Z5189 u120 120),Z1317,Z1317⟩,⟨Z2196,Z6502,Z2196,Z2196⟩,Z3380⟩,⟨⟨Z493,(R (R (R Z4805 u78 78) u91 91) u109 109),Z493,Z493⟩,⟨(R u87 Z1594 87),(R (R Z5492 u91 91) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2421,(R Z6944 u16 16),Z2421,Z2421⟩,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z4892 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5687 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z7387 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4392 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),(R Z5056 u79 79),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6114,Z2044,Z2044⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7728 u46 46),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u87 Z317 87),Z4730,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1394,(R Z5366 u112 112),Z1394,Z1394⟩,⟨(R Z2236 u123 123),(R Z6670 u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3489⟩,⟨⟨(R u4 Z560 4),(R Z4824 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1712,(R Z5534 u109 109),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7068 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3803⟩,⟨⟨Z901,(R (R Z4937 u79 79) u91 91),Z901,Z901⟩,⟨(R Z1919 u109 109),(R (R Z5728 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2753,(R Z7423 u16 16),Z2753,Z2753⟩,(R Z4066 u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4520,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1175 87),(R Z5111 u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u57 Z2089 57),Z6286,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R Z7822 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4750 u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5402 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2290 u112 112),(R Z6764 u16 16),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3613⟩,⟨⟨Z609,(R Z4853 u78 78),Z609,Z609⟩,⟨Z1765,(R Z5561 u109 109),Z1765,Z1765⟩,⟨(R Z2608 u122 122),(R Z7173 u16 16),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3866⟩,⟨⟨(R u4 Z973 4),(R (R Z4961 u79 79) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,(R (R Z5770 u112 112) u120 120),Z1963,Z1963⟩,⟨(R Z2805 u120 120),(R Z7455 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩,(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4598,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),(R Z5161 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2166,Z6378,Z2166,Z2166⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R Z4785 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z5430 u91 91),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2404,(R Z6870 u46 46),Z2404,Z2404⟩,Z3680⟩,⟨⟨Z720,(R Z4871 u78 78),Z720,Z720⟩,⟨Z1816,(R Z5583 u120 120),Z1816,Z1816⟩,⟨Z2667,(R Z7279 u46 46),Z2667,Z2667⟩,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R Z4993 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z5824 u109 109) u120 120),Z1984,Z1984⟩,⟨Z2878,(R (R Z7475 u16 16) u46 46),Z2878,Z2878⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4352 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z5032 u79 79) u109 109) u120 120),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2024,Z5982,Z2024,Z2024⟩,⟨(R u57 Z2955 57),Z7576,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z254,(R Z4670 u112 112),Z254,Z254⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5319 u91 91) u109 109),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2207,(R Z6626 u64 64),Z2207,Z2207⟩,Z3412⟩,⟨⟨Z514,(R (R (R Z4809 u78 78) u91 91) u120 120),Z514,Z514⟩,⟨(R u32 Z1611 32),(R Z5498 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z6981 u64 64),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3761⟩,⟨⟨(R u65 Z854 65),(R Z4897 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1863 68),(R Z5692 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),(R Z7405 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4408 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u94 94),(R Z5084 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z6162,Z2050,Z2050⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7783 u46 46),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1418 u60 60),(R Z5375 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2241 u123 123),Z6682,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3496⟩,⟨⟨(R u68 Z577 68),(R Z4840 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨Z2560,(R Z7076 u16 16),Z2560,Z2560⟩,Z3827⟩,⟨⟨Z913,(R Z4942 u79 79),Z913,Z913⟩,⟨(R Z1946 u46 46),(R Z5736 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2757 53),(R Z7429 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4538 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1179 87),(R Z5131 u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2117 121),(R Z6306 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3235 u64 64),(R Z7831 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z384,(R Z4756 u78 78),Z384,Z384⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5408 u120 120),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2320 u46 46),(R Z6784 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3633⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4858 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1788,(R Z5566 u112 112),Z1788,Z1788⟩,⟨Z2623,(R Z7191 u16 16),Z2623,Z2623⟩,Z3875⟩,⟨⟨(R u4 Z984 4),(R Z4967 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,(R Z5785 u120 120),Z1967,Z1967⟩,⟨(R u53 Z2809 53),(R Z7459 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4618,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R Z5168 u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2173,Z6418,Z2173,Z2173⟩,Z3339⟩,⟨⟨Z459,(R Z4790 u78 78),Z459,Z459⟩,⟨(R u30 Z1520 30),(R (R Z5460 u91 91) u120 120),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2408,(R (R Z6880 u46 46) u64 64),Z2408,Z2408⟩,Z3686⟩,⟨⟨Z724,(R (R (R Z4876 u78 78) u109 109) u112 112),Z724,Z724⟩,⟨(R u4 Z1827 4),(R Z5659 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2692 u60 60),(R Z7291 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5003 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,(R Z5837 u109 109),Z2001,Z2001⟩,⟨(R Z2885 u64 64),(R (R Z7479 u16 16) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4298 u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R Z5011 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2010,(R (R Z5849 u112 112) u120 120),Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R (R Z7484 u16 16) u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4628 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u30 Z1294 30),(R Z5177 u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2185 u122 122),Z6462,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3355⟩,⟨⟨Z476,(R (R Z4795 u78 78) u120 120),Z476,Z476⟩,⟨(R u32 Z1559 32),(R Z5476 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2413,(R Z6917 u16 16),Z2413,Z2413⟩,Z3727⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4882 u78 78) u109 109),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u4 Z1836 4),(R Z5673 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u120 120),(R Z7302 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4376,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R (R Z5041 u79 79) u112 112),Z1105,Z1105⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨(R u57 Z3013 57),(R Z7656 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4694 u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1347,(R Z5333 u112 112),Z1347,Z1347⟩,⟨Z2217,(R Z6650 u64 64),Z2217,Z2217⟩,Z3422⟩,⟨⟨(R Z543 u91 91),(R Z4816 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5508 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2476 u16 16) u46 46),(R Z7031 u46 46),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,Z3780⟩,⟨⟨Z885,(R Z4907 u79 79),Z885,Z885⟩,⟨(R u53 Z1885 53),Z5716,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2742 117),(R Z7412 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4472,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1162 87),(R Z5100 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2078 u112 112),Z6206,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3158,(R Z7799 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4742 u78 78) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u30 Z1450 30),(R (R Z5390 u109 109) u112 112),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2255,(R Z6716 u16 16),Z2255,Z2255⟩,Z3517⟩,⟨⟨(R u68 Z587 68),(R (R Z4845 u78 78) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1750,Z5546,Z1750,Z1750⟩,⟨Z2582,(R (R Z7081 u16 16) u64 64),Z2582,Z2582⟩,Z3833⟩,⟨⟨(R Z938 u23 23),(R (R Z4948 u79 79) u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1952,Z5760,Z1952,Z1952⟩,⟨(R u53 Z2763 53),(R Z7435 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4092 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4564 u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),(R Z5149 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2136,(R Z6330 u16 16),Z2136,Z2136⟩,⟨Z3257,(R (R Z7839 u46 46) u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4761 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1509 30),(R Z5422 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6790 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3645⟩,⟨⟨(R u30 Z658 30),(R Z4863 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1802,(R Z5573 u120 120),Z1802,Z1802⟩,⟨Z2658,(R Z7200 u16 16),Z2658,Z2658⟩,Z3881⟩,⟨⟨(R u68 Z999 68),(R (R Z4972 u79 79) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R (R Z5798 u112 112) u120 120),Z1972,Z1972⟩,⟨(R u117 Z2844 117),(R Z7466 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4322 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5019 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2014,(R Z5865 u120 120),Z2014,Z2014⟩,⟨(R u121 Z2943 121),(R (R Z7488 u16 16) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R (R Z4636 u109 109) u120 120),Z228,Z228⟩,⟨(R u30 Z1305 30),(R Z5183 u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2189,(R Z6478 u46 46),Z2189,Z2189⟩,Z3373⟩,⟨⟨Z490,(R (R Z4802 u78 78) u91 91),Z490,Z490⟩,⟨Z1566,(R (R Z5486 u91 91) u109 109),Z1566,Z1566⟩,⟨Z2417,(R Z6940 u16 16),Z2417,Z2417⟩,Z3737⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4887 u78 78) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1851 68),Z5678,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R Z4010 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4386,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,(R Z5049 u79 79),Z1118,Z1118⟩,⟨Z2038,Z6074,Z2038,Z2038⟩,⟨(R u124 Z3096 124),(R Z7686 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z302 u23 23),(R Z4718 u120 120),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1363,Z5354,Z1363,Z1363⟩,⟨Z2224,Z6662,Z2224,Z2224⟩,Z3465⟩,⟨⟨(R u4 Z548 4),(R Z4820 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1700 65),(R Z5525 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7049 u46 46),Z2507,Z2507⟩,Z3799⟩,⟨⟨Z895,(R Z4915 u79 79),Z895,Z895⟩,⟨(R u117 Z1907 117),(R Z5721 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7420 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4488 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1169 87),(R Z5107 u109 109),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6226,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R Z7814 u46 46) u64 64),(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4746 u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1485,(R Z5397 u112 112),Z1485,Z1485⟩,⟨(R u124 Z2278 124),Z6742,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3586⟩,⟨⟨Z599,(R Z4850 u78 78),Z599,Z599⟩,⟨Z1762,(R Z5555 u120 120),Z1762,Z1762⟩,⟨Z2599,Z7122,Z2599,Z2599⟩,Z3840⟩,⟨⟨(R u87 Z956 87),(R (R Z4956 u79 79) u91 91),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1959,(R (R Z5764 u109 109) u120 120),Z1959,Z1959⟩,⟨(R u117 Z2787 117),(R Z7441 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4108 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4590 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1211 87),(R Z5157 u109 109),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2157 u46 46),(R (R Z6346 u16 16) u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7847 u64 64),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4766 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5426 u91 91),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2401,(R Z6825 u46 46),Z2401,Z2401⟩,Z3672⟩,⟨⟨Z717,(R (R Z4868 u78 78) u109 109),Z717,Z717⟩,⟨Z1813,Z5579,Z1813,Z1813⟩,⟨(R Z2663 u123 123),(R Z7271 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3885⟩,⟨⟨(R u68 Z1008 68),(R Z4977 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,(R Z5813 u120 120),Z1976,Z1976⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7472 u16 16),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4338 u91 91) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5028 u79 79),Z1079,Z1079⟩,⟨Z2021,Z5958,Z2021,Z2021⟩,⟨(R u57 Z2952 57),(R Z7556 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z250,(R (R Z4658 u112 112) u120 120),Z250,Z250⟩,⟨Z1322,(R Z5313 u91 91),Z1322,Z1322⟩,⟨Z2197,Z6510,Z2197,Z2197⟩,Z3382⟩,⟨⟨Z499,(R (R (R Z4806 u78 78) u91 91) u112 112),Z499,Z499⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5493 u91 91) u112 112),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2444,(R (R Z6945 u16 16) u64 64),Z2444,Z2444⟩,Z3756⟩,⟨⟨(R u65 Z843 65),(R Z4893 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R Z5688 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7393 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨Z88,(R Z4396 u112 112),Z88,Z88⟩,⟨Z1125,Z5074,Z1125,Z1125⟩,⟨Z2045,Z6122,Z2045,Z2045⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7729 u46 46) u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u87 Z323 87),Z4732,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u32 Z1395 32),Z5371,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2238 u123 123),(R Z6671 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3491⟩,⟨⟨(R u4 Z561 4),(R Z4825 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1729,(R Z5535 u112 112),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7070 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3806⟩,⟨⟨Z903,(R Z4938 u79 79),Z903,Z903⟩,⟨Z1924,(R Z5731 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2754 53),(R Z7425 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4068 u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4524 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1176 87),Z5113,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u57 Z2091 57),(R Z6294 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3232 u64 64),Z7824,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4752 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5403,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2316 u46 46),(R Z6780 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3614⟩,⟨⟨Z615,(R Z4854 u78 78),Z615,Z615⟩,⟨Z1770,(R (R Z5562 u109 109) u120 120),Z1770,Z1770⟩,⟨(R Z2610 u122 122),(R Z7187 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3868⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4962 u79 79) u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,(R Z5772 u112 112),Z1964,Z1964⟩,⟨Z2806,(R Z7456 u16 16),Z2806,Z2806⟩,(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4602,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),Z5164,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2167,Z6394,Z2167,Z2167⟩,Z3325⟩,⟨⟨(R u65 Z431 65),(R Z4787 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1517 30),(R Z5448 u91 91),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2405,(R Z6873 u64 64),Z2405,Z2405⟩,Z3682⟩,⟨⟨Z721,(R (R Z4872 u78 78) u120 120),Z721,Z721⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨Z2670,Z7280,Z2670,Z2670⟩,(R Z3977 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z4995 u79 79) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,(R (R Z5828 u109 109) u120 120),Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7476 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4354 u91 91) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5034 u79 79) u109 109),Z1088,Z1088⟩,⟨Z2025,Z5986,Z2025,Z2025⟩,⟨(R u57 Z2956 57),Z7586,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z258,(R Z4672 u112 112),Z258,Z258⟩,⟨(R Z1338 u122 122),(R (R Z5323 u91 91) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2210,Z6630,Z2210,Z2210⟩,Z3413⟩,⟨⟨Z515,(R (R Z4811 u78 78) u91 91),Z515,Z515⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5499 u91 91) u120 120),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),Z6986,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3762⟩,⟨⟨Z859,(R (R Z4899 u78 78) u120 120),Z859,Z859⟩,⟨(R u68 Z1864 68),(R Z5698 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z7407 u16 16) u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4414,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1157 87),Z5086,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2052,(R Z6174 u16 16),Z2052,Z2052⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7784,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4737 u78 78) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 Z1435 124),(R Z5378 u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2242,(R Z6694 u46 46),Z2242,Z2242⟩,Z3498⟩,⟨⟨(R u68 Z580 68),(R (R Z4841 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1738,Z5542,Z1738,Z1738⟩,⟨Z2574,(R Z7077 u16 16),Z2574,Z2574⟩,Z3828⟩,⟨⟨Z914,(R Z4943 u79 79),Z914,Z914⟩,⟨Z1947,(R Z5737 u112 112),Z1947,Z1947⟩,⟨(R u53 Z2758 53),(R (R Z7430 u16 16) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4082 u79 79)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4540 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1180 87),Z5132,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u121 Z2119 121),(R Z6314 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3237,(R Z7833 u46 46),Z3237,Z3237⟩⟩,⟨⟨Z387,(R Z4757 u78 78),Z387,Z387⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5410,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2321,(R Z6785 u16 16),Z2321,Z2321⟩,Z3635⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4859 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1789,(R Z5567 u112 112),Z1789,Z1789⟩,⟨Z2634,(R Z7193 u16 16),Z2634,Z2634⟩,Z3876⟩,⟨⟨(R u4 Z986 4),(R Z4968 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R (R Z7460 u16 16) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4620,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z5171 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2175,Z6422,Z2175,Z2175⟩,Z3341⟩,⟨⟨Z461,(R (R Z4791 u78 78) u109 109),Z461,Z461⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨Z2409,(R Z6886 u16 16),Z2409,Z2409⟩,Z3691⟩,⟨⟨Z725,(R (R Z4877 u78 78) u109 109),Z725,Z725⟩,⟨(R u4 Z1828 4),Z5661,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2694 124),(R Z7295 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R Z3988 u78 78)⟩,⟨⟨(R Z1044 u23 23),(R (R Z5004 u79 79) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2005,(R (R Z5839 u112 112) u120 120),Z2005,Z2005⟩,⟨(R u57 Z2914 57),(R Z7480 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4290⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27730 ok27730)
