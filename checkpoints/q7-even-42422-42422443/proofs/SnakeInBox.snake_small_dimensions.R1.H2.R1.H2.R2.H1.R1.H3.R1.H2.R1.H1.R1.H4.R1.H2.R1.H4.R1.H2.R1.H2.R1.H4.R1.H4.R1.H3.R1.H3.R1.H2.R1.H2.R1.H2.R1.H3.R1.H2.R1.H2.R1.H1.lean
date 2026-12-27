import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 999920078051573848) (lf 90117)) (node (lf 8486322021408760414342) (lf 786516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707854109071898132676) (lf 1022424877619511318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 8117396136133673811988) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646745) (lf 95666572099630) (lf 1646745) (lf 1646745)) (node (lf 131953274978448) (lf 8855364995867386429492) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134419) (lf 138001461411888) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8117504223624242528278) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 113258758144078) (lf 1812127763) (lf 1812127763)) (node (lf 12416622761) (lf 9298086866831360507980) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 6493974566855176880140) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783935) (lf 7969822190140798730272) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805797005) (lf 112161863598126) (lf 10805797005) (lf 10805797005)) (node (lf 127008023109831) (lf 9298194966416557129828) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798918) (lf 8117315068041846112270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 8560118009296671146032) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 15301640288) (lf 12416524455) (lf 12416524455)) (node (lf 131406606508239) (lf 1022431474957811738) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175194319) (lf 7231817313704694988822) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 3825639461) (lf 8855274924974350483510) (lf 3825639461) (lf 3825639461)) (node (lf 48934106488855) (lf 114361960783952) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 999887088541499418) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 131950321729620) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389091381) (lf 981897974504915022) (lf 8389091381) (lf 8389091381)) (node (lf 68725987057749) (lf 972881982512627724) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178761) (lf 8117459193125526880288) (lf 3178761) (lf 3178761))) (node (node (lf 2214813711) (lf 119858847760436) (lf 2214813711) (lf 2214813711)) (node (lf 7047159881) (lf 1022425976460066828) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 8117450176030667472910) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408207) (lf 1044957171152650288) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1220741) (lf 12483338298) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1022431475360464928) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194345) (lf 999887088273063958) (lf 16175194345) (lf 16175194345))) (node (node (lf 113811198713999) (lf 1135007170581987382) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 9371981917422762115126) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1022431477910601798) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 7969876230037792391194) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797335) (lf 1026940570868416602) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 119853210615892) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790286) (lf 5903633721598635327502) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195157) (lf 6789194542823244169252) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 131953610063926) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1022418280012775438) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 7674521155976508391444) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 936856487383924804) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598033) (lf 15301640199) (lf 598033) (lf 598033)) (node (lf 7010555477762724118670) (lf 9298194936729743179822) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178595473) (lf 1022438072698765348) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 8560117995003019984918) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 112159112200268) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 1135009369000935482) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384969) (lf 5460875833932270125068) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 855775199403229216) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 1080989262411497479) (lf 12416458905) (lf 12416458905)) (node (lf 1026932878448541828) (lf 9372026971011221946454) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 7674539167076483022862) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 8117396146029278461990) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 1022418280415428628) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859787) (lf 8117288049742616723476) (lf 1859787) (lf 1859787)) (node (lf 3424613) (lf 7969930296323065118788) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 17046683732) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 1022435872735952918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 972881983049498644) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1080959575597105159) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 1080962874132299828) (lf 3959873587) (lf 3959873587)) (node (lf 51132995624981) (lf 1022435874480783408) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566565) (lf 8560262110191096102934) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 1080977169327194190) (lf 14161191059) (lf 14161191059)) (node (lf 3959840795) (lf 1080976068271833164) (lf 3959840795) (lf 3959840795)) (node (lf 9224371956933029675162) (lf 7674566187574735667212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204310257855) (lf 882809991307231264) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14832328845) (lf 119858445107246) (lf 14832328845) (lf 14832328845)) (node (lf 8486466157489772093574) (lf 1022398488668962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805324288167) (lf 8117360104038119899150) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 990896383438061616) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 17046683744) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 1044959918455324698) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 999883789738131478) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 837769595174993974) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 8855364996966898057270) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 138003206357080) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 855780696558796826) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659603) (lf 138547525812308) (lf 5838659603) (lf 5838659603)) (node (lf 140200551866543) (lf 9298122896727891165262) (lf 140200551866543) (lf 140200551866543)) (node (lf 139103053766861) (lf 8560172032700990390284) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 8117504229121800667168) (lf 3293449) (lf 3293449))) (node (node (lf 157232310468622) (lf 131953475846196) (lf 157232310468622) (lf 157232310468622)) (node (lf 15638012103) (lf 1022438071088152588) (lf 15638012103) (lf 15638012103)) (node (lf 16175145191) (lf 999907978457432078) (lf 16175145191) (lf 16175145191)) (node (lf 3244369) (lf 1044939579503476792) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 13691314252) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 8855355985369596788782) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192781) (lf 1130524463487221792) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177961) (lf 999889287296352278) (lf 16175177961) (lf 16175177961))) (node (node (lf 7600842263877932630150) (lf 927843786745823290) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633159703) (lf 918836584202731578) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 1022435876628267088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007273) (lf 999920073890824218) (lf 2007273) (lf 2007273))) (node (node (lf 3825410069) (lf 1135026961791287386) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 131948912312404) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 855766402102116366) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326229) (lf 999895885305741348) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 113262180548666) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698537163) (lf 1022431474152505358) (lf 14698537163) (lf 14698537163)) (node (lf 811083) (lf 5903651739295679725588) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 122059079794758) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187975) (lf 16107217008) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715618958) (lf 7600878312461798129716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 1022418281623388198) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 990896381693231126) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 981896878013235276) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 9298122885732774887482) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765696388745191374922) (lf 6051198665889813790732) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2072701) (lf 8560036935707285307424) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1144039658738401380) (lf 1269787) (lf 1269787)) (node (lf 56630687883331) (lf 1080983764853325914) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 6125039686479826386958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 972881984257458214) (lf 3309863) (lf 3309863))) (node (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 1022425976996937748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 7231862348601457147924) (lf 1663147) (lf 1663147)) (node (lf 3408231) (lf 999917877686108228) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 131955757547606) (lf 3288670245) (lf 3288670245)) (node (lf 12322920481182758551622) (lf 1044959918186889238) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584210991) (lf 999907978860085268) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 819754097288069172) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1080962874132398132) (lf 12148170899) (lf 12148170899)) (node (lf 51132995510293) (lf 124807321944120) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 6125039693076896153626) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013756563) (lf 117656804573268) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 9298140910026889052236) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (node (lf 2072817) (lf 990896382364319776) (lf 2072817) (lf 2072817))) (node (node (lf 14832279693) (lf 138550143057966) (lf 14832279693) (lf 14832279693)) (node (lf 5436416071) (lf 1022405085738827788) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394278) (lf 999900281875922958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 8117450194722365145136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 113258757996549) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (node (lf 131406606491791) (lf 1022413883174158368) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974385) (lf 6493974572352735019030) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 927841587856785462) (lf 13758505101) (lf 13758505101)) (node (lf 134702591025317) (lf 8486466144289054965814) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 127558584090728) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 8560081968405024210970) (lf 2023655) (lf 2023655))) (node (node (lf 118209782145171) (lf 117656804655190) (lf 118209782145171) (lf 118209782145171)) (node (lf 139650796044470) (lf 9298185947122674466894) (lf 139650796044470) (lf 139650796044470)) (node (lf 138553297944780) (lf 5534689832924518449166) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244301) (lf 999917875270189088) (lf 3244301) (lf 3244301))) (node (node (lf 6509830169) (lf 112162400469046) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 1044959917515800588) (lf 14564335817) (lf 14564335817)) (node (lf 15638241481) (lf 999920073085517838) (lf 15638241481) (lf 15638241481)) (node (lf 3424597) (lf 999907981276004408) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1171591) (lf 1106004) (lf 1171591) (lf 1171591)) (node (lf 131404458762415) (lf 1135002771931168814) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553310987325458780586000) (lf 1022408385884373028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175145169) (lf 6789194535126662774806) (lf 16175145169) (lf 16175145169))) (node (node (lf 1140973581) (lf 963872583764852794) (lf 1140973581) (lf 1140973581)) (node (lf 101717107957927) (lf 9371864826031473524794) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1044959922079203408) (lf 1777753) (lf 1777753)) (node (lf 1908921) (lf 855774099891585056) (lf 1908921) (lf 1908921))) (node (node (lf 5973155865) (lf 126452897726560) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 1144046255204073556) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 7969669057857863204878) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244315) (lf 972881984123240484) (lf 3244315) (lf 3244315))) (node (node (lf 99517145063587) (lf 12483035194) (lf 99517145063587) (lf 99517145063587)) (node (lf 8043708269824413548682) (lf 1044959917650018318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941731) (lf 6125039689778361270292) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 1044949475510779984) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187973) (lf 16912523388) (lf 1187973) (lf 1187973)) (node (lf 11216124826914795094032) (lf 7600977391653600460852) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080978823225868432) (lf 1022424878693253158) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056439) (lf 7969876227838769135638) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 1080976068271767559) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1080966172667281466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388194831515674) (lf 7969660049559096819724) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548161054703836) (lf 7305703374689027883040) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111123) (lf 1144040758250029158) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821732469624815622) (lf 9372026973210245202010) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 7231844330904412749838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 999907980068044838) (lf 3522863) (lf 3522863))) (node (node (lf 88859811120685952352403462) (lf 117661569302606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 138003608666132) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389533805) (lf 6789194534027151147028) (lf 8389533805) (lf 8389533805)) (node (lf 3228009) (lf 999913479773749318) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 125358956118106) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 1022413882771505178) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 6051225692985136201750) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 98965106884660) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 9371972909123995729972) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 138003608961080) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007221) (lf 7231844337501482516506) (lf 2007221) (lf 2007221))) (node (node (lf 10182836929063844724740) (lf 125353251864660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 1135019264605683788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294605) (lf 7231952416195958210572) (lf 51133398294605) (lf 51133398294605)) (node (lf 3416479) (lf 7969876233336327274528) (lf 3416479) (lf 3416479))) (node (node (lf 120957017735308) (lf 112162266251316) (lf 120957017735308) (lf 120957017735308)) (node (lf 5973286981) (lf 1022413881831981068) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 990896381156360206) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 999913478297354288) (lf 3375437) (lf 3375437)))) (node (node (node (lf 172037) (lf 12080685108) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 138554572243056) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 124807321747488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992432) (lf 7305631311597431685142) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301739535) (lf 981884783385329718) (lf 5301739535) (lf 5301739535)) (node (lf 1098979476296319124) (lf 1144014369366736950) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631495) (lf 1022435875822960708) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114783959) (lf 972881983452151834) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870386017198214) (lf 1135024762768031830) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 466977) (lf 981902372551442516) (lf 466977) (lf 466977)) (node (lf 140202699579599) (lf 7674512145478718750734) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 1044957170078908448) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (node (lf 5302231115) (lf 1022405085873045518) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 5903633724897170210836) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424599) (lf 8117540271112959230008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 204807) (lf 14630838362) (lf 204807) (lf 204807)) (node (lf 105015105904783) (lf 1080959575597514798) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858317001) (lf 1022424878559035428) (lf 114912858317001) (lf 114912858317001)) (node (lf 8892402629997261095088) (lf 999895884366217238) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214731789) (lf 1080966174210916410) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 8855364999165921312826) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 1044959922616074328) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 999889287967440928) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 138547525812320) (lf 14563877015) (lf 14563877015)) (node (lf 125907840344261) (lf 8486529212276024311894) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 6789095451536813932558) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 6789194543922755797030) (lf 3522847) (lf 3522847))) (node (node (lf 1026913085091496068) (lf 138550948364346) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140365) (lf 1130491477332590612) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 7231844334202947633172) (lf 1958115) (lf 1958115)) (node (lf 3473761) (lf 122060556189788) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1253521) (lf 17046741118) (lf 1253521) (lf 1253521)) (node (lf 131953275027624) (lf 9298077846437966217268) (lf 131953275027624) (lf 131953275027624)) (node (lf 6107619411) (lf 1022438072832983078) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7674737329858134196246) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 1144026464598868044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107974297) (lf 9298239979323086733370) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733439179) (lf 999881590043754508) (lf 121510733439179) (lf 121510733439179)) (node (lf 210015244730486) (lf 8560081971703559094304) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 120409073868947) (lf 1144052852877934716) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007486189767) (lf 1135033558256894048) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003056068993060733092) (lf 999887087736193038) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 855785096081768496) (lf 3424567) (lf 3424567))) (node (node (lf 127005875298467) (lf 131955220676686) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306960629957) (lf 1022407285433204758) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 999895884231999508) (lf 8389501005) (lf 8389501005)) (node (lf 3457387) (lf 999917878491414608) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1044957173837004888) (lf 90119)) (node (lf 8486322024707362447494) (lf 15301640276) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8117504253868195217548) (lf 1022425977131155478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 882809990501924884) (lf 15906676941) (lf 15906676941))) (node (node (lf 1646761) (lf 1035923580867362862) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 9298086853637220974644) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 999913476552523798) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 1026933973798649934) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 963882476215369804) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 6789122472035066576908) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114718431) (lf 8117396142730743578656) (lf 17114718431) (lf 17114718431))) (node (node (lf 14832378011) (lf 113261375242286) (lf 14832378011) (lf 14832378011)) (node (lf 7896134315035445444742) (lf 9372081021903331885156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798886) (lf 999890386271125518) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 882809992380973104) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 15435874400) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945487) (lf 1022435873004388378) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194287) (lf 7305604289999667413014) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 1035926879402246196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825639445) (lf 9297996782744185028662) (lf 3825639445) (lf 3825639445)) (node (lf 12618104419557713788998) (lf 124808529952848) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 8560009910810986151962) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 131948912214023) (lf 1237015) (lf 1237015)) (node (lf 1024053) (lf 1080977167783460942) (lf 1024053) (lf 1024053)) (node (lf 68725987057741) (lf 122058542514188) (lf 68725987057741) (lf 68725987057741)) (node (lf 3211529) (lf 999907979665391648) (lf 3211529) (lf 3211529))) (node (node (lf 2214780943) (lf 12080382004) (lf 2214780943) (lf 2214780943)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 999906878945787918) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457359) (lf 936853188446388280) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9297996778346138517550) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434573) (lf 1022435873407041568) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 8560009908611962896406) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113811198697611) (lf 1144014369970962486) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339772796967) (lf 9298239977124063477814) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 1022435875957178438) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023657) (lf 8117450182627737239578) (lf 2023657) (lf 2023657))) (node (node (lf 3825410071) (lf 1035947770123173978) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 1035947767908483156) (lf 13356277955) (lf 13356277955)) (node (lf 139652943757518) (lf 6124994650483552600078) (lf 139652943757518) (lf 139652943757518)) (node (lf 3227925) (lf 855780697229885476) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 1022424877082640398) (lf 14698520779) (lf 14698520779)) (node (lf 1007727) (lf 7969669061156398088212) (lf 1007727) (lf 1007727)) (node (lf 3359067) (lf 972885284402954308) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598041) (lf 15301927012) (lf 598041) (lf 598041)) (node (lf 8781505959783715651750) (lf 9298239972726016966702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 1044959919126413348) (lf 132505178579145) (lf 132505178579145)) (node (lf 679987) (lf 882809990636142614) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 112159246417996) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1144016568389894202) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 5903597691702104670220) (lf 14564384921) (lf 14564384921)) (node (lf 2089211) (lf 7674593220167616217120) (lf 2089211) (lf 2089211))) (node (node (lf 14563942553) (lf 1080989263955099748) (lf 14563942553) (lf 14563942553)) (node (lf 1026932878649892996) (lf 9372081014206750490710) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876069) (lf 8117261024846317568014) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 999900283486535718) (lf 3309861) (lf 3309861))) (node (node (lf 56628003282983) (lf 119860458373196) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 124807321649172) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 999887088138846228) (lf 1859755) (lf 1859755)) (node (lf 3457381) (lf 8117504248913009967172) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 119861129461846) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 1022438071759241238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 990896381559013396) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 1080959577141149742) (lf 1812045835) (lf 1812045835)) (node (lf 12282405043) (lf 1135006070466052148) (lf 12282405043) (lf 12282405043)) (node (lf 51133264076869) (lf 1022438073504071728) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 999920073622388758) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403111059) (lf 1135020364721520718) (lf 10403111059) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 1135019264605585484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029609626) (lf 7969714092754625363980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9408965512754617893054) (lf 891817190561988640) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805747853) (lf 11677728814) (lf 10805747853) (lf 10805747853)) (node (lf 8486466157489704943750) (lf 1130484879725854732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 999895883829346318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 122058542809136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 126459138850916) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 1022407286104293408) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 8559982887014198624278) (lf 17114718415) (lf 17114718415))) (node (node (lf 1207006482449645572) (lf 918834388467810358) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101716973740181) (lf 9298086854736732602422) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 124809335259228) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 7231916395095520575514) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 139647037456468) (lf 5838921751) (lf 5838921751)) (node (lf 140200551833775) (lf 9298140911126400680014) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 999913475881435148) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 999913477223612448) (lf 3326217) (lf 3326217))) (node (node (lf 157232310435854) (lf 138550545711156) (lf 157232310435854) (lf 157232310435854)) (node (lf 14027399365) (lf 1130524462145044492) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 8117504219226196017166) (lf 15638257865) (lf 15638257865)) (node (lf 3342673) (lf 7674728341350577111096) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 13825515598) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 8855364992568851546158) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395921) (lf 124809469231136) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856721) (lf 855775198732140566) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927837190414786694) (lf 927843786880041018) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512781245968695334) (lf 918836585008037946) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 9076770979996205891734) (lf 1022438075651555408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007257) (lf 1044957169676255258) (lf 2007257) (lf 2007257))) (node (node (lf 5972893717) (lf 1135026961925505114) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 138546787385428) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 7231799294908138962958) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 7674674287159932289060) (lf 3162391) (lf 3162391))) (node (node (lf 10773132748219717271556) (lf 12482936890) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197963) (lf 1022435872199081998) (lf 13893197963) (lf 13893197963)) (node (lf 614443) (lf 6051225691885624573972) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 972891881472720976) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253511) (lf 16107044871) (lf 1253511) (lf 1253511)) (node (lf 8781505959233624260750) (lf 819754093865517108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855378520966094717072) (lf 1130504672680280102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 122058542596118) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 112159246516300) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 981886979791339578) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 855765302456254476) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020088513050675347548) (lf 6789194540624220913696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107389979) (lf 1080990363466727526) (lf 6107389979) (lf 6107389979)) (node (lf 56630687948871) (lf 1135026961187078234) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 6493974567954688507918) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326247) (lf 990896382766972966) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 131955086458956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 1022431474555158548) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 7674584206371291693076) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3424615) (lf 8560262135479863541828) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 138552827412566) (lf 3825541157) (lf 3825541157)) (node (lf 12322920481182758551566) (lf 1022405086678351898) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735143) (lf 999913476418306068) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 918833288956182580) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1135006070466150452) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 1022424879901212728) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 6493974574551758274586) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 119855693643860) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1026932871938179148) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555817045) (lf 7674638245168773726220) (lf 53332555817045) (lf 53332555817045)) (node (lf 17047716080) (lf 122058542678048) (lf 17047716080) (lf 17047716080))) (node (node (lf 87971266199692) (lf 139649654702126) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286983) (lf 1130491476795719692) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 882809990099271694) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227975) (lf 999906881227489328) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 138547525812229) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 131956831289446) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1130500274231050272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 6789122477532624715798) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918813498284261508) (lf 100064618512438) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 9298122883533751631926) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 138004280098920) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023639) (lf 999900282681229338) (lf 2023639) (lf 2023639))) (node (node (lf 819738705199775878) (lf 1035945571099918422) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650796044462) (lf 9298194954321929224270) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245099727) (lf 5682263785514463297550) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260685) (lf 8560262115688654241824) (lf 3260685) (lf 3260685))) (node (node (lf 6509830161) (lf 113261912113206) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 1022398488803180558) (lf 15638077641) (lf 15638077641)) (node (lf 15638241449) (lf 8560280120191559106574) (lf 15638241449) (lf 15638241449)) (node (lf 3490133) (lf 7969930289725995352120) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 14362386518) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 8855401021365870575662) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901283135817486237712) (lf 1022413883442593828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175145137) (lf 855780696290361366) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731791) (lf 102263507648570) (lf 2214731791) (lf 2214731791)) (node (lf 101717107957911) (lf 7896134307331279798330) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1022438076188426328) (lf 53332287348821) (lf 53332287348821)) (node (lf 1777849) (lf 7674584212968361459744) (lf 1777849) (lf 1777849))) (node (node (lf 10268893333) (lf 131950321729632) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 1144052852273938516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401054597152) (lf 8117243010447808053262) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359007) (lf 990896382632755236) (lf 3359007) (lf 3359007))) (node (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1022399588717477908) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 6493974571253223391252) (lf 2056429) (lf 2056429)) (node (lf 3375457) (lf 990910678028746840) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253509) (lf 16912449543) (lf 1253509) (lf 1253509)) (node (lf 132503030849705) (lf 918833285667848244) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8117450180428713984022) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1080976069815566412) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 1135009369001033786) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 999880490532110348) (lf 122610379350227) (lf 122610379350227)) (node (lf 2089087) (lf 7674638256163890004000) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1135039056419192944) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848774) (lf 1135032458745249888) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705543946405) (lf 7305631307199385174030) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211569) (lf 8117504232420335550502) (lf 3211569) (lf 3211569))) (node (node (lf 100616656707747) (lf 119860592590926) (lf 100616656707747) (lf 100616656707747)) (node (lf 130306960662733) (lf 1044959918052671508) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194637) (lf 855780696156143636) (lf 7584194637) (lf 7584194637)) (node (lf 3309929) (lf 999917877820325958) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 131956025983066) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945543) (lf 124807321698330) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 6493947550754970746902) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 98964972765236) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 9372026952319524274228) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726246480931749908) (lf 1044959920468590648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549861) (lf 7305631313796454940698) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182981044251920580612) (lf 125353386082388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 1144026463994642508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 7674674273965792755724) (lf 68725718605909) (lf 68725718605909)) (node (lf 3514795) (lf 8117450185926272122912) (lf 3514795) (lf 3514795))) (node (node (lf 120956615032972) (lf 113261777895476) (lf 120956615032972) (lf 120956615032972)) (node (lf 7047028805) (lf 1022418279878557708) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 122058542530574) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457357) (lf 8117540266714912718896) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 12080701492) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 139654083887216) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125265038) (lf 138001461280800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510795824) (lf 7674566193072293806102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3154239499) (lf 100064618610742) (lf 3154239499) (lf 3154239499)) (node (lf 9002839869819446395028) (lf 8486529194683838267446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1022438074846249028) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783927) (lf 990896381961666586) (lf 17114783927) (lf 17114783927))) (node (node (lf 963870385950048390) (lf 1135024762902249558) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 401441) (lf 1026938369496236116) (lf 401441) (lf 401441)) (node (lf 1144036915530088654) (lf 8117234003248553295886) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3211535) (lf 6494001601647080685604) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 12214599734) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1022407284896333838) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 6051207677487115059220) (lf 909421) (lf 909421)) (node (lf 3490135) (lf 999917876880801848) (lf 3490135) (lf 3490135)))) (node (node (node (lf 139269) (lf 1089632) (lf 139269) (lf 139269)) (node (lf 105015105872015) (lf 1135002771931267118) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595533) (lf 1022425978070679588) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 855785094336938006) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 1135009369605242938) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 9298086856935755857978) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691760790363645214744) (lf 124809469722716) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 8560027928508030550048) (lf 1040507) (lf 1040507))) (node (node (lf 10805780629) (lf 139647037456480) (lf 10805780629) (lf 10805780629)) (node (lf 918844288368394372) (lf 9298185951520720978006) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876195) (lf 855768601125404686) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 8117360117232259432486) (lf 3178789) (lf 3178789))) (node (node (lf 8412526037914533249156) (lf 139650460008506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59929625468997) (lf 1022407285298987028) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056431) (lf 7305631310497920057364) (lf 2056431) (lf 2056431)) (node (lf 3490145) (lf 1044956072580546652) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384593) (lf 17046683655) (lf 1384593) (lf 1384593)) (node (lf 1080961229026295952) (lf 9371864822732938641460) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107586579) (lf 1044959919260631078) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 7969885235038023893014) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 113258758045774) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 9372026955618059157562) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439131) (lf 855768600991186956) (lf 121510733439131) (lf 121510733439131)) (node (lf 210015244730478) (lf 855785095008026656) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 120409073868939) (lf 98967723868206) (lf 120409073868939) (lf 120409073868939)) (node (lf 118211393151171) (lf 1144040757645852768) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 8560009904213916385294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178809) (lf 7674674293757002055728) (lf 3178809) (lf 3178809))) (node (node (lf 127005875364007) (lf 138552290541646) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 1022408384944848918) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 7231952420594004721684) (lf 16175177957) (lf 16175177957)) (node (lf 3285391) (lf 8560262142076933308496) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 16107044948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1022431474689376278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 891817189756682260) (lf 16980484301) (lf 16980484301))) (node (node (lf 7379454317793767374980) (lf 1080959575597105157) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 981883680853753908) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 1022425978875985968) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8560226081394077073430) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 1035941173053407310) (lf 10403094675) (lf 10403094675)) (node (lf 833265998702641304) (lf 981896874993287244) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 120410684874907) (lf 855771899526119436) (lf 120410684874907) (lf 120410684874907)) (node (lf 17114718399) (lf 999900283083882528) (lf 17114718399) (lf 17114718399))) (node (node (lf 10403094669) (lf 11677630510) (lf 10403094669) (lf 10403094669)) (node (lf 8486430125394151096454) (lf 9372081028500401651824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 855780695753490446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 936853187909517360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 16107044960) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 1022438072027676698) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 7674539171474529533974) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1135006071204577332) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 918834385179476022) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 138002669486160) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 6493992588950267789338) (lf 8523800663) (lf 8523800663))) (node (node (lf 3691192343) (lf 131950455947348) (lf 3691192343) (lf 3691192343)) (node (lf 105015911309487) (lf 1135020364117213262) (lf 105015911309487) (lf 105015911309487)) (node (lf 68725718556749) (lf 7674728317161321299980) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227913) (lf 8560181050895361425440) (lf 3227913) (lf 3227913))) (node (node (lf 1812127759) (lf 125356405981236) (lf 1812127759) (lf 1812127759)) (node (lf 14027399367) (lf 1022435872064864268) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 7674737325460087685134) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539279) (lf 972881985465417784) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1613957) (lf 13691297868) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013457934) (lf 9371783754641110941742) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 44535523155985) (lf 1130522264463933472) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194321) (lf 7674584207470803320854) (lf 16175194321) (lf 16175194321))) (node (node (lf 783705509597364358) (lf 918836587491065914) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 9372026953419035902006) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 124809469542470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023641) (lf 999913476820959258) (lf 2023641) (lf 2023641))) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 1135026961187029076) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 6493929531958414721038) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 7674638258362913259556) (lf 3277077) (lf 3277077))) (node (node (lf 8338730055520019054755) (lf 139650191573046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 999881590580625428) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 990899682912469060) (lf 3391835) (lf 3391835)))) (node (node (node (lf 598057) (lf 15435874309) (lf 598057) (lf 598057)) (node (lf 8781442908838841073806) (lf 9372080992216517935150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178579089) (lf 1022413883576811558) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 936853186164686870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 963882479503720524) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322647) (lf 963872581281824826) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311374549144) (lf 7674485122781442850828) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056411) (lf 8117315077937450762272) (lf 2056411) (lf 2056411))) (node (node (lf 14564139161) (lf 1135032459349426276) (lf 14564139161) (lf 14564139161)) (node (lf 1630279) (lf 1026940568519573594) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 999883789201260558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 8560118003799113007142) (lf 3162407) (lf 3162407))) (node (node (lf 56628003266595) (lf 13690994764) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 138001461182484) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 8560009907512451268628) (lf 2056395) (lf 2056395)) (node (lf 3506533) (lf 999913479639531588) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 14362083414) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 124809469149206) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 122058542579732) (lf 8523751535) (lf 8523751535))) (node (node (lf 2885787659) (lf 1144009971924451374) (lf 2885787659) (lf 2885787659)) (node (lf 12550840499) (lf 1144013269855010868) (lf 12550840499) (lf 12550840499)) (node (lf 51133264076821) (lf 124809469362224) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 1044957169407819798) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1135020364855738446) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 8855401037858544992332) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224362949183415074970) (lf 8117288045344570212364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089213) (lf 936853186835775520) (lf 2089213) (lf 2089213))) (node (node (lf 14832378005) (lf 125356003328046) (lf 14832378005) (lf 14832378005)) (node (lf 1646665) (lf 1022399588180606988) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 855785093800067086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342661) (lf 1044939578966605872) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 131956697071716) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 1022408385615937568) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718383) (lf 6051252714582900473878) (lf 17114718383) (lf 17114718383))) (node (node (lf 1207006482650996740) (lf 918834388602028086) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 99517816152213) (lf 1080963973643927606) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 15235530942) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 8117360110635189665818) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 981902375437156438) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015844192430) (lf 1135020364117311566) (lf 105015844192430) (lf 105015844192430)) (node (lf 16980353243) (lf 999917873928011788) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 8560226086891635212320) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 124809469067276) (lf 14564270277) (lf 14564270277)) (node (lf 15638257833) (lf 999913476015652878) (lf 15638257833) (lf 15638257833)) (node (lf 3375445) (lf 7969876246530466807864) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 13825531982) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 9298086850338686091310) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 138003608764448) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177937) (lf 7305658333195195957270) (lf 16175177937) (lf 16175177937))) (node (node (lf 927837190347636870) (lf 102263507550266) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512781245968695318) (lf 8855355991966666555450) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061472918) (lf 124809469624400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007225) (lf 6493992592248802672672) (lf 2007225) (lf 2007225))) (node (node (lf 3825475609) (lf 1144034161180262490) (lf 3825475609) (lf 3825475609)) (node (lf 14161633475) (lf 1135033558256894036) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401323098192) (lf 7305586271203111387150) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211543) (lf 8117396144929766834212) (lf 3211543) (lf 3211543))) (node (node (lf 10773348921001831055364) (lf 117660227125306) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504387) (lf 1022438071222370318) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133264657432618) (lf 855768601528057876) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 990906279982235728) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384583) (lf 16107233392) (lf 1384583) (lf 1384583)) (node (lf 1450033) (lf 8043618184630142189620) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 124807321796646) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007251) (lf 1044939577221775382) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 1035940073541779532) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 9298140900131284402234) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765696388745191309338) (lf 7231790286609372577804) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980549869) (lf 855780696961450016) (lf 16980549869) (lf 16980549869))) (node (node (lf 10404369013426299748362) (lf 1135033558995271782) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98530627489893313900199942) (lf 1144034160576036954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 6789122473134578204686) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 122058542727206) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 138552156323916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510062301381) (lf 1022435872601735188) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8117306064141126238228) (lf 1941613) (lf 1941613)) (node (lf 3457383) (lf 999920076709396548) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 139652339056726) (lf 7046766629) (lf 7046766629)) (node (lf 114912858300615) (lf 1022407285701640218) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 999917874464882708) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 918833289090400308) (lf 11476770955) (lf 11476770955)) (node (lf 12282388643) (lf 1144013269855109172) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 1022431476971077688) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072821) (lf 6789122479731647971354) (lf 2072821) (lf 2072821))) (node (node (lf 7748434236364146507923) (lf 119855827861588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1035940071327137868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817037) (lf 8117360102938608271372) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 1044939577892864032) (lf 3162371) (lf 3162371))) (node (node (lf 990879889287708812) (lf 100067638165556) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7047028807) (lf 1022407284762116108) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 936853185627815950) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293511) (lf 999907980739133488) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 11678031918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 138553901154406) (lf 11745452195) (lf 11745452195)) (node (lf 8191291231262545068174) (lf 1022418281220735008) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129454063665) (lf 855771900197208086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 963870384741597238) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 9298140897932261146678) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 1022425980218163268) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023607) (lf 882809990904578074) (lf 2023607) (lf 2023607))) (node (node (lf 963853893275631750) (lf 1080981567239487574) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796011694) (lf 9298239990318203011150) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699612375) (lf 5903624714399380570126) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293453) (lf 999920074293477408) (lf 3293453) (lf 3293453))) (node (node (lf 10805772432) (lf 12214501430) (lf 10805772432) (lf 10805772432)) (node (lf 15638143177) (lf 1022399588314824718) (lf 15638143177) (lf 15638143177)) (node (lf 16175145161) (lf 1044957168870948878) (lf 16175145161) (lf 16175145161)) (node (lf 3359063) (lf 8117504242315940200504) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 105015105904807) (lf 9298122879135705120814) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461298454544) (lf 1022418281489170468) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789224625) (lf 7674638250666331865110) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473615) (lf 102263641866298) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 8043708259921224646714) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 124809469689944) (lf 53332287332425) (lf 53332287332425)) (node (lf 15638143161) (lf 7969732118148251156512) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805780631) (lf 131950455947360) (lf 10805780631) (lf 10805780631)) (node (lf 97926090784102505085681668) (lf 9298140915524447191126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944727638820388896) (lf 999881590177972238) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408159) (lf 122058542710820) (lf 3408159) (lf 3408159))) (node (node (lf 125906229469349) (lf 126456320278586) (lf 125906229469349) (lf 125906229469349)) (node (lf 51132727140421) (lf 1022401787740766228) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 6789122476433113088020) (lf 1941707) (lf 1941707)) (node (lf 3408225) (lf 122060287754328) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384581) (lf 16912539772) (lf 1384581) (lf 1384581)) (node (lf 132503030849681) (lf 918833286473154612) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1022431475763118118) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 999906879482658838) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1135019265209892940) (lf 14027071633) (lf 14027071633)) (node (lf 3825655861) (lf 1144016568389992506) (lf 3825655861) (lf 3825655861)) (node (lf 122610379350219) (lf 855766401967898636) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884832141422) (lf 8117360113933724549152) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14698111115) (lf 1135039056553410672) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986883) (lf 1144039658134208608) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074085041039229124) (lf 7674566188674247294990) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 999913477626265638) (lf 3309873) (lf 3309873))) (node (node (lf 100617059360931) (lf 13825212494) (lf 100617059360931) (lf 100617059360931)) (node (lf 121510062301325) (lf 1022401787874983958) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 7674638249566820237332) (lf 8389501029) (lf 8389501029)) (node (lf 3359083) (lf 999920076843614278) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 138553095848026) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967751) (lf 1022424877887946778) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 6789095455934860443670) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 98965106982964) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 9372080995515052818484) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400518164) (lf 124807724646468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549813) (lf 7674566195271317061658) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147925139) (lf 126452897726548) (lf 12147925139) (lf 12147925139)) (node (lf 483381) (lf 9298239989218691383372) (lf 483381) (lf 483381)) (node (lf 68725718605901) (lf 8117396131735627300876) (lf 68725718605901) (lf 68725718605901)) (node (lf 3547567) (lf 999906880153747488) (lf 3547567) (lf 3547567))) (node (node (lf 120957017686156) (lf 12080283700) (lf 120957017686156) (lf 120957017686156)) (node (lf 5973352521) (lf 124807321583628) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 1044939576684904462) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490125) (lf 999917876343930928) (lf 3490125) (lf 3490125)))) (node (node (node (lf 565253) (lf 12214902838) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 139654889193596) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1022424878290599968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 7969714098252183502870) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301985295) (lf 1035927978779656246) (lf 5301985295) (lf 5301985295)) (node (lf 1098977826827436180) (lf 9371972910223507357750) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 124809469526084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 122058542628890) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 3825606689) (lf 1080981565829988436) (lf 3825606689) (lf 3825606689)) (node (lf 122610177982670) (lf 999880490666328078) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244303) (lf 6789149506826970382372) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 125356540198966) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 1022408384407977998) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 6789077440436839301140) (lf 893003) (lf 893003)) (node (lf 3211609) (lf 999920075904090168) (lf 3211609) (lf 3211609)))) (node (node (node (lf 204817) (lf 1106016) (lf 204817) (lf 204817)) (node (lf 131403384938639) (lf 8855464071760653877294) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 1022431475628900388) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 7674674279463350894614) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 1135009369739460666) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 102261024522298) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 138003609256028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 6494001599448057430048) (lf 1007707) (lf 1007707))) (node (node (lf 12416393365) (lf 1035953267681312868) (lf 12416393365) (lf 12416393365)) (node (lf 8412634141899923931268) (lf 9298194958719975735382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 7231817309306648477710) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 999895885439959078) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682161262724) (lf 113263388508236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 1022408384810631188) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 7674566191972782178324) (lf 1958091) (lf 1958091)) (node (lf 3514795) (lf 127558248546408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 17046757502) (lf 1646737) (lf 1646737)) (node (lf 131953275027600) (lf 927840485727911988) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698602707) (lf 1022418282294476848) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 8117459187627968741398) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 1543675923) (lf 1543675923)) (node (lf 12416639145) (lf 9372080998813587701818) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 999883789067042828) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884832141422) (lf 7305739403486046912544) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 981886983751221386) (lf 100067235512366) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127007486173379) (lf 1135039055815114848) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892455) (lf 999889286759481358) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 8117396151526836600880) (lf 3277113) (lf 3277113))) (node (node (lf 6715398561535624495238) (lf 14362001492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130305886822541) (lf 1022413882503069718) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 7674674278363839266836) (lf 16980517101) (lf 16980517101)) (node (lf 3375473) (lf 999920077514702928) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 16912449620) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 972859989528608790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399366860) (lf 936853186030469140) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1138699) (lf 1080959577006932014) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 1026919677798547508) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 1022431476434206768) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 999917874599100438) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1080977169192976462) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 112156629172300) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 7231844329804901122060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114587327) (lf 8560118000500578123808) (lf 17114587327) (lf 17114587327))) (node (node (lf 14832328853) (lf 117659421818926) (lf 14832328853) (lf 14832328853)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 7674638246268285353998) (lf 131407277777095) (lf 131407277777095)) (node (lf 3350935) (lf 972881984928546864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 16912449632) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 138003608715290) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911055) (lf 8117261029244364079126) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 1144013270459334708) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3557072917) (lf 8412634131997808754742) (lf 3557072917) (lf 3557072917)) (node (lf 122610110882003) (lf 124809066823768) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7969732114849716273178) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838675991) (lf 138547391594580) (lf 5838675991) (lf 5838675991)) (node (lf 140200551866551) (lf 8855401038958056620110) (lf 140200551866551) (lf 140200551866551)) (node (lf 12839492374438441861196) (lf 999906878811570188) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3260681) (lf 7969930276531855818784) (lf 3260681) (lf 3260681))) (node (node (lf 157232310468630) (lf 126455917625396) (lf 157232310468630) (lf 157232310468630)) (node (lf 14564270279) (lf 1130522263121756172) (lf 14564270279) (lf 14564270279)) (node (lf 15638257893) (lf 8117459183229922230286) (lf 15638257893) (lf 15638257893)) (node (lf 3211601) (lf 122058542874680) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 13690830855) (lf 1105927) (lf 1105927)) (node (lf 105015240155307) (lf 918829987132964910) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 1022438072430329888) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 7969732112650693017622) (lf 16175194289) (lf 16175194289))) (node (node (lf 927820697673220230) (lf 918836587625283642) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 30239992635415) (lf 7600977394952135344186) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 1044959921408114758) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023609) (lf 999917874867535898) (lf 2023609) (lf 2023609))) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 14161584323) (lf 126450683084884) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 6789077437138304417806) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293461) (lf 8117360116132747804708) (lf 3293461) (lf 3293461))) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 936826794463068174) (lf 13893198019) (lf 13893198019)) (node (lf 909355) (lf 8559964871516177481748) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 122058945577028) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014184452) (lf 15436128358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959783715651726) (lf 7527091336166825705524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080978823360118984) (lf 1130500274633703462) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2023669) (lf 972881983183716374) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 981896877879017548) (lf 10805715087) (lf 10805715087)) (node (lf 7010591510958326464662) (lf 8855401027962940342330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 999890387479085088) (lf 2056379) (lf 2056379))) (node (node (lf 7969822190145161576596) (lf 1135032459483644004) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 56630687899719) (lf 1035947767908532314) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 8559982882616152113166) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 936853187238428710) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 125358016593996) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 1022424877485293588) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056363) (lf 6493992585651732906004) (lf 2056363) (lf 2056363)) (node (lf 3359079) (lf 8560226106682844512324) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 125358687682646) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 138003608682518) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 7674728321559367811092) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812062219) (lf 819754097153851444) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 981883681256456244) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 1044959919931719728) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 6051252716781923729434) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161207443) (lf 1144027564110495822) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 981896875395989580) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956382669815962) (lf 999887087601975308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089201) (lf 972881983854805024) (lf 2089201) (lf 2089201))) (node (node (lf 14832377997) (lf 131953073193006) (lf 14832377997) (lf 14832377997)) (node (lf 4899528773) (lf 1022401787203895308) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 8117396132835138928654) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 138553766936676) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 1130494776672829472) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 6125039690877872898070) (lf 16040714415) (lf 16040714415))) (node (node (lf 13758472331) (lf 927841587722567734) (lf 13758472331) (lf 13758472331)) (node (lf 101716973625493) (lf 1135007169977679926) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 16846143678) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 999895884634652698) (lf 2089207) (lf 2089207))) (node (node (lf 118209782161559) (lf 981902375571374166) (lf 118209782161559) (lf 118209782161559)) (node (lf 1144019321196298414) (lf 8486529207877977800782) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16980353229) (lf 999920072951300108) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 8117540257918819696672) (lf 3195149) (lf 3195149))) (node (node (lf 794657) (lf 102266795671606) (lf 794657) (lf 794657)) (node (lf 15638012101) (lf 138003608600588) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 999917874062229518) (lf 16175145189) (lf 16175145189)) (node (lf 3391829) (lf 8117450199120411656248) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 1089620) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 1080959575597416494) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 1044959918857977888) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177905) (lf 999890386807996438) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187857) (lf 102263641767994) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9298077849736501100602) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 138003609157712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1908953) (lf 6789140497428692369440) (lf 1908953) (lf 1908953))) (node (node (lf 5972959257) (lf 125353386082400) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1135039055815114836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323098144) (lf 7674521152677973508110) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326231) (lf 936853187104210980) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414891845003001860) (lf 119859250413626) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504331) (lf 124809469083662) (lf 14698504331) (lf 14698504331)) (node (lf 1958125) (lf 6051252713483388846100) (lf 1958125) (lf 1958125)) (node (lf 3195229) (lf 122059750883408) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1646727) (lf 16912449541) (lf 1646727) (lf 1646727)) (node (lf 7583703087) (lf 8412553066105004310580) (lf 7583703087) (lf 7583703087)) (node (lf 1080978823360086160) (lf 138001461329958) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2007219) (lf 7674728322658879438870) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1080976069681348684) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1026922976333529146) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 7674512144379207122956) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16980549853) (lf 7231916398394055458848) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550627475) (lf 1144040758115811430) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 9298194960918998990938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 855771899660337166) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 1044939578295517222) (lf 3457327) (lf 3457327))) (node (node (lf 88859811120685952419553286) (lf 139651667968076) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130306155323589) (lf 1022438071625023508) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194661) (lf 8117315071340380995604) (lf 7584194661) (lf 7584194661)) (node (lf 3178857) (lf 8117504250012521594950) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 14630518874) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945547) (lf 1022408385213284378) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 999920073488171028) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624254603) (lf 98964972666932) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 9298185932829023305780) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 1022438074040942648) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007269) (lf 855771900465643546) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 9060483156) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1080976068271931468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725987057755) (lf 855785093665849356) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227907) (lf 7674728328156437577760) (lf 3227907) (lf 3227907))) (node (node (lf 120957017735316) (lf 102266661453876) (lf 120957017735316) (lf 120957017735316)) (node (lf 5436416069) (lf 1022408384273760268) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 972881982646845454) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342663) (lf 8117504237917893689392) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 11678048302) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 139653412798566) (lf 12550791339) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 1130504672277626912) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 7231844335302459260950) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154255887) (lf 981884783251111990) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319140) (lf 1135007169977778230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415255) (lf 1022431477776384068) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 936853186433122330) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 1080981567373705302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466993) (lf 9372026966613175435342) (lf 466993) (lf 466993)) (node (lf 140202699612367) (lf 855765302590472206) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326221) (lf 8560280130087163756576) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 117659958689846) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022401787338113038) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 5682272796012252938260) (lf 16175145129) (lf 16175145129)) (node (lf 3408215) (lf 999913478834225208) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1630343) (lf 14630821978) (lf 1630343) (lf 1630343)) (node (lf 96218744414351) (lf 9298140893534214635566) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 124807321780260) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16174948529) (lf 8117360108436166410262) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957263) (lf 1080966174076698682) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 927843784262795322) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 138003609223256) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 8117306070738196004896) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12416393367) (lf 138547391594592) (lf 12416393367) (lf 12416393367)) (node (lf 125907840311491) (lf 1135024762163822678) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 6493947546356924235790) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 999917875538624548) (lf 3490079) (lf 3490079))) (node (node (lf 810740302977712260) (lf 131953878499386) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 1022405086275698708) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 855771900062990356) (lf 1941675) (lf 1941675)) (node (lf 3440993) (lf 1044953873557291096) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646725) (lf 17046683653) (lf 1646725) (lf 1646725)) (node (lf 97318457376912) (lf 8855355988668131672116) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107603027) (lf 1022435873809694758) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 8560172038198548529174) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1135019265344110668) (lf 14027202705) (lf 14027202705)) (node (lf 11511025036863824265240) (lf 8855473085556978401338) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350171) (lf 7674521151578461880332) (lf 122610379350171) (lf 122610379350171)) (node (lf 1720444884832141422) (lf 999895885037305888) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14698373275) (lf 1144046255808168048) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 1080990361923141728) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 8117288046444081840142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408183) (lf 999920074696130598) (lf 3408183) (lf 3408183))) (node (node (lf 127005338427555) (lf 125358150811726) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1022405086409916438) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 8117360107336654782484) (lf 7315693645) (lf 7315693645)) (node (lf 3391851) (lf 1044957172629045318) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 139652607492186) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 1022425977399590938) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734831) (lf 855768601662275606) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 837769592691966006) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 138001998397510) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8117288053041151606810) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 131948912214021) (lf 12147957909) (lf 12147957909)) (node (lf 1024059) (lf 9372026965513663807564) (lf 1024059) (lf 1024059)) (node (lf 53332555767885) (lf 882809989965053964) (lf 53332555767885) (lf 53332555767885)) (node (lf 3383707) (lf 8560172043696106668064) (lf 3383707) (lf 3383707))) (node (node (lf 2214813719) (lf 117659824472116) (lf 2214813719) (lf 2214813719)) (node (lf 7047094345) (lf 1022424876948422668) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 7674728318260832927758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359055) (lf 999920075367219248) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1155205) (lf 12214919222) (lf 1155205) (lf 1155205)) (node (lf 837765199679471754) (lf 8855256906177794457646) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 1022425977802244128) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 8117288050842128351254) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81605370723237347941498886) (lf 1035927978913873974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098979476296204436) (lf 9298194941127789690934) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068487) (lf 1044959921273897028) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 1044939577490210842) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 119855827910746) (lf 1677910037) (lf 1677910037)) (node (lf 175925618933792) (lf 1135024762163740756) (lf 175925618933792) (lf 175925618933792)) (node (lf 139652943790294) (lf 5682272792713718054926) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178773) (lf 8560036937906308562980) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 126456051843126) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1022413881966198798) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 855766402504769556) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 1044957171689521208) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335889) (lf 15301910628) (lf 335889) (lf 335889)) (node (lf 131404458745999) (lf 8855473078959908634670) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595529) (lf 1022435873675477028) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 999900282412793878) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 927853682484691020) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 1080966172667183162) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210304249880) (lf 1044959922884509788) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007675) (lf 6789149504627947126816) (lf 1007675) (lf 1007675))) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 1026930679425286276) (lf 9298239994716249522262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859779) (lf 7305604285601620901902) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 8560081975002093977638) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682362613892) (lf 13690896460) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100344827939109294114947140) (lf 1022413882368851988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 7969714097152671875092) (lf 1958059) (lf 1958059)) (node (lf 3375461) (lf 999907982081310788) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384601) (lf 927837189810274350) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 8486430114392524308532) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 1130504673351368752) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 999907978994302998) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 981897977524863054) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 927853679062138956) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 6051252709085342334988) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783967) (lf 7674674284960909033504) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805797013) (lf 102266258800686) (lf 10805797013) (lf 10805797013)) (node (lf 127008023044291) (lf 1144046255204073568) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 7674593210272011567118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 999900284157624368) (lf 3359035) (lf 3359035))) (node (node (lf 8486285992611741450374) (lf 14630469716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960629901) (lf 1022418280549646358) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177933) (lf 7969822183543728963604) (lf 16175177933) (lf 16175177933)) (node (lf 3408241) (lf 1044957173300133968) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p31290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c94033445588aa44d689a8066a273019c89c81ca8fc31f84407881aa2ab092c0ff474b90221d2a8a0c1612281201e40c88070cc9454e20784a111f91c9e3938066a29f453c08d91518f7a1d064098740a29f0e6426f4b4b80ce029c5a0c72f0e452c4628b8b10961f2d042928b0e9623147428d8b0696172c445858b190a322d2a585c5130a2a2c2a588cb6b1622147c5a2514d859a20a43bcc80f0ef1452e3488809901e202433247bf901a1efa39cc8110e7145261988262a28f1b8c372853ea28b1e9c397c8130e5d450e0b1914181e6021289fc31f108544f607a808494df0c8c18f8a6ea277019c0e691398eba1c8a393c72702361fec3a25135a26a1c9289bc39d029e152c26f84570f7e44d640687a8a0cf1b8c833475f901a1d7a899c0eb010944c60b28084a25f188c133512da03e1a2c2de86eaa25711f41a58382a2530bc4174810b02ae04d2893c29b053243123c2c6dd051205ac81984eb0f0a1e2c3e651258dbe4062891c551209341243e15121a00a447e07981b48f73203c3dc511d8f161e123f6c8030fd9446e1c0858e9047205441288230de944663ea854ea22f11e427451158dbe05ac276511381ee11c404182808e3f1f0c0d7871f0fa61542888c6810bd5443e40c87d48e33205c38c87d521d11e7e412879ea21b03a4063510b8bc219fc28651098f8a42fa883c59b0c71441622d8436a2070efc2005101875e021284cc6e70ff20c6480b829905364322807d09900cd1fe637385e9047608f480745cd8ff2173286ec3c921b943fe3118262a1fb1b6435286f8a18f1b9c34182990536431c28750fb891a3f5287cc719102d43de221863aa1eb08dc2f550f3a18a17aa878c6e7046e0ca4316870b0cee0c6a877c6e7046e0ca431683130cee1c2a876c8250f8542fe36e84ed09d6171485f50478dce05ec1e7904721d51bee36d86faa1d71b9c11e817b063143a60d78550a1cf0e0480547db8c2e1bea3e2c6d91046209c38f8719102a1f14873471b8e361f6a873c4ed09d616f432e86eaa1cb02d40d450e3821604ea870c60d20a509f626984a484f309f403d8278899b02d421c44c7899a19d426350df8c32414a86ec6210bd5436e1e583c70069436636d86eb0ee21bda86bc3810d7a165c21e843304b603ac06246f78db61a8c30986f68b0b15642c250d58aba189c1c086bd0b2d434e111821d0aed43462ae856103fd1fd638f87f50b991f2e38d87ca8de31b9c37850cf8bf2147481bc6db219a1bac40a871f0f86208c81b50cd877a185c36d865b0cba1bd423684e8a19720643e250c9879e431e1e68034a18b0f141e08034a1871bd4236c46d0f894306050834d022600d23f5c7eb105142fe32f86f4a17b157c2b08034a1771a9437a479b90061e6a3ffc639102e20643ff50b9a0361ff285bc4770a3213a285ac60d0de942ce30185eaa163156c34d86010aed428611b82668ee34284411471d8e3a1dc23f5c80f0fd51fde3fb85cca15f172c20950ad82b204ca855c47509451bd636d86f4a1531f0c4128798a14f3bb4852ce53033e3aa2851c7c32143209440a476f90061dba84fc0cd019600a403c8134a13b07f43148200a137040c09050998ff61c9a84bc2970d0a043c175509586860e12849c043043a06ec0ed42bf85ae0c1215ac2b50cde0afa848c055043e092c0fe508f8212041c342508d851a0c4a845c1330d8204d2844c28b05d5402e35f900a895f19dc34184c4894f129c25786849e673ccc775821b1df13cce10b82191e0d3cb67968f33073e3c9a796c3a1073a3cb2843c04102ba0212842c55d0b1a17aa841c1bb03b1420634c82b8a0ff3c2c1ca8f14a0f741ec78f83971e59095612a831120fb070411f507b873e0e6c78b5009a01241e41c4838708360d0c200507987460e942005009884e402283bc627077e17aa83ac219042a3b32000c00d0002072a839c05504420212838c32d0c5a0cc2837c3c30bd512fe25f84b90d09416676f905b20b20844767506d874a106c237506b80ae0ea404250698e0e3bda833c6e7066141962ae86e30d6e1a12831c699057941860bf82bca0bf062c15e475d90261d7282dc21d20b541760b081b4a0b701540dd8200a0b33bec7758edf20af092c02a821f0405415600780030002019c1b687210f1f20443c750538db61a9c37e505180f21392827c47509a6128a826c62f0879408623e86e52042143c1e683848eff20943bf50278db60a24353830b204e1bda825d0310a99412641287d288db1c64413446788ce01f423650478d06143a806d00d0a1d41162208550a0870a3415e50418f8611dc1a9871f0f5a125281fc4d30a9940f62ad8574a0771b0434250398dca0f0c28650378db6185c1de86f50cbe13a281ac6e10c0a0f0c378866d0a191e2638e8788a06705ac1855031a0361f4a817c12b034d40b61ab8034a0571b9423e85330792141a814c6e508fa14cc1e4850ea04f209c3c0c8190f01409636d87c30f8a1c7c38c8815104e1bac2dd86f4a04705ac11984eb0cc60c2a810c3c908fa143a3fbc8190fed407e36e84770a3613a280ec34307461a5c1af501b904a208a80cc6a70df1405e28686830631405628f8494a0271b8437850118dc2181429486f0a01f1434806c483090a00d2805c55d0c5207ec2cb500986920e2a803c6bb0e15401603c807f0501) (ReplayFast.packedGroup 6 0x47ee1a18382a35f148c8dd8441235e207a8fcc81f0e3646aa8fbc7bb0cc947d631286b7074e0ed42c751f3844607f28f8c81f0dd547be0ae8304a3db432c27451eb8d320c128f4c68b2375479e804843686b3180c1ac903c850f1b6c14386f523cb201c41351e38f9619928e4c601239147861a991cca3bf026406251dd8216476e0ab8132a3b3145c2699119904a44628ebc22b06094756391876903d1474e1338269046a08028e8c2370625473e04c80cca22f17dc88b51cd8a3245543f351cb904e432c3f34825a19643e4412501586a6134c23a868f2029472634d903ca38f026488651c58132031a8e1c51507761fea8e0c515235946fe2208ff0a37b12543d987e4a377148c8dcc5f90dd546de85186eaa36b03ac06551b3834215428d8c7d5219613aa8d7c71b0a9940fe290903ea35b0eec27451ab835e153a8d4c22d0b71469623b916d877a13a28aac4950f1a1f1a8a0c10b026544de0738084a25b17e429190d8a253131c26284810265445e1a98566a1af08cc18550b7844a075a84fc7b909451c5607480ca816f02dc38a44358bba10d2819c343070d40863e584e8a033049c09487158e2a1c5a3f3c3bb0fcd405e31390d6a01b00dc8af500980a2469271bce372251209636c912c90331b94806481381c244da408c0572011203e02b9020901b1b9c80b480b8dbe40ca2c1c5590b051bf636d86fc8b0315642c0480580aa4552401c22b2281200636d916c8ff71b7488b42bf82ae0afa3f9c053213d1fc636d90188fcf1b7485b4001842200023eec0ef0501159e2ab8566823300e408c41cd807607320e7c03b039d072e01d81ca86ab00f41aa40ab806e02aa053c037014d02a601b80a8815b00dc056412d809604b205fc049017d07ae02681ea83db01340f641e9809a07a20f8c04d03e107be02681ee823700e408d436f809e0dba1b8c04f06e10db6027836c86e7013c1b946f98db61be23d7c8190f5d1ca641287288fa320943f347b5904a1ed23a9c8250ea51d863fd87608e671fec3994017901a005a3c9c80d0fe11d0e40687428f1720343c947598f161d623ddc7dd0f751ece3ee87b28f3b1f743ce47578fba1d5a2e6c8030b991ec640188008f1b203c3d847878f0e1e323d5c7870f551e5e3c387968f9f1f443f947758fa21dd23b4c7d10ed11d8e3e887628ecb204c3e7471590221c52395c8110ec9199640586648e53201433240678e56019a391c72900cd1c8639180668e2f1c8403340178e2e005a3edc6db0fb50c2e36f830a8dd71b6437544ed8dba13b2278c6dd09e113a636e84e889d71b7427544ef8dba13ba2b4c5570ad14636028918ca15b014c856510d80a244328aec55d22b9461622d9184a257015c895508b80a6422a84ec0552139434e2ad90d2a137010484d509580ae4252871c05321c5469e30b90baa11b1b9c8465083843a420a12ac09f04a907f602a81fc83ff01540ff420180aa0802102c05504090e1e02b83868717015c1c5438580ae0e121c1c05707050e2602b83888e171b8c38550078dc6401a101c0550405076602181d88a171b9428545098dca142218dc6e70635143e372850e8a0f1b94283450d8dca143281ac529206907162b081c4869f157c1a740c980a20322066c0510199165e2ae8596826b014c09a413780a604da09dc053027504e602981388197014406540c580a20312063c051018d02ce01f80b282430104090413380a604ca2bbc55b0aed15e62ad85788b2b15742ca45938aba164a2c8c55d0b21163e2ae858e83af010c0eb41df8086077a0edc04303b5077602181dc86bb01141ae435b808a0d6a1b0c04506c10d7e022835e86c701141b143138dce0c4a18ac6e706290c5e373831686331b9c18c457b8ab615ea8c7c051231d384e0218e128aeb17ec2ba510b8dca442a868c05521a14076022901c8e2b1c5400b51a5818a026c8d1c09d0bd5468603381190e821c8a8cfca3904de26428cec3870abe0d2c342519b8d0a04548ca51998bc608f411d8685232f11fc2408034a32b178c8ca514f829600f48a751958bc2028c85e51938052121a8c8c19d032e024c05945838c26160a8c7c0eb0832463604e80c6a2df15740fd916ea2371acc310855d0b52446a8c5c057098d1bf630a86a30df946061dc844108252d7635186a516b90bf617f82fc825f04bc8c051898c32184c53051879e36159476b51858c42460e1df8438a303138c26342fd85fa02128bfced91bc60a94782517d9bba34d42078dda9c2701b401281da9c0b34dc703840f1c0938467098d3d081e38428bdcf0b1ade103c7864e3780a601541784d719ae238dc0d28e989d3f3a7c71f81a51aed1f7e80d87dea21f156430a86ab22f5205e8878816a2f7079c2c15179918a149446651778aba45ba662c36b198945d6020804322e145ce0208043111e45c634c9042a2df16a4358915ca2db11e427547a390061e8a8b5c041007e006c00c819d032613dc0be514f891e453a8b4c4a90d09459e14e8684a2c71a648b15165850a0bd416551638082010c14591628edb20943b6516385f60aea8b0c20918f52d065a08066a2bf019c5a080aca2bb18742c8515b8a3e40fa3e1c7c3104a1f4c2a650a9a1520f7a2bac55b0ae9456614982e88aeb1a5c2d785748fc7200c3f151578dc61b9c12783328b03184c2c04725901a)) (q (ReplayFast.packedGroup 6 0x283c34490d8963b17d45074b1796c62d5c37b882f0f122b360d7833e94b30cd41238a590661297e18f8323132d29661df86e70bd6157c2ad835f077e100420281892221263e022803f08091d6616a824b248d109e2888759159a14b4295842716fa2dfc5a48b170d1617e43759281102a1a9c80d89c1254a4b2452c4427959a14ac29684f309ee1d642888427131e488c58e8b4f14be2d7a58ed26f250a205480d87f121fa4b244e04a5f835e48b24c7cacd0a5a109c29584f70a2214cc4c78a5f163a2cd45c2c61708822d860d78b378df62c7e818855094bf14449378a5f2592270435392892501297e933882721f24a124c7c28d063208dc933882b0f46263a213cacd0a5614b43ac84270a222e145a88b1f035e297c38d854f0aa2134c2208b3716c1444637382370c5e444418c5223851a4a3418c83150d6a488a59bc533166d4a36373828d0d320c642f18684a0771b9c149903a931f27e4967898ea1fb4a9487e48ef852623ba87ed0fd14a5499e95287db1495126623a8498a26f44dc133521982aa04e25b8c0e701952c9e31381f90b2d2c2631385ea95ef06946b747598e1a144456684f70a6e14d4295870724be2bdc3ac8a3895ef144440f871b144a06bc2a7855115ee134c591844116112bee142926095ef2c9c2208b0c95bf0a4c1754acd884e286a544c2372119297e40f8511257a2dc42958b7f16a247a458f4759a4de4a72225c293064e0c52213c5110eb2112c297842714be2b3456f44278896139c3e5882d084e05ac966853f0a822bec37b86fb0fe22bdc30c92b91381254e269854e884f1f2c416844b0a224b3421387cd1475109e27385410a7e2bc457d92d50fe21bdc37d842713822bdc30c92b6924717dc94649218e661d1248fc07904fd23be19282370635221e1a5848688974b343ac86e109ce144429f85410a5e221c95a895314be05a434a86b30896270414983190bc61a1423984e9077623cc477927e8897297c0b481af093e1fc43538829105a20bc3bc871b0f1215442a7839d24321f9c1dd844b124a248c490891f09d249fc331828d25b22a2290cc8f311de4b5c9334a5f89da13ac1dd84771611254e5a487e7162d221e37085110f9620b437786b314761fc437d86f70df2270430486190cbe0a4c9648953110e222c93f8a5f02d215741c0859724321a140fc90c0a5b30bd48b2833f059a082c0a292d1a01e4b4296bc28d24fd254e149895312aa2dfc96586fb064a186452c52d58df2197c90c52d382561ab495f52d18f82136a967d1f713d54b363868758a597466418952c985260c948e852c78d4a1be28a2d14501514b160858134a5871ed43e952c18cbe171427452bf85ea0a14166475994720c7c3ac89d6a5470bec95152bd905a207c95dc6fb0df216ec954c65b0dd5447614986848f9b1f343e5911d105a4aa295cc381256f402c5204acd88ee1f9c56684eaa4cf1b7493352b596a21f9c2978b1ea567189c35e83810b1d4ac62e5830aa55f05ac94852ad904e1e0440552ab82d64aa637d92a78df2171c330830aa54b186437d52a385164202950c6c90b1d4a7e1c0900b14c54a7694486eaa5371a5c2bd5299852a07fa94bc28b05f60ada94ac0d901592b360b58acca52717d4516529188ee13aa947c62d06521c2a946c3530ad14a2e146922524bd1d663ac8712a51317e44f547598e0e1d62540ca7708822a023acc511144a1d6429c81af25051d663ac81af14491d663ac816924be0c8c4d447598eb208dc191908d13514a1e146919921194a168dd832314ed4a0e50291d914211d664fc8759131d4a0637587710df149fe8cc8318a4fb1af4342527b877e48563139214a4f3180c93bc69f2079481634b9204a4eb17242745273812200d2938c6b10b2d49be346868b1511499e584926714ed2b7e0b58adea4db185c829526b82a604ca934c28d0631499e23b86a7050a1a4c93284e90b8a17248f29052a4cb1a9c3e387cb101220b42e09052a4c71fac88752618ab21aac404525f851a0c5292ec7c50df1496e2e584eca4b308f418b525782d60c2c2e591148c3702f430d8244a4ab067c73352538276438c08683148e531ca440a51f7817a186c8c044a5a3ee1292928c12b0d5a09f623a827ca49f0ef405e861b082549360ac81388eb30ef405e84ed03521d643e6524b81da1012924c3bf0a79491e1108202a48b0cc478952438d2a486a920c07908e148fe14682b8a47b205480d87daa4773a1c0d18daea473055409951b78bf246dc3f352378c060d7a91ac5bd0dd548ce0bb9098a46305dc914522f8c5e17aa916c6a509a648ae37c90310a9d48a61e1852b0a19489e1468684a44b0c64911c237066944d689a8452a4431f2c41686f8a43f209c87c86eaa43b17d434486eaa43718142979012a43306bc27587cd0f9643b43ac882d0fa606a437b86fb0aa202d45198609087e0e0421b521781360332904c477241148163589204a42b0e04219520f8d161a94269920f0a9d40961a3835a9047409427485bd0b8a208c3755213850648463498808a4131a2c28d8825204a13a44139208a41f1f543e990f92036483637585bb0de9482e80d84e92413171437a52078b8a1bea902c5a721a547f63e584eaa1a7163c2ca85cf0c52434c8fe81fca407205480d86faa40306fc0eb51ff83ae15e28fec1bb0aed) (ReplayFast.packedGroup 6 0xfac2f552fd851e0a541824749853208ec18c4355871e0d0408d874906a94bee2bf81eb06e61dae3cb876aa5f31cac0f4824101894bde2eb85e9080d190e32586430bd54bd615781208eeb1a7c2bd443b8f2e1d3a21ac43508751d6e027804b1cfd167e312870a8b3b1c8c3ba8270839b013401d81b70b3a07ac395875b0e2e167c0e6478786aa1e1c39b52f381ee11c2978c0f108dd4bbe041807f09c94bae1778470923f01fc48f52e982c606d28c1c62b23054b9e2e785dd080d4b8e80281b4a27702040da47498f0e1d222cec03b0b3a166c89d52df810601ec23752b980fe06d23ffc5f10ffd41fe1ca87249e17020c13f469d85164ae21fbc6bf0c5207ec2c843e58d3a404a177c3e507ee17aa173c2ef0cee0b9a5b3c14b01fa128409643e38ad60d7a032c0e516cd018e0328f0f00c60e341f1907f1e161392088c1110d09440607e811a9e17019478784ad1e2535be2b781da8e6b046400580a68e67180c16ec6970aed0b4e16e82d30d09161e3b187348ac71cc405343e380ca1b3c7874065873a0e4c7868f0b00ca03ac6b783e30e66158a1f1c39d1e1a01940788d0501d635bc07b8eed07323c241c98f0b06860e8478a838d07a611741c2857d0b163b8497581b71da215c41af4065a5ce38d41cc8f0907263c2c1a18057073a3c341d08f1500c60e3461c8c3b2202088c114822f045a3b847688efb1dda06dc16292dd07a60fc41f183ef1a0a01946b7841f070a161c0e785ea80cb0184032824301124ba40f4456387423c541cc8f0907263c2c1a1838d06ba15c47688563073a3c34032838525be15f42c580f71dc23bb40db824325c54bb61f6835aa5c707ac97181cca5d701840328243011207ac974c0a90e5e1d9a973c3931e160e341ce8f0d07323c241a18f13083613041c14063871a018c787839307323c2c784834306be018c78783991e120e74786838d00f20e8478a83931e160d0c39983850b4a11ba972c74102354b7e1c285a508d5073e04d80c680c701941c6815902ca057c71a8efb1bae138c03192df1e1a0e441cb839f1e163c2478a903306fa162c2be8ee1058a0d7c2b185711da20a940db81cf03da4b8e395875a8e8f1d8c3a352df80c61b3c96f52e1868640cc2d3835ea5bf41fc399c41b1e25018e271838d25be3c340318f0907360e3c78a8f0b071201e42d4846e80c7138c96f8f0d00f20e3423487330066056471a815f1bae03f40b28efb00fe018c1ab92e10e621d0c08c829f054a076c76852e189c64b7c78683f11a0a1ccc1e9802d00f201840548089018e35ba399c38d09c647ec83f92df1e1a056471a815f1bae03f40b28efb00c60184032835b07a60fc4682835f0ac615c476882a502321d143998761015200340e752df871a0e441cb8f0b23f63c2296ec34306b54b6e04480bea5b3024407280c6a5af1a0433982eca5ab08940ed47ff8ffe1baa967d0db16114b3611381d8a5731ad417452b78a2e497295ac0f320b94406022910088ab0e742a580e108a92e2e01c80371715455e18e89d896cf0244059405b8c42116c2ff805b22ad2d1e060833296872d9c5a3851716852d9e290851b16cd4a3623e84c8a2bb121c3424de988f211d45a247eb863e284a02dc62108b60efc6f484390bfe016c3f54de980b617fc22d86210da219643f5845b0c4217fc36886590e0e016c1df898f086e015c36686c722ba37a4373928d06660ddc13a82fd066137a602b822b077e17ac1238de9066a0b3c25f919ca2bb08ac8bb915d049607f419781c10dce17aa8aec2d905aa45726f4c07d04ed2d8e06a80d31de51e4e07080d71ad512e601c803d007637a20f7c20b03dd016e36884b908b617fc31086310cb2156c2af83bf256a016c95b4759873a334202dc40d0aba1d6495a8b63259a08ac2ad856107a603bc0ec92b9009a417402d8bd1189e334463180d7029e0e7401d92d480b701341d0820f0b421e4c3e787a900b6310462e8bc9029e00ec069872280b7114c02e805b259d4ae66288c7518f62ef410a839d25714b561049134a59f44d406b80e117714b361e98cc918ee3364107839f17964ae606b84530f521e4c2d052b7880a0e8c1af4b638ce619e42ae83bf085a03a45b152b584560efc5a484368973116c2ff83bf0c4212e421b86d10cb24a761158b48a2af1b4432c47eb81d2093c8ab90088973116c2ff862109721c3c36887eb0cb14a3637291570a7e10e23f5c3bf0afa127c81984010fd614ac29f4b1d85ae04e22d1c7230f9e168a3f5c22b077e2c722c0c6a30dee1fac2c052898cee1a0c2644b63849e2d8c8198405250b02440625033874640ca5b1c22b00ae0efc4c78377010a055c264866d0d0619fc5b1526f836e072a933c54b229d43f65f982a718c52d8e25f8b1d969210e258bc6ef0d3629661af84008973015c2be845b0bfe0efc4c7862105e61c4438786d10d9a19641368a59163a12e417e8377162d12e61df85ff08b6188403e80e901de09d421c840520660d0c25c4b1d94b20bfc22d86210bfe19641158057077e263c58e837b06ee021407480ef04ea10e420284b989720ccc81d855b06bd2c762be845b0c4217fc32c822b169e15f41df8b49087220442888b1c969f40f41ac90329693093c074827694b3116c31085ff0cb209b41df82f314b20d641bb90790a222c5c58ecb1d142a))) (q (q (ReplayFast.packedGroup 6 0x48dc20344038806101c3019372a8ef20743f18568a8eb039c8e2547388fa14d428354718fe240bc3ab882ca1f743ec7064ff39b5e3fe42078ff2a20304fc880546fa1165014342546d898204d2a35c15705ae04caa34c35b288e0d1421954678e5e5102a32c5fb0aed2cee2b28b3aa5f7031c062840d04824beaa31c383283e0e1a088c1130221517e044945ea8c301fc03d81b4a8bf0344054545d8c0615daa1ec3412879516e0db81e8a8b30e9c0425457874a107c1c1545587a602a2972c0eb25c9514e3188466a8a31b2c3629302a5cb107c063443b825a10ec1b847bd881a031a26dc4db25ca1ef2a27c58b040151362008b0aa8970ebc1af544987520e1a2b7d3030d3215baa23c34307460d6aa22c3ad09c9510e06e83d70151510604580a8a87f1ae429c940ea87b0e441b6543b82c650e607381b4a86f08841825435a60604d2a19c3a7070550c6081813485b30b641678684a0ff013c83f542f8d320a34253542d8036008c042542b837e0a72158c01900420212154c2b105521a12a14d3032819509e1d880f508d150961a2835ca8471acc35883868567048415582b30d0950861a190330706507e3138590812f025404b85eaa83b12c4a0a541b8762056425884e4a6d708749b5541985c64242393c0390e4d505e1f9864d282150560ac92c4a28b0e5c06b83d7011245142295413883210942f55411876211c2a07c62b0e152c4629c928e961f0d1c1b04b0b96222c2c5878b058a42148c5824b1196222c2a2c3c429085e17aa129c24904a617aa055c0ab0b0e49ba849c0ff054a04622b7c56f212550360ac84b10269502e02683950afe1c8ca04c76903d9501e03e807b06be00cc0ed51518296123426cc11b22a21362a02c4bb021e04d2a01c42b2319500608590aca0a301f482853ff83fe4ff601580c4a7f710b48e253f988de11a49fbc5ff08114fd604d824901914bb61d592eca7e714b40cc53f18672345a9f7cbdd0afe2fa29f6cba30a962e929f5c339067631f2648c33919214fa604c90bca7cf308c2a58c20a79b0bec9c14c5580a631529a4c05300aa4b5a662c4772691315633985d90bc219fc037805100ae01a42388437099614ec6668cc497c34f3462a82a717c14f960698bc8a7c718d462053e197ae052c62153df8546052408c41b18e6206c439253cb822a42f29e3d3c7197e0e5c6685161a796458463153dd854e49ba9edc14f028e2fb29ecc2db040103960729284a7af03649eac08b014d4b562ad856125a94f4e07180d517914f461538a86a79f0b1453553cd85460a845ed53cb842a083c62853c9807a00ec62c53c7873e0e6c65b53c5836e44e29e1c3d720194f0606c80e117451cd639287210e621d0439a53bf87f60d829dec039007a2f9a9ddc0e9049e09fa9dcc2af27054ede668854b19b14ed69da8c8f041631ea9dac219041e31929cac3a7272933566258ccd999a152c66a53b397d212845e953b181fe453a9d7c63519154eb65f1848f19394eae1c88720a707156c2b09382a753325464983d717354e9e2b28c3ca74b013c0258c02a74719cc33f855d0abe132c264841b07094e862488a86a7234e7c623939118854e7e9cf854b0a92334a9cfcccb0a8e33229cec55b0ac208a40ed539b88464b629ccc47909d54e5e2ad855f06bd1f3e3e78722a72b15742af84ad070d4e4e1f683ab06b94e462a28c40a71f318c5f982a519354e361d5835ea717326c19e8c8ea71331542b28c92a70f080413153858ce61a042ae856100fe05940ff82ec998b19cc2ec85e10cfe1574029805100ae2544267843d126233144805383844e076a9c0cc3518560a945eb537f8ab61574040807f0b714df607b846ea6f71a6c809537982ea05c401a53778b9e175c13353758d32426a9b9c34306bd4dc61e48438a6df4c0c099536d8442080284dc15321354dae0dd81d6a6d30a6411d8312a3e7165c8f9858ea6cf15ec114903c82f705ec92c52a18d624a8434253658d8e1b34342524b81ea492a9b1c5ff08ca03b4203536182ee14ac84c535f81ce477a863c683218d4d762f4823b047a20629adc327200d4d661e18506a6af089c0ef53558d6a0baa9a9c6a508f2145c411535182aa04d29a7c68309e614043fc831aa69b428c277534b8dd6428c8b653498f8645b28d9c447077a183c2f885170dd6207440a881f0f4643b438d8413236613b29a3c7cb0be247c20e6c21503994d1629a870aa68704ac720534182ae04e2863c50f079e431a99fc47d09894cf61c086bd09894cee2809098a6731ad43b944118772104283bc55d20ed4cde1a885668ee71b9c88e42718432036c05382710e5e1dca99ac29306251f963f187c88f3b1e743f253338452077a998c3af06c54cbe2d386d6a65b428c275532b8a6e119a994c6e30d764c9e1458684a64b06ec0fe53238cee0ada990c163263f03d40da531d8522047415c531b8c061004204903d01e216cc2d88084a63319d436b53178d6a0bec8445315a1721bd2185c28302d20c2a989c177262311f491452878dce4a1a987c5210d161baa986c2e121594c2e985930d13fe145c503530d8a26148450e530b9402285c28d8a26a613119c23880eb08794c1e15281caa60b04dc981c10f021a1a12980c62904c54be697c8716a5ff173c2ee8404a4e349c42dc440b8816175420143eb87fe) (ReplayFast.packedGroup 6 0x56aa3e1c4410f861f9aad5c6110c7556a602280430af5543e2ad95a88eeb543c3ba55a9a44e0a3423f927f0eea05cc0e99196ab4f1ae426255a581ce40228f0c47723c1568e1e18406ab430574090559f82ee08dc934559d82ee0662acdc6230669566633d867f2921565e3609198ab2b1d0c3d4559384820cd2ac8d0c90bc21a128dbc68b0a3646daac7c6b30d320a348cc9268a1930a3c864558d8c4e163aac5d4970d09553e23a954eab130f2428555878d6a1a6417d86d6a9e3146ca7855858a364a42ac1c69726cd4c663369318ab0305e428090bd0ee555fe3178438aafb0c8c4d6557b866a42329d6d3ad194d55e6518859b146d55de358858eaaeb43b43f355738cde19dc36b5571834a36c22cbc05500ae165aab7c08303fd55b60dd82ecaad706ec0ff556986763e1aab3c33d1e215596301903caac71a7c93f5561864e539aaa7c5592a9d536e14a94daa2cf00c40199166aabf08e411a8034aabb110ca40463386a61a3c2ab83bb0a3217cc3f1879b0b9a445c31983dea52f1a6494b555b8d8e0aca3d9c48f1e5d199624a87b30cc9556623e8684aaaf00cc1ab9366aaab0a5c01a55538c5e0f242f5555186be102aa45c6052915346e31784329a33346c1ea8d18aa9f1aa4404554d8c4a1adc2c854f5820a04827d6c3ad06b513be28c84ee9bf73eb46fd94f4aa974b640cc41f7846a07dc0e2554988160e8c20154e5a9ca05f2aa3c09925b255160be81050339550e316832b200d550605880af01891dd63ba8577075e0d6aa9fc3bf080d54f6018817caa770cec7884d1d9f6a0f5c68e55398baa1962837c5ff20dd547628c951caa6f0cec7be553580fe01e413b553381de02caa98c10b28d53eb6a7a848d09223eb26ffd4c11e0937ee6fd848b1bfd5306a608e5eaa5f3e7c7ce848b1f2554b6099952b80f2477aa94c477077a13c287bc60f21ed549e6c295258346394aa91c329046e0c5a816d35d218e0c62704c69f20590ff62488e0887d30fa41fe85eaaa433df419c8ef4aa3b1a3c1a9951d09df11dc277551f8d661322277c3bb09dd3de67bc833b1df554763f28568aa37173c2ee8400868b0d141b05519875a0d7aa3dd47b0631545e3088638aa2b169ca89c6b10b2154460ce80ef232140b6301903d205a15daa87c1d3006954360e981c4a9d34d9ca74835aaa170d141ad5225a44a0c52a84c19f1de9481634b85a7240a541e2bb857907460d0c301835aaa0b3e246f9848d1f0d264e4c98a3aaa07057c090550180ae0dfc01a54ff844207faa7ed08304c609ac11294e0a9f710fc20547d18fa21ff28f3c5df0bc617a48f354f982b204d2980c1fb260153de1168280a9af535c28354f59f7238042478faea9e70a0413354f188ee13baa77c0f7050153b61a68486932709bc4c954eb84c6443413554e9a6ce020c1d781d70aed539e99a85df200d53960168486a9c71b7423b8806a9c303a414054dfa6ba431c18d502d83a640b29b3c57b26ce075aa6ecf9b1bee123c7c851eda17611e48f688268feb1fd43fe53238cce4c8aa6dc23503ea0712864c68305224324287547f8c2251fa284d4d926f214242858485079e00d2a6cc483079a141a1a5c0330696530aa6bc67f0bd553563a481d8a9a717f4502510784de441aa68c177299f0a4c18c510f8b36443a80cc04b20314bae07892eaa6371a5c98d52cf8aba4b3a93fc6e724fd4b2e37392caa02f157480b40a18bca028290fc5f1243d136e0a584da81570824055540b841e502a159c15d05654a862ae92a0a233144c88c4b178c0a2c5a22ac14f08a9499636d9264a3331b9c8cc519d80ae4672811c6df204551fe2f8947ea85f1b9ca17533b89e64cea5a7c603169d473623b91cca3c31a3c8f054c38c4a530aa52c043294944f6029913ca127052484954cd81b602a2a10c3a328414f7610493dc8237051c08d530784264c1a970c3af25c1209628d8824a96b0564a5a54cb884646d2a53c229294d35be1148d6ea863054ca18544f8446513a588c6b9162149be104926ea70b05649c252f582ba4bd234ec2fb0d394c36086930c964f1afc59352db81a24b6aa64c22503b12d8e06b8b628f27038c3c94b1d82ae2c72949c5f12525160e3518582900b087c40254c784561f72992c21d26494dce1d19372a98b0eb49cb459f8d6e167a8fdc3a323f542561d19094a107010c84154c38d6e47ca050c111014205f2a60c1a31b21487e90f9052a92f0a44a4b54bfa18a449c0b7831889b3052c26c54bd878614ac28554bba88e163aa5cc6bf0b2d44c61159130a96f0d7401680b2a96b12dc09b42cb900e1ddc165545d86b651741af54b38d7a1652a58c04b028a1c9293bc1d724ee0762a57c62104fd4fd607480c927ea468a12ec23904ba468aa56c0eb08464712a55c6210cb2175421c54a98c5e10daa53c57103b55296841936b0d3e0d62a51c0e923bd52862ef85e90879527e12c85eaa93b1acc267549b81d60322a4cc0a1013e17aaa4bc28f00695256078819ca92700cc0ec54918c420efca47c5ff0bd552360bc8034a27b055489e52278dce489aa45c52f07c952260b9816f2179521e2ff83bf230a5216129948381d24022a40c3b907bd51fe137863884d30e941c2426184d2177c13042458c220912a3ec5a707ed4dee300937aa8f7175c80954798a16143423e8542a46f)) (q (ReplayFast.packedGroup 6 0x10415d56c38d324c7408e92cd2085405e1df9016acb70f3c1e1869ea1a711242f995aa80b31adc31280592b6116462d290d300b3596c2c840178e86005c02c8118acbb0efcb2e53c5809a4f12b60cf110e0e3cd23cec5f7222e147c3ce56bf837a08fab5ec5f526955aee2f48400ad7318842194ad5863e2b52905d0ed241553c68d2846d29e157f60bb95fd24d1293e3068619149d4abe28992aead6f29541fb8ab2a90317d4987479d8f3a520224cc4d309315ad637b89d4964f58f41c09215164e04c486d501f8a36407c3e592bc8f5f1ebc3ea513b80fa44eaaa0c45b077e18848c284332a824dccae056b188ea5ac224dc47706a6146424d56b386a6398ab58c4d3092917361dd851908ee17dc1a986db0aae5a4c3f391e10f921f1c3f1879b0b9a1e3488b83e107be184c24d8215073e03740a587cead5f1834b3c50a98bde144c1a983bb0fce112485451258d4e4492b56c6a52411205e40b8952894b11d426984a4a69711dc28d934aad571c6c87456a9888e4c3c40b903e894b1b7c144812b0d5a1292b53c71b2089582eb05930ead4b11dc289934aad4714dcb4e56a18d4e48223bfd0ed0efe408ab4fc62320dd5a761e4850ead3717c498750a389de428cb0352358a3648d2b4cc5ff2bb954d6a9a911ead0b0ef4b425697a6e610dab4ac289100d1f3e3e785a0a45706bc91556938fce1f9449156918a5640aab47c62b08655a36219968b874e0e1a822c1af20895a261e485370a0d4ade35986d6a3e31f543e990cb2036470432f86f8a21303cc14047c58f8a442495b86fb0f96196c2dd91f0ad0f02640be56858c2e47b28adc44122b55a0e22385f10a9a205c37556818a2e4872b3fc3ab261159f611a9552acf70a143498806acf31bec4128826acef070417656758c1a1beab39c53f086559c6357870aa78b08249e254af81d2520ca5780caacdf04e409986b3260559b61d6804500a203a4898566b896610d2b34c3bf08b61002ae6d6570a5a5732b33c121032548be11b922ea2db11e48b6566581fa1c9ab31d0b126d61642aeec6e72bb9555e3019556aaa71b94aa9506f8dca41baae5c5fb2b95248e3478922ac0f1a2cb0355c18bfe570288bc68f222d595e2968177063219bcb2b880ca5f3013497c52fb841e4beab30c5f72901597e33a8506ab631adcad8565d88b610cab2dd3252a0d596686587faab531804ad4548186a61104a4056578baa404a9b7c60b0c6d12be37186b90d0a133c257815926dd59561a88599239143de2f990f6aca706bc2a9563d8d7a58f23f0c7e10dd559461a1835ca5631e0486592b0ac9f188421b564d888e18eab25c4490be618eab24c60d0c6d591e4f6851f140d10462208410ab971874ae54b058a2e2c12958d2b109e1449614486df0a2611dc8924a71889229c2af0d5e129e159160958b54ac871bd437b8617166559063118264ac7f17a4132563d8702133ab1dc6192c7543ee87d8fd8ac77185c5265639855e0672b1bc1052a05164e30e85928ccb155c1a98664ac6b02bc1e28406ac63180c8629631006958ce0a98136ac630d5c20047758bf61a7e34f877489d70a14275527d8aba49f2ab1c28d2ac549960119264ac5f043409d562d8a4a589a4c7c5ff008a00fcae0898ea4cb01ac09047298aae1ca490e44eba4ca13aab15c37b069d05e614d8179062956de35e95b6a4fb11f493e5629a60604eab13c60d243d449689295e91052170440456258d7a0e0499e9623a802133a906c81b24192006400846d2175588630690baabd31b7437a88292bd2209ab0fc5292055587684182ecab1b1afcac654e9806200bca74503b88fa40eab0dc6192185586640487c709d1585e9a285dd28e5585631186e50bfe572284fd09f10514d662959358ac2717ec81e56118d0655541e6850eac1f0d5c1a7560d82ea0f3c28741f583ea53aaa78c6170de948d686590f9246a53c2b05d0a32b0958260cb819d012605f25bec0e7018d2c6694986ea95232c64596844316f929d65488a74ac0f14948dc56058a6a550aaaac2952aa9580e07591de95232a442218a7cac031ae434255ff808a01046fd4775ab521dd2ac0c47d0a6a143aa73c29321d6112c19386bb2b02539aafec5e90a1957ee0bb9028abf3010c02082bcabef14dca0753458d724d128f9c3810d7a189c8f951cba3961be2a93d5271dd952ee30e94baa187430c3f354bb8b4a52ec81e55f582d61f3427555f38f961f9aaf8d5b9144957beaeb89d0abdb0a340bb9224abd7079c2c255e9901249d68659274abcf188422d8658abcb4884400555fa216557c28655e382ee23baaf0c46d22d9577e51383231345577631190f4abb70ebc9cb55d98cda133a9fcc4c9098e19ec33f848108fe015c9fc55d7863e289a81ac17720695756371862d21e9574e0bb925eaba30f0c29594729e1701f478555cf88c60d7aae6c1770ff1572e2d28658ab930f0c29592292216557e241848527f3557c2f5498f80ee011401f807127f2263aae3c5ff08b654faae2c28d2b65570e6cc8e6903463c42ae0c45b2b7f0efc20255bd87560d8aaddc5f9162556e6137898aab6f54048f955b5822252640be55b3865247428d2c51323490be6145811f05f20ae2ad8c6250b1d56be28991ab0faa432c957551784de545aad6c3ad06c51f0e28f87c28fb31ec43ec55ab84de) (ReplayFast.packedGroup 6 0x25be34085e3063215742b08bf504820814b9b824117ea15749d781e712de5222ba0d711191d4fbe0408083060944de9f78bf2a1fb44dc87e8bf52e82020404183050ab6157ca458360ae7f5cfc660573dae7a30faba0d39721f91d663ac83a1073e33223acc75919b14e4e2ad855f27255cfe668857f18e95cf6616857f189d5cee1e98360ae7315842ad81d8ae6f0cd463654778bea1a24a3b921cae6b0e6c1d08cb8ae6715742b0936cae630e1465a572f996a159462d572d8e2244daabcc4011976442c58552cd8ab6158496653eb973e2e942478b88a1fb43f489bd137147943f638890fca75f230c4b881e7111943f62b0855b259a28ecabc86d10ab619ac65f90fd24364ebc51850fd8da232fc2f186810da65cb466c90fd030e0c649f550fd8d0219ac15e90fd17e6123c546572d997e336466f848b14115cae11594eeae4f4e9c6275137a26e4f0ab92d72719115c662f186812e31318e0ab942d28d52fd65fa871118c55c5e5cf83d9196d2fd651e8bf506460bec4d653eb947a4f0e18f89daa71730440cf8c28a26f1a042f1831910fa21e4a444bf5a26e4e2cb8a4bb797ea2edc0d18c12a71744dc9f58c632716194c627538b8672194c64d5137a26e4f0c2b092d728324e2c2f186810cd60adc99a970ea78744dc079934918c619cc34082e9278609dc335938b0d020adc964970f94be28f29e1c5e30d0201d41399724a26f5cac9a486730d024f0c1758155036a01f403d8071226d4f0e631972b2716178c34093eb05c65cbc18c833304b65c5c32885b50d9e17442f0867f0ab6157cb96815b031606340da850d080e033c1ae8b0b192e302c6698cbb1752332cb87804b028a0e649e1572d8cd61a0415b972cae5f19ac34082b702fe5cb65f089acae574d2433985d90bc61a0417482ed02aa06d403880e704ca5c96b8c8332ae270994199570f8426085c629538ba716318c2ec85d12e1e5c4432c538b98c6502c990938aa81719cc33586510dad4e2e63193eb2816194432b938aa817194462753eb98c619cc33585992e4a1b5ca05865727d64c84b8953eb98c6195c9f5540bae56318c339866b0b325c9436b85d90ba2196496b81592e5a12d4b8894c50bb217442cc8c630cb24d24318855d0ac2502c10f81ff04ea21e4042540ba71216649e382c1223e502a25ac55d0abe12d41c3572d8ce61664b92866b0dae17642e88c630cb24b5c0ac972b0c620b042ae856100fa020c1c683ad074e5cb440281b52e224e24a05c21b27924e9c0a68c51009a502c62e8c5b01c215fc3e7540b8aca06dc65b8cb501c2502a628cc510aca31c2b96c55b0ac2076462b856519395cae2ad8a30ae530eac9cb572585f655f6abe8a3cae33522418c52d78ce61a042ae856105d6201496b53a7a74e30aab69c5e10ba25b4ab8bcc11185206945e847e18ac2157cb8b45678fc2159a9d7ca0906a627ba631ca2918c61b44369871314765cacb94806900e201f440180f52e4a5c642248545275e14bc4f7572b9476318c368905d2e5355e40d78c4eae4f2f7c2478c82ae4b55e466c57238ba219ac0c79012ae3355e466853afa75e337a9bfc18f0801318e3358c630ab61584b678681056e5c74b8c937f27d65c8c0da8c30ae47264c964972193b60c744d6571fae3a4dfc0da571d8ab6157403e807b0b715c6e2248a28ae3315742ad8c63045a46a403e8280ae2f4de48854c63947619cc33586d718c655e62ad855d2af14e3e0c1831898c75c5c64d8c632e324e3c6278163223e323c4c98bd1191e035402482130bb2178c133826505c606d4608807d01ea03b40a1939719a22ec465f93c727854e3e64d971718c6084c16086730d0215742b0814d271609e46588241100a0bb463d81b703d21cac3bd82f7053e426c9c75719ae3250ec9c58c4eae335c6413c57178ab615840ee855b0ac25324b8b57198ce61a04127824d05d15c5e2ad856103b219ac17c807b036a5c569f59713986a0cdc61857118ab61584a6453e3989e4f8c618570f8ab61584b67570d98c2159465d570b880e0d829f4c10b27d144de2ec85e3226e4342a5cc627070252e2afcc3b108dd4a1e34c95f9250d44ce1d89132a06f17c481b57098b6a16dc04257079ffa36c42078ff4a93b015c029847d29395c1635c847d12115b761e496dcae0718ac1df843cae0301bc03584e4a20b188402b8051077e441246ac8d50a42233ab7fc6250d6e165ab7ec6b10b2d5bee0d18f212df3103c79456f7881e354ab7ac3a7076210cab79c5a92aed24260298057099d241e484890700695bc63599558addf1a5c2d38058a4fb015c23e86e50d0a49f42af90bd00ee0e12b76c253201149ae081926aa8b3015ca2c56eb877e0fc41a18436add33a7ca02850cacc3147cb3056e78d1e147c33256e5ab0217749a2562588fa5892b71c1af1e615b860ab92c485970a1434982f505950b3619c82cca37314748dc5259818a477c92c56df8342366ab6ec62b08795b6e1d28386ab171a6437285e1079e562aac8c6990dca11f429a86b92b225602b6cd4312c395b5e0fc94b8acb7120c24285d52cb5484623b9210adab03a413f56d3815e1022b68c699264a07f411082b6ad9f08a40ec56cd87825a6285fd0ed203642fab65c3bd09d95b260498034a443488427655598dca5562b63c03301060d7ab62c6990086)))) (q (q (q (ReplayFast.packedGroup 6 0x3d43bd90fd18e253dc96b8b6782aa06d23bdcc83014a0cdc6494717854a077462c436d814a324c151836d187a029408b85e10d0217442b0855f0cd61c5c15c82bb107620e40c19379197610244d0899d0a32266215cc55b0ac207740528681022e19ac15c471786da060461e436d814a324c2ae8561067a32746418657100a31c438b81eb848209e20b2c55b0aba081c10d8217197e320c32a83b30b7102960f580a5187a0cec64140ad881a0db2052c1eb190602b405281650e5e178433f85d10cd606040c18b9f081232ec80980db014e02245e194ad0a0e2c2a36ac24f23bd02b636a8c3d02ca1cbc60e80ad173e1d9c95a8c828ecf036c9ea46d5983a02b45cf81650e5e4f5a056cc1d015a1b5407f81650e82046414f82a72706316236ac161014a03c401f81650eba052c09f8cb918020ec4839913d18e2089c36a40ad987a307405680a5273632f2052c1eb1906029419d8c3c815b06845e140a582ca07bc39785e10ba202945cf81812e46063cabc40a5814a4f540568c1d2e2e060c65d41eb82ca1d740f58c712e221b569ee8c5883df32dc06b80dd01c22f0c5cf937f187905960b281ebae660b5464e416582ca2e7c01f8c7103d6300409f93bd007201340f78721022e19fc3408c9d2792320c06f80d5187a2f0c028809103024f2a0f7c55d0abe0e343b381ef0daa32fc1ca8cb5070a106c65e41ef871a19cc34086790aba19ac5b38cb882cb31c40f58c01027e4ef402680390ce61a0433c855d0cd61dec0f7808102ca058465c8c3d01b21c843b38b6787264e8c5fa477b819e1c843b380eb01ea4fea3b3d72d196d07be63881eb180204fc9de804d007207bc641877b197907be0f58c01279232720f5c1ef0e76055c64e959316ce320c94281eb173e4b8c5e1824f018a00a409941eb8e763274ac98b671906318c1c68077250a08ac0ab81ef060a014c638804d0ece00e42ad8561299231640db8209298e07acb848cbf0afe32d41d383a5197232dc0a597350e414b8e39d8c9d2b262d9c6418c63071a055c0f78c71009a00e4068813909c232e40a5974098c74a141158c62a50b15742af807d01d203dc0778bc3196e2e7c96d840d081e5cc25b3c15718e2013401c85d90bc615742af826d04164a1413292e316ce01f406080e701d60e1461e8cb7196a051c9d54b6782ae4b8c638820b009a00e4b8e8c3d028e2d9c390571d82ae06d2971c0cf01be06d461e5285a5c6033c06d80d5173e4a145e14b67ae3a2d9a971cc7100721b4465f971d2e864b8aac9c15703de31c402680390482564c641820b04862f0c0998029018a033c07380eb187a32dc0a387212e5b0e749e386d51971564e1208c9d03de564c1158c7100721c3c368972d0da609fc65f8cb9019e052c971574382961b4c65c5741a77a1c82b9bc6572e555cd6340855b0ac219ac07080dd187a2e7ca64905e83df07bc16b8c9ca77b083c5b3c6d1197d1d3662c9711190507be1608c71009a1d9c3a680390ce61a0433c855d0cd63004178813f01fa04b424f93c91906082c65e8b670ef601f406793bd233a1c845e18cb504860d9c0f7477b8ef606d49fdcbc3034630f25b3c13f01fa04b424f86730d0219e42ae866b010205948ce8cb916ce32d29dec6730d0219e42ae866b00fa033c075919d277a1c823bdc1b5187a037c0cf8721183a52b465b93fb0ef54f2611593c916922f0a9e4c1a3256a30f2971c04d041e1c8287ed0fd223e0bcc339866b23ab058c36b50fd81e61c5c120822d0ca609fa38bc717027a053488f8c3c8e2f4b8c38b90fd041a5c440268c59279206dc8ea47178e2e0b04162926b180143f62ad855d071a43f465f93c7072a03dc32b8cb520da32f29deccb70ef70e4465a471785e65c443bd82c518022f9c62c81b70cd605249de820d009a19cc971972d0e2e1cac0f588c3197e15fc65a9735074e1b5ab9ac55d0abe0e1c2608cbcae5b156c2ae838d2e3a43f465f571d871a5cd41ca84b5896a32d23bdcbe70292083462c81b7054a07a4395877b05ed468607e91a0a5c70cdc641972d1786035c65b971d187a033c32b92e2ae5b5c7461e8c9d049e54d2b8ec0d301c232745e18cb72d8b093c32b8278a787093c942537f8bc217449bf8064a1fb08b432985b89c270cf46414bf5a33a32d2560c0d301be2efa55ed3c3033e06845da4a6580a2015413548c38ca6384a453cabd17ea229c461855b21fa1a042b0866b2d9e0adc5324abd97ea15744538ac10ab62af4b62859b2e5a2b12b62d0fd19362fd445388c30d0219ac53283372e820adaa7bc55d0ac2087c10053c397ee06945dc53af808215842af8099020a00d2709d71d29ed300e2ae856112df088c10048a7a1fa156c4b78c03004601ac70988a702422f82601c96f14cb26b418e88792e32276a522cbfb182215fc601496f8cd643f434082b70ab615844b7806d03b125be340896f0bc6291418c93c321fa1a0433582b9056e174451e90132e220634b8a4a4597ea157433590fd0d020adc82d82b92d8a17642f185d1020a42f404c93af148a0c1c0c39013066209ac5324a45a1fa1a04b62866b0572041485e8bf50aba0adc82d8a44a75f43f434096c50cd60ae408290bd17ea157415b905b063e291604c8bf50bb2178ca448a45066209aa4b7cbf50aba1584120820512de0cbc63681e7146d) (ReplayFast.packedGroup 6 0x4efc1b08b9107a6022ca6647bfa98a310c2ad855f0a8a5cec22b474da98a19cc33586d709be01442af8561008a31043a680dd1722024401a810317ee5314621873f18562fd461681b701d2313c1cf822b210e0e8c61f84a125f51d3639f8c2b17ea30b40db80e909be531462181ef189e31041cf82150076014402285e30d0215842af874d1722024401a810317ee051497c82c1058a30e461a824f045609fc18c870f06611d36616804d1826313c620839f1856085401d855b0abe022c3a687210e5e1e9ea2a83608e9b304c0458c2d298a310c0a28bf70e960f4c84d829f0155137e6278c41073e2f5c26f8b9101ba1d343d38149029630d4b368c428f4f1cfc6158bf5185a013462782150076156c2af87210e5e1e9c609973b28811e9e074877b8daa30e23a6cc4109be2e4406e8bd7189e0e7c39f8c2b042a00ec02880450bb217449f1865910d61d349f48bf7027e156c2af973b20191d364358b9117ae304c9ea87310e9a1c9226fcbd709be1d360a5877a89bf310426f80e3186203941278c3889bf157c2ad8361189e1cfc6158215007631041cf874d201e1f041fd94c5188e2f5c1cf8c430a8a123426f474d8ab6013c3a6477ba98a310a3b2c6730cd6134436b473fa59a1cfa32ac22f210d059605281650a4e15742069095187e103c32a4165814a156c0b285270e9b4dcc61f42b98ab64dcc6604165814a059432a97290e9a062c0c682b88e9b576cb948cd1072a0d946518beb0bc2176405a84370d0215742b0866b0e9a2014b9f92b5192a5c4462e82bb054a29fa3a6c03919a2012405a8c8727a6086439f94c51992052c39287310e9a1cb43938c0501f651aa3a6c55b0abe12341b08ccb07a60feca2f8ba28e7f531439cc6730cd61b5a396c13f2cc9114e2ad855d08a51956b948c4088a719548d442db85b65cca0b2c0a5072205942938c472bb610fc06b855b0abe4e5c1b083d307f62e4404480a90e5a1cdc39c87ab017e114c12086311e164f8a293c0a522764e5a0b2c365087e0e4406b8049014a1744288852702ca0ae40c0818b17aa1d2cb1a9397008a156c2b0855f00de020c1d783ad006a07646148c2301f630540a5848d042a1c9a15cc5e10ab617442af970a82cb304c0b282b88acf18c42dc42b98a22035c21f85e10ab617442af840717220d7404483d901520eb439b8c430f56151422841658a2217842ec80b5087e10dc02285d10ac2157c335901302ca24349bc8c4b0e7e30e20b2c2b917ee06145eb85e10bb202d421f843701ae15842af816526f2159c28d851d0a2e4404aca845082cb17842ec80b5086e157402a8165120a1b3cb9e456791fe522456a45278a2217841b285d9016a10fc21b867f02d2143429385670a2e148459045678a2219fc2f081690a1a0d942ec80b5087e10dc4f985270a8a14442f083650bb202d421f84370ba2144c3a58407164a19fc2f081690a1a0d942ec80b5087e10dcb9185668e97156c2af83608e7f1c1c2a04567957a310c62584b10a79149e2ad855f2e7614442f0816906ca176405a843f086e0e4406b85e30d02174433584510f4e1d9418c90130a4e0c7c4e445278a4e05ac56d44dd8ab64dca1b6c6890bea159a15cc053021632720b2cc41188602d42ec85e100a6015c39f8bf7086e454c61f40a5814a2f9c65e836d093e0ae465c874b02a6040c2608cb5009e0e4c3a68187031a064460e8c3d173e053c01b80d927ae04cc39887bf0e4a13742a58cb702ca324c9dc82db0da245823a6c0a517ce1d2c081815306da0ae439f804119761f843bd474b86da0ae439f86730bc219fc2e8866b1802132c3a5874d1976404c585840120f24e8a39fc6730cfe014c02b84ca85730db465e84b118021cfc1b68cbd096230043a58cbb014a2f9c2f0867f02fe143415c4b0593da2c144f242b98bc2174433582b88ef701042e890bd02425b4c1f28b0a8ebb2d0c5bc8b4d0a262dba1b6c0a517ce50c4600874b06da442c0bf873e86db02945f3943118021d2c65d85e10ba219ac1b68c3d0573062c15c436d814a2f9ca18836d18011d2e052874b17cd1d360528be700821f843a5c18d0e7f0db461e42b988120ae238bc05124e512d632b92f286db02945f3819f034630740f78bc28573404c58541ef80a24eba0e5c55d0abe5b6a052c1cb014a324c10b82130e99072e1b680a5192605240e58c0101fa12d408c81ef057112d60528c930ab6158414f8716857303f40258cb7014a324c0a480390aba157c39f87450e96403c1c693c7072232d41c3849f025a0b041628c0318e1072e1b68cb7014a324c0a48039096a1dec3a28c6319062f0c02487210eba0ae462c82a5023200440e54c9d8ac2157c01f96c899071dec3a28053014a324c0a4855b0ac2320c62c804327d2307407f8119053e0772641c77b0e8a0db465b8c63096a0294649814900720a9408c8005002244e2631c0a51926033c07180d701ba03846418bc3173e30f487e809118e20934062477b86da07bc3bd4bf5843e0934868477b86da32dc25a80a51926052401c86730cd6403c0278cb50ef60e9c1d486d68ef700e41b68cb7096a02946498149201e01245e1804f196a15742af8385085a32f225ac38d073a0e4425a8cb886db0294649877b187a384c5fa836d17852fd6b628c9c86db1dec61e836d034230723bdc0a51926)) (q (ReplayFast.packedGroup 6 0x596007835119122f7cb928c8b01fa136459f851716710046048800f06a2059406d826909ba0e2c0e58011190a30c45fe8c89094210ec0c6972513f910ee00783510bc2174420484531915004626e82690716072c04880cf001e0d442ad855d03661b5400882c129ee41745fb8c43189e5cf461f84a108ad004636a816501a20244067801117ea41745dc40118daa13740d982690716072c048805d00c2017c067800f0e6e41746218c2d2e7a30fc1a084a106e210ec3ca801128111cde36a8091019e41745fb46d589ba06cc1348738871719cc33f838b09951376134816501b6034406e8091019e003c340866b188230145e48c8719922fd463a905d192a4b5c16281b502b62facb8882bb091e31741528a6a84d313740b280dd012231040b1826889bb033c97484dc8a4f003c1a8856518a24e241628bf889bb0ec40b280db01a202440678bb918621374211865708dd13760488c4a88af2d64b8893a688a70f742458b0288a3072c1c5c3a5274505960b28ba10aba157c5d684510396114c1c5445182ca2e845d684511719114e2168ba301ae2e1a228c0911722003c1a886730bc21a042e8866b08a22e3c0c184091752404c585817102ea40ac93e4451819e06945ce8b87036210b45d180cb01c6093c5cc416582ca02445c88451170e114c5d180e317322fd45cb845717122e3400783510d0219ac0b081632e222e6c96b93eb172a0aec15293ce88af02441348b9088a72eb40488b9108a22e1c0b2805d00c2033c22983d325d22e345c480fd001e0d449f5835488a7108c5c68b8901fa003c1a8942727d62e9425084da88a302445c880cf01ae03545d18b99036a06cc339866b02c24752134c0cf036905960488b91019e056c0da4091812203640b280d3170e4f045ce824f29962eb2048c0e10122059429380cf2786328a048c09102ca06ccb9b87388123034c0488269178a003c0b281b317a215842ad94c91776159401f80cf0aba0ec42288bb505722ef42bf895d22624b5c5e082c515751146069809128362f3a15cc05529ee44c496b426981a60244134841b179d06c620f8268812302440b281b1221909a62ae855f04d106c6048842302ca033c0d841b38766114a0d8c0c5049e32b20b2c0df15821ea40708c872736323208dc65108dd02965e29395179d019e19c8c94801f0294a6280a52bb6003c033820f0e72059408d800f00ce085439c973305aa4f3462b411b82364ed45fd819f182e068c5de80ad18d9046e16d93b505b65c448b04067801e081c39c855b0ac2076403340ad81d21b52033d1612e660b54658400f814a1cfc9c9875902ca156c2af800f199233640708067015a4efc9cb8361174a061c03e808307a6308ca2087370f56115c318863505023222056c00f09ba330c0b280a50e7e4e4c66480e119b2156c2af93db17da00e483f873106c20f4c1fd8ad51749019e052855b26e61ce417989f30f7e003c5d28165014a1cfc9c98cc901c21d643a6874b07a6019c61181b12881019e052873f27261d6400789f3174a1ce417987bf0e9a1d2c1e98165199203840c393db22bd003e0b28451036605942288739014a1cfc9c9875909ba1d343de814f0ab6157c3d380390e42019c39787410f2e0d84052873f272613740b2854b198233340a780450ce619fc1e983fb17460ae4054945f09ee002c0078bc9023601449f484d3099602b429e47a782ca11442a58739014a1cfc9c9875909ba1d340a782f30ab6157c9df83610f4e1efc5d183d328ce1c82228c0a50ab6157cb9d80a50e7e4e4c0b2855b0abe29fc39f80a527261d6439c87bd09ba11443a68165029e0bcc5a188050f7e2c8439080670e5e1eaca208b4d17d2061c60f4b4da7262d349cb87a7030e01f404184570c6218d41408c18969b10345f58bd508ae103c31a8bb3238e2f7a590c74d02ca053c17987bf00ce1eac5904805900a02925a1c73f014a4e4c3ac87390f7a1374228874d02ca053c2ad855f00721c84033872f0f562b549df8b21814a4e4c5d18ba108ae103c3188635170e2e64074822b05012b5694a816488a31d340b2814f05e602949c980450ab6157c9cb836100de0fec9e087bf0e42019c39787ab08a233045d19441184202a4a2f9055179212849f48c048f7f00e401d80370f7e2e223a6c74d05b64e9253fd3bf27811ef6052855b26e60594052873f2726334407093b7029e1d642ad855f198e013c4f98bb1006e1c84033872f0f564e5c1b0807d07a602a4a2f8451010e1ef45e849f3814a1cfc402c55b0abe4efa3d3cbeb030e308226ec4dd01490ae60b280a50e7e4e4c06c93e70572022c01b855b0abe41fc39887a68f83156c2ae940b0b711efe5ca93b917351cfe05297290e7d1ea606f80d917311d960a7814118111d7e94583308e7f029439f973902ca4e7c34085d10cd6404c42e875f057a577a3afc5d10cd6404c0528165273e01142ad85610abe0d84b1a8035023a577a3a6c04f009a31ca3a5c74b01491cfe04193968a4f03849f244df8ce61a042ae856103fe080412d82ea83df0f644f641658a4e0594052855b0abe2ee4a259729189e1cfc6158215007615742b08c41073e137ca628c430e9a30c49f1876501c607bc3af94b117ee1ea411093d88f5330b4937829f213507be07181ef18261cc43d487c10f7e311a3e0c55b0abe) (ReplayFast.packedGroup 6 0x20e231cc60d0c711d7641c88710f2a1e143bd807100ea0a043ae884f00e601d4182883d05ea1b3caff475d8eba1e9e18e88408f2b1a543c286b10ef61d6c427807300e200fc022807500ee0fdc18286d709ca4acc237840b10d220f4422885b05ea0d4c2248faa8f0b219c3bd80190c261d6c427803f008a1bdc41587e30f6221a42f7859b222e18dc21f840b10891dee38888708ebb08dc19293008eb720e442f81b3064621c2396c04b0e591d66434917710cd14a6302803f008a0f0c29484088e9b092c176426184ce4274130474b877614748f6474791de0a4c87381fb0d7e38da39fc65f2169129625284088c97155c8a54555834a3902228c3d728bd0af61538ece803f3a5c57b8e34803321e400c870d124e007c18f88cc803f571400dc323112d006600c801f00e601c40da86af0e1e1c3415e88d30036236a15ec62d251e0ca415e864a803701cc00d852108a2550c947813311ae06bcb4d881f0e36254c468847d08ae4d6426888c508921552325c07100ea08dca794451808200fc8b581770325007e00c870f0e1a192c00f831f00e6006c099870d0e1e01c40da8043008a25cc0d784510a6a11f422b93590d9e1b2ca0888f50af211244b283531e2d1146039807709ca114200fc07300e206d400f80772a860cacb0282bd0a6e0e0c237831f12161c660d7917a8c970c7c4ab44519182114449c40198e1a00644ab831f11a65714191889a803301cc03881b50e1a1c3c02080450c96006438c894512e606bc88c91d90e7e24d238cc70f0e1a192c00c807300e206d402080450e322524290969b035e207c38d89530a9e24b439fc5391bc6123c78e471990e201cc03881b5008200fc2f8960b02d2064a00cc62d00e2006403a80c712160c7c4648237065253ca325c043008a192c22387191292144c39bc71f23491c6622387178a421c64b4d46d58d1617c49a5464b928a25cc34596bd2d4a257c2f6929a8b1b17c4b5445879e361ecc6f044dd846e595a26cd1871e6d12961df846e88af1ae494644518256010402284d3180e370c7388493094910be289878487df0dac85543a38bea217a15ec071003214dc06342b98d821a64145955883671a6cad441b180aa01442f485dd04d50596026875b1c9e06c40d985ff0c06420c1c58e491d1a21ac43081650aca3a0c1f78e74836706c43ad82bd0bf60ae41d18e830366114467c43a3809a393c0d882bd0bf6420c724875b074a192cb288e8d1cea159443042bd809235543ad82bd1d06029607580a4857b06cc67c875b07463a340b288f1057a10ba1d1c3a3036633e40d8856b1cea11461eb8846885f06cc67c875b11e20f5c96e8e74874706cc67c804d1c9e1d6c841838b1c923a340b2896111e2159415e96511ce90e2e11183a90b1616e20d9c0491aaa06cc07242bd874a0e8c74183d71ce90ae673a8269874659420d9c04d1c9e01240d98d54836301246aa804d1c9e06c40d9c25b1cd506c60248d55036203ac74180e900f60134727875b0366080c2c6858b1d1a19640b2886a836701246aa81b101ce39040748e59009a393c73582d5067a397a0d8c0491aaa0134727875b181e30340d881b3085e40220b2c1650c6a39620d9c0c9005a00ac04d809d210a55bc1c241b1809235540268e4f0eb6303c606825704ba161c06341658c62013472780491aaa093410f96d4814b0e9420f846a80c34c1c3a3909280bb3f942078fde80230244007867f0d02156c2b0866b002201745fb818f031606046058bd3022a124421d8bb501aa01845fe8c1129922fe482f856527a1018602e80d701aa30140d98bfc80bb004402e81850122062c33f85e1032214342e8866b20264c2c623405d80220244007805d030206245eb8c470922018461880d501c62ee462094ad189501860488bd7001e0d44340855b0ac219aca6481b118560af41348bb880bb0044048867f0d02045421d84570cfe1a0408a8061002200fc02e80cf0bc2156c2b0866b031e5c8c28680a501ae03541c583b102ca53240d982b920be11440d28c2488a3003c1a8855d0eba2c2c1e996d3217a015c89b8057001e03f4248835511320a9c62d4165834a3062052c67f0bc2063c286800f2e4610ec02e8bb3179a03f42488b0b07a60d540524061802200fc00785e10cfe1a042ad85610abe19ac03094c90362114408a84d9031e5c8c82f850d02ca2f2c5d98bcd1776123c1538899150a2a2c01a851d015e277a0b2c681002201840d8845109b2063c33585610ab6532482f800f01ae0e2c0d9816519b22fb462f8cd30aca0a9c9d0438b834a30820b2c5610ab65324007838b039606cc0b28bef17b64ecc5f9848b1675059600783510ab6123c0b28cc718b65cbc9e8416581fa059226cc09108af2af460944518ac2156ca64800f06a219ac04886810302310c5eb8c2b17720af42478269854e035c5438c4103665c9a0d8c0110122033c33f8681087604540c0877a80c302440308c3118862f5c06a80e301fa2ee462081b1187e0596250826880c300442f0867f0d02063c0c097230a1a045421d806102ca2f2c250845082cb127c06b80d5190e32240e584a119090186030845708a2035c06a8c8707160592228cbbf178a11449e944578cfe018433983650996059406a8bb301fa09a45e5443b807e15842af871684d30184007848f09b5))) (q (q (ReplayFast.packedGroup 6 0x36b42a181b90c2e20f43ed882b105a1e8c38d84130b960edca3c81f102d2409c0bb88c683e3015c23e8053115a1b0426584d12ca506e642e88470c2e20fc36d805700aa009c028806f07a611041dc835d108a21e48c08dad1b4a35fc5e38d9f0f421e8c2a183db06820e3c3fb882b093e06e493692a50dee0dc43b581f090f31104029887910a606bc71d4879888221141e9806b00d2068c447887907ba224e0da8f16911f01a401080b290f301ac03481b51a11211602880531089211e41f885d004e01bc4818847121a219c46f835d10f2147c47d487980d601a443c81b510d521e6481835311f521c602880531d0236ac0d1855090d701440298f1b1b42068c73948699a1a3ca41eb8f1a90cf20f4013806f0786181452c4847908e209c87c948111f5211e02b87f1254a1bdc48288b1201621fa41fc83f10ce0c8c41d48459d0236ac421c06b00d2015c421483f90ce20fc42e852300d601a402b805100a621342208e811b56210e0da96fa907f213442e884510ce20f40358069108e156c23e82b910861484471903902d220fa421c06b00d206d402b8051035e3c84b7c8d76907f210c3ed882721f2185c41f8851204e16fc987484590ba20f4434887111be21ac0358069108921c6146885d10ce156c41e805700a6148c43888790a8623f47fa8e8b0d4a128491548798d325bc2438c86710ba148c41e883910d7150c23e95fc90d320f41e1817728f1219e9bd887490c3015c02a86a50d4624ec4b685a72965111602b805308fa1112423c543108b20e442381b51089217e30083e4888b1acc26540b98772111405c841290b71a54808484b89423fca41ec05100a6150441e884b127e240442988450fb6209c865885b1aaa067ca94891690b7015c02981a310af39fc2078e8290a701ac03481b4908f01440298846909701ac03481b5109623fc427c1af1089212e42581af1e6a144c47d484b80a2014c41c8845108f15246d681a31d05211602b80511e5635e42078f2290831514795483d8a82256c4a6890f1072144c495483980ae0144b8347e58fce1f9488b4771ad361dc4b104835803208eca46480984a652ba402c2e10d0906de085952c80c306dc03042bb8d320aea3dfc0e720b91ef60ab940505a604cc09c84c326051ece0078b9d07ae328a3d5c019212e43ca32fc65f0cc64ab437c47a9a31e032c063846f08d2026c311948e839b082c0258145074207342ce479581d2477c06383bf04a51e161cb803d01c20534390477b8d6a1b5a3aec2e725320baa3adc1af163e59d23a5c6c70d9a044225ac3b10969197601c803719cd14a6b38825b209912761218f6a892f006433e912721e911ae0ab91eb2cdd0e8e16b82bf0d3259ba0d9c2390186028a03bc44908862b5a03ac49d0cba125a039c23704c501c677f8d6d081e3bf2022c62928fa54549b59204808317ec2d782dc807f00b41e29635271a102200cc019063e00fa00cc84122ea006201fc04110e1006e2f48404803300fc00c8045003621a200cc78500820064038801b00ea09fc0398957036a06bc8348eec80bb1aec19391588037006c3878878808b0064137883480870eec28a911480831c3401fc01b10f1007602e8da28037010400d9163063a20e200dc041060e14a41d1826f003201c403a801b04fe00fc0d986f3008601141978f431f0600743fe885f0bde1594a8b401da0360072020c46b0a520e8c137801900e201d400d827f007e20e434a80710082010c03b921b108a216c23884491bea0a9c7a243a3803621a2165c3d91f1d00fe00d86f30e25006e3bd801b22c61e1200dc01b05960e8c294883d04de00fa165c6870d161a241658918807f006c1d185f10c1a00fc02290df1056589c3d8851129f618ea00ec019106a437c41e401b8eba45d43d4801b0f2a1a3400e87ab0e9614443ad474b80361ea43ca868d0746589c41e401d874617c43068019003a1474867874b21b2589c45788b523e622f23d5c3a30c1a22dc4898525243d1ea600d875d0746183447088ab0d16487c288851b22ea1d6c473401ba2c6006c19188928037458c3d4882721f2581c00d47a9acea0e8a3d3d01b2ce91d7629483a30eba0c7c466917911521a2cb1347958746223c44b868b2c591d7618f875d22f20e8c4669607102a406c40e87b10d1617c486c90b513aa1a94468826f28fe43dc2cc92b311911d76462832122c6224a3adc041007e066c0bb8a5e8eb31874b7943a3909e21a41d18759063e0c8c8b988a88eb300648b18759102a406c95288348eb301142ba8323113e520444d43a390d20e8c294c01910690e8e29490df104e43e4b03832307461d6444943a3808a15d434583c3131e14441d186ea8eb31a640208043063e410c4624529ad42215a244c82b0f625922165c043008a180c2bd401985960064438831f08d745d4420401980320b2c8b1883d0d4e213c36d80710082011403b86e9036645d442f88410aae1a3c14487590ef621a42f790e1105620a4413879b1012538c23a885710a614a48158845109611ac1a984432aba12247074759859645d44209163107a1e5442781b310be1a3c00c912510b50b2e42780190db61d6c2ab868f0eba1e1441c88710f4e20f435382850a5a215c23b94e30596209c0f090e10dee1d623d3c83925921e9a3cac52d10ad1d763ae87858646) (ReplayFast.packedGroup 6 0x18b431281fe802f00e400b45918c3a1642449c6dd2421223e1469286911700ec9e248838d1e5af243cc02f2d8521c6345934a8e531a24394476b8bce1daa3a7c5ef0e9d20d604f883490db1b9c91747c187661f02435c5332c49126e347849a90cf1a2c91a48618bee5472423c69920c1046609f8118908b03fc9ef41b3879606ca3a3c3250e8d210e104945a88af14d422b483f8abe5b3241ec47f2c5520e629b96dc85f31a6417c48338d3248fa3fbc699244d1f3634c931c8f431a6499442b78d320ada0b2c04b02c91e5e29a97048f231a646b746658d1e1992394c6d90e511dae2eb91e68e9f182c88346f18c42521a319c5fb2975172e36e863289271b94a6b4413aace3e22050c5e101410d9e290920e850f00641da822d2285046607e811883730d1ca25412d803205dc9a794de816f014402b81b9086a04b429f83c9086e1884436885d0372015c0288435025a14fc1e48341016e100443e84930dee209c87c8413004e01bc1af88750d360d9a05bc05100ae06e41a0887d086a04b429f83c9086e177c30480b709261bdc415882721f2104c416871b0f621a8c2ac802700de0d6c14384490be621c431b851f0b32166c49491c912350a1e47288f711c6595c1f28475118e0a1c44a449390fa06e4096805700a210d429f83c9086e189c4999621104e43e42e5849312d9172e43e81b900ae014421a812d0a7e0f2421b86271266588441587b12952220c1a0802700de434c476840106ce1a6c1af40b7837221f4096805700a210d429f83c9086e189c1a086870cb602dc4a890b5104e43e4249901312d9124eb4d891c816f06e402b8051068202dc24989590d16245a249c687202502de096885500ae01440dc843510fa04b429f83c929520d04249865b216a20b438d882721f202dcb4d88e30892148c43840b7906e1a1c80988f71066112405b851f1251124e43e868706ce21d432d90b5104e43e4209d69b10a10d9e0dc805700a210d409690110a7d04b62098367037221f4096902b11d2014402b834100aa245424984eb129647a440a901b0dee1fc44a194b91171124e8158023004205f4815891511d21acc378894b0d1644b44a186270b2d04b62098367025a145428988e2825b0d9c20981b9205621f402880570682008c010812d02fa172c3a7802700de0d6c37884928e9f0eec8db865f119d1bc6035806900460f940da8121111e0652249c3bb11ba24a40b591151d8642fc3e58815105a1daa096c1b906ce104c43e805100ae0d04035806909d6124c0da812c8927238c249920911ed13ae34a86f08927015435386a3115a52e4476412d804e01bc1ad886b093e014402b840d00a61e840d78f291d3e3c8471f8169030a50f46f087910f2e03f409f87410e9e440408c812d08ee124c27547a190d606bc79483d71a191dae1a991e912ce15d443090b512e91bf60d08d528cbf05ac3e691148b97231c0b595f50f9a496c32f441386ce06e4815887d127e23ac20989550c42172c4a886a30c261bf2209d02b127e1834209862f0b96254435186fda186245a2e5c6bd0b2d104e00c902b127e01540118021004a220420989510c4e52e4adb44138d46586c48b436786ce06e402b8051077e10dc31386090bbe0d04a548401220a40ac43e86db004e01bc1af85cb128e222c519892508ee156435186fd2cf220a441390cb0f024a448118169082623622e5c85d0802009c037835f0b96250c48e967926f625b22e5c401004e01bc1af86f7104e43e4428969b0b964dec4a545cb8dee209c86588290d46156436d920908ee4a44afa816908264dec46e4413a4d24dec18c921311490d9e0dc805700a20efc1a084012056009c0378367127e245c1af851b0d2e404c4ac4367837240ac1b383db87b6145c289892887b72454290894a86cf014402b81b90682009c03783bf162e404a05bc05700aa011c02880531d023dcc7f78dab024e04a40f281e306ce0da405d80b686e315d44bb43558d2a404a1a0c5cf0baa10da0dcc1b906aa0d0447c4355837220f442d897906e206e4487835510890dc64ad852112550d560dc805712b6243c22389770eb225c441e805500a220e41ed8543108611146d38d810d9e15fc6d94341921e256c22088450a3e24aa0f8c51f06a63f8a0dcc85d108e20fc41e802700de07c422381b90786219ca3c837106aa104c1a0835f10a2100429085ff12e90d0602883408827217442381f1107a20fc22381b910ce0f0c013806f0a921f6c41390f9082617fc52c441392ea48744b1435587b615241aa43718302568c2ff886c86ab015c02880531a82103c71c41b990ba211c0f881b906aa238c1b883db80ae014402996f71cf90dc622388f30a421c4447b43558372217442381f1088e23cc1aa871111ee1484471435580d601a40288843036a06bc6bb4341908635da0f8c06f107e009c1a0835d108e07c40dc885d108a238c3ed882d0e360d54245965286ab01ac03480531cde068c449434183e2211c422883f107a009c029806f078651e41a0885109220d7c2058e6f0302068c78b4341907a0f0ca3c802700de554402b805100a606140c08dc1034645f20f8c83f004e014403781f106be367a0f8c83d00a2211c6d6854308fa014c6a780571b4a21140dc835103e240e420581851a72124407e813f06a907c6028885d108e)) (q (ReplayFast.packedGroup 6 0xa2c35a82fb252e5b6495143678d4a1be441587b1035e4b244c68367145e1c4451688d70a220d542f686052b5611244f348d7a45a280a1b3c367140522561e68a848fdf269443187ef0d5e11cc44c48898d5e218c3868a2f063e0c8c4e989a5113211cc3f78a1902ee2592442c8850eb6147c4f390352916274c18e89a4910b112422389e72c3e27da403c51314051fbe4d287ef0e1a28ba3f7c28d2b66263443186af113221e427387ef02d2112c4938749137a18942438a0f2da204ac1a58a2b03ce22523f7c8630d5e0a34ad9898d15821a6437387ef141e2334501868b100e2d044f34807944206bcb05882525261d54a4881a9017a27da3f7ca21035e476450141eda54a1bdc4c681ed14551e3e01784868e8f01e4182472b850a1b7423c812b100e1ddc95f46158c2a57aa2d0ca3b2e3627ba1b7c353237a248a0f6c629046e0c940fd88ef0e8e53ac04c826a802b15fc2d087ef0f1e1cac1b7801503d916960409240845f08a411782ba8ac717cc224936e802f1694b094009868e0d7a003c50d02120482001c009000e001400180170ac521ae07e93de826311f48148533026221aa2e0c5c50b8258623c3d44307ae1e1a405c55b0d2e1a123c1d1fd025d1dceaf9812e8dd704bc37c86fb0f964b02330c28b056d197e0af94448c3304ac13e45cd82d2144c94845c9844a0ada2e3c6a7025e1f2c36d851308ee13a42e285c90dea59ec413412f905a1be441686fb0d4a1a9c416967514861bac37b8a330c2e173409785150a262c8c4e090e716be490c586412f8b9a185c2e386a70cc220b4b3a8a430dd61bcc097878309ce1864554854110163f641928ad88c3320b4b3a8a430dd61a9c4e085c50b9a20b437b967514861bac51986170c321a9435387470cbe29022e6c82d0dee59d452186eb14661ac430485970c2e18642e386a50d4e198432d855d0f06298c5298889110a28fc52586e10d2a0e0495996d70b4e29744058a4116de1dcc52784810b9a235c3028a48948720b440f851725751bae3758711105a2932375c6eb14861c4441686f714c227543f88abe949b1f6c37c86fb0fe21a9457c4a43905a1e0c95546eb905a4a92097c6eb025e20b438886f72cea28cc3ed86f90df61fc459186a5149e2ab48738b3c8dd714444169675103e290c52a8aa30fb61be437d865b0b7618643758a4d15f22cd45af90e715852a8e41692c694ab20b43f84a4d94c6293488d8a54948720b43f8882d0df61444416881f0b76290c95486f8948720b437c882d0dee46242e387830cc2202c5a68aa2825f20b437b881f14862a8409787db0df21bec3f886a515ce2be48c48b4d02d62a8a57cc6190b525adc88d963b22de2aaa573c711025f20b4521881f15422be4b3a86f714661f6c37c86fb0fe21a9430c812f02d62b9a57cc6f72cea28cc3ed86f90df61fc459a86a50c322b0c94f8b5e954359e42dd930e94832a845204aa38dee2754b3a87f11545290e5a1882d14862cca551caf922de2a8a521d6750fb61be437d87f10d4a16ec30c960b025e2b9c5748a4315b6439c5514ae795ce1c445204ae78e222a8656c8aa121ce2b9a097c61909ce2d6409792c90e222702097c12f0e22292a5b7c23b047a1b9c5298a3f0d2a233c88e412f8e22294c51f8427025d2d6630c855d0a622d64b1d8a552236298a5acc6e7259208dc555949115852cce41686f71686275437384e70df616ec306861714661c44298960b231225b45998237158252425a6d189157f4b2455f4b43905a1e0c953882d0df52d061dd91b90a3a4d3259dc21d2ad52ce608f82ba94b3025c059412f8d7e189c2cb94b907024acc0fc82230262233c1e59215087a0ecc075812f010904c695994b9044607e41c086bf0c4e165c52c84c52c7a04c40ac88b5003210f24c7c5fb0b5e19621f8c3f1015e263a593c3c1069d2c863628af6963f180c37385eb047a555c01a4b17844e0c12581d63f29512bde847950295af18141aa4799aaea1e623b0c2270747055c1d1474581b6082c5a0876682334f7415387610e8a046200cc01922652b5600c948895830064b8c47e180321f8255dc0192e112a2e00c9590950b0064ac54a7f80325162535c0192465296600c8b2693e70064ae6498f803258c24b9c0192ac5259600c902c92c30064aaa495f803258424aec0192abd255e00c959692930064a7349458032585249cc01927f124d600c950e925b0064ae449278032563a48dc0192a01246600c8e0892270064a88450980321422485c0192191240e00c913c91eb0064a5f48f18032525a473c01926c1239600c935c91c300649bc48df80324c6a46dc019218d236600c933a91af006496748d3803249fa468c0192595233e00c9196919b00648cc48c980324642462c0192335230600c9194917b006486042fd80320bf2401c01910051fe600c87f8916f006484c48b58032436a457c019218922ae00c90bc9033006440c48a9803241ca452c01920d500d600c8034810b0064042489f82fe227a165c8a505963e5c1eb8f9085970f7416548a59a2a344c1ea8d10913f227c07980f501ce4a8c44d870f066a0cc4188917104ca420cae5905a913f1c3c951833120ba20ca44dc61f2b35226600c97190fed225e3719600912b393c3838e4a8c4b19fc33a867b0cda58a230ec6170d4a1bd4818915a83ff) (q (ReplayFast.packedGroup 6 0x378ca358dd506ba020432e803d007237641fd835b005a54cc19b8dd286bb197401e80391bb20fec01d8dcf17b2003ca369405211604cc6ed82e105c61a146e88573266237942ca857f10c9082601e800f006e054c1048b931a1e085e9ba926b05c251ba104c153001e49ac17081911e6a312410341db83b6062c0aa813305c200f40078037031a34bc5d58207a6ea51ba0edc15502660b8401e800f006e00ec01c810f171633a46798ced28de1a642b994070369023e01e800f006e00ec01c802f020604340478155021e2e2c6748ced0ec206d403d908103b6529c2b9877b2cdd043e0768b66811f040c01e800f007600e432e8de117b237646f18dcf07f604340818029005e00c4059807d00f60d740eb85730f7a420202fc54b0a8a1344103805f005e023c59e820905e6083410d8217021e3ccca0c8b5e821f0434087802f0d861b241b98c2f185a4c0a1b9c2e328320804a27909d18664a82104c10d021e042c10483731e063b7c5b78b5f0d861bba1b9c20705ae0afc383922306610826017820705c65064100855d0746084410c82090cce19c42c487bd1e65082601782e3040215741b982091e0d0dce01782e3213a080458e84c106e6163a1d1ceeb18661b343de4373805e0b8c100855d0da2082661b856f1d9d023e086810b005e023c10382e30402486435e8155223e0dcc104821b042e1c1c894944f1f41082610382e30402157410492190d7a05543838f7f22520864a278fbe86e748941984209a0ce0e8a047c155223e0434087820700a6023c58e82d70f7e0afc3598699113241c4198832d112e178c132408f82aa447c017807106e60824108820b1e7a31ac7b18c69011d08260aa911f00e20dcc0178f5918fe31f41048f410f221b0c9814373805e083410982171e7631947ae8c67011f1e4498184c305ca04e202fc05f02aa447c099946b05c20b8c0388373041a085c6328f5d18ce023a1b9c155223e51ac09982e300e20b841b9820b18fe31f40478f7e86e7055409982e305c251ac6358f6318d2023e364946e80e301c4047821904163d92047c0711eb2083c7c04071841a086c10b8f5e80bf15142a58b59093e2cf425d84c3098251ac59a82e30266017c799824b20ae56c419a405f83c2017c2a58545073a10fc5a18f031dfa416448f857d1dd6084476793250482096c6b6807106e61e2c39e80bf25b6023c68181891d292d0e02f854b0a8a0e741098217123e3bc477a8ecd264a416c120825b0afa35ac20783730f161cf405f92db011e34040c48e92923f194c125891e966b51ac59a8b6f16be2d0c09982e10dde30bc61686c90d091bbe105820d186e30d477586850e0e194c3774b4396de2d7c5a1820b041a2d325a1cb6f16be3b7c10b8b431db92dbe107821b1dbd2d7e774820d1e0d2cf65af8b3d1dce083c3688f3896bf0b8c5b78f050da23ce410a821916bd2dbe109821716bf3b6477b81bb21212d669a8813502762c7417282e105c62cd459e8b59185e30b476f87070436085c29f8ee91dba13cc32986850ddf1bbc3894b598416083c1068f07169b3bac5a1c65320092cf6782820d1dcd2cd6772820d1e051e160248cf51cc639b473280890436510c397878496670bbc0594b1582b229fa4abc29312ad2c3623b878295f300cc9b348059c3e3a5c0d18d5a803f007c0d0819f1a911e1e25588048aab004c2aa819f1aa9004e75085551af1002e8a7848f0016004c3c3472782921c9a229c3dd0916114c0958aa495cf278c56595ae8feb0d3c47842338dbe08cc30887f52b552b661d584709597277c26989e08c6f17cc3d8879b07be595431b44978d02125a563c5451e612b0e93190de8033014400c4abf837a075a558c5e10bb210da556c531090e53b40c8834708091cd601480c4876700e439a411b8766046a554d30326a12a8e25080fd09b52a160b184e48af75cac7de4555834215520dfc55b0af6560c01781bf22b929966ab8e930346386a531c4d320965882530c62f2ce529760e1820094ab26ec0958a0c94a7048c74f819f0346358a527cf1707ba3422526d19d13ce0e1a525c44113f1292629d8fce94871a9c35186a51561290675a8eb707ae33ea221c449088528fe0748084946328c467780e119cd28c606e80d91bb90b9e029805505cd28be2cd8b14945b1a3c8924a218d1e41042774a19837e0772221c44313e9283e2b281ec80ef01dc5658447158d280e2eb85cf14c927de35885a72cc527ce78a85651e11279e01880330539274e71481a31ac926f67e38fdd0aca3d52431c8290ded168e2b2839b0b45201e12c918f0bd51fbe34c828d28f507b60f68a2086cf18849b841ed94061fbc51881ed14321dcc4f3836713a6201c23b812f0f9613a42e29679145e1866302852f09d507b61b389d30fde28c40f689e7262618620f6c36713a6218c0f689f3145d07b61b389d30fde28c48f48815203607b43f889bc910b04bc3e591c086cf1fbc5188a2113ee28b4b3a882721960d9c507831f145e280c44292af143127de38889f694571f2c09749a5851e0762444c4490eb51fbe3868a2b13a6222450c8a3f0fdd222651788891456274cae98323134922263838888947f0c8c5174a2b8e1a27de18f8a2e931b0a3415b4619941e0d9e35286f910521ee41b389bd0c32280a1b3c49f06ce274c18e89a511af) (ReplayFast.packedGroup 6 0x2efe5df8bbc843f087c52e4c3786720cec7c04b798dc604d492686bb26052d365a68b788f1705643c542b1a85a0ac40be4c338896548c0fe4c3194be455a617c62d04c930b645a8436985300ac04d938694f329e42248a9295bf0c9c56f4c2784de25ea611cbad2856202a610cc211e191f663ec863a98430ce47d14c0b98163e2260fcf0d183b30747c24c0b8c6a302a60ec33d1f4530660d795b8982f305c15182a11bd52f0e5e18ddc982f3d2c1538dfc97d300ac5f44c15809638ea5acc039007a00dc67640e39bfe0cf45ac40d981b2038a609c1a31b2930460cf8eb496f32de46dc81431ba9303e027804b1cf129c63188a75088e29c2606cf8d18170cf47d44c09a5be53ba3c3c7871b69301e1c3968e97b72f6c0a0814d1ca218d47304bb19762344206cc0df01b1038e06c80e301b63422602c039007600dc6744c03805a54f2600c30f0d09070eaa6906503860b7c14e4bd39d96067c746463d8aaa18f45e98635179d2ed621a83a717692ff6b9381ec97f3003c6478a0f18a52fd678a86351e192fc65ac8ef697d70efc21b4be9805e05f203bc077088627b4190899897cf175cb5d4bdb8282053472e4bd9822a22aa5eac55f22cd2f4e3c38d6697a3061415e4a4d8dc6098caa6870114992f3e762819f1d052f3671886351c852f1e77a86351e6d0e8e1d18b5e9627012c5894bc59aba068c7104bc39dc63bfc74e80611da52f0619b8baa977f0ce419d8f7a974b070c01a43a3a0f63ccc1d18ba4977b3bcc19b8efe976b18ac21c8ba1886a0f1c1c34b9b80962e823a1c0df0e851e4e5da879296bf2d7c6ee486590ca1d0a15ec2bd17352eee0cf8ebc976b0cf46ff4b4d828e2d325accb591cb121960718864976738ec6ee8ed302323b8a5d8cd290c6a34925d7d49900692eb650c81dd0ac21a125afcdd30c6a37921d1c43f074618d45af4bab9dd618d47834ba78c6a3b6a5d2d07b0e5a38ea5d0c04f009a3932589c04d0092350a517ca2f16252e260258b8893e727cc7684b9f887e41ec1cf839128423c9215ec2a305792e6e6ea82a11b9d2e4e19c94c0971f039c5b34b8daa4a35145ac87071b092e2e2a58f9c813f0cb404f817c923f175c11a9276900b201448f4b89809235025c3c62b2b6911466808eef08a235aa5bcc149028e04fc719478583461e1472d463d8c7a1c1c3c94a3f80a228fa402c8050342067c69848059b72069469a401f803e20125b7d071293e0cb25b1c69906021b5a06ccb6301b203846894b639a02037477940d196c6034406e80d719c5034668480d11ae92d8e06c80e101a633925afcef31df238c41cf872c96b3068c6c547619bc61d8469e4b4d829a05046de47938aaa29923a1cb630f26361a31fc7431a6d18f600f8a648b7718fc2dd863c968709bc4c444a5894a11c24c1c26f13052cf61378980966b0144a01842d0fe92c7606080f8958f0a3c14888f1069e0df448d853c8b2f18a42cb456b8ad6181a3a2c1470e89247e6998dc9034636da44cc23923460992432c0d51ae920de0d18e248f23297482d90628f171b8c09a87012605000e00183b28efb01543be478783463a323bec8f1006a06ec8314761834637123a2c14b027e38f20a7c141029e370a3a1c1a31b7d1cf613788368ddf03ac56c4589821604da2b9d451026915be12d832c898b03c4238409f813e09921d1cde50e5a390a104c5ff2cd1076e34b903c811f023c0ed8ccf0a961b4c66b41db99320ce4047cc4d011e333c37185db0ba61b840ed81530412335c1e9854519ba060c0c6818f184e2fc45d780ff01ba022c05487310e864f7c64c86d10e264ad432c41db83b61b942f285d30dc2513466e41db8dca17942e986e10a62063c202415382c65112047c153223e1b843718713011e054c33d8671121217942ed85d303b6196426285a91576425492582098dca1b84585853119b9076e37185db0ba61b8438986cf0cb1023e04781538cf619c40aa81630991023e2f285db287210e202fc08f03b6017c1048c4b26ea040c0a994310f0e49aa17bc5d10bc21012104c08f03b631320a9c2e52969017e04781db0412064404781db1a1e040c0a98373011e076c798805f1dce013406e8f31073a040c935946b05823c140a8900f21361df414f82f686e70b8c0994209958e3cd2103cf05066e3bda0edc10302a6447c935818b28d60b8c0ed818d02fe081c1ce85451a5e3ef47bb8f9f1d9205440268744840f3e7419b8fba83b749ac171810302a6422c0c59351223e014c0da817f01ce23041b9408f807200f401b800f011e076c0aa911f040e0824081943124d6422c17181b501ce0dce10b86e70bb6179c3719712842f426c34c878684134c3401e800f006e00e40878b8b19da0eb454284b709561b2c3424207840e043c678420782aa003c081926b05c2062c5d382071a59076e0478037007a076c10b83730412342c0c88f2e8413040c01e800f0076197c25b84ab2a061a641d181911892082476b43a38d3200f4007803700762e4c1048cfe86e73c6c0c88d06842f076c081808f007a0dcc10b8f1d281a3c621b9cc4d281a311210bc1db0206054c01e800f06e6085c5634373820600f4007803b0cbe12dc25584b12a063b641aec69904130ab434241db811e00f4007803917b2377c6f194512819023e01c84d10a8a023c0ed82091bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c088960884c718c403b86cf01c60ec4828847108464bbc14092e90da65c043c594150e0e18ac85084df18fe4da40eb88ab17a2309c77640e380ee1b2c828863125de0a0438686d30d9e5c043c594150dfe1c1c29b862b0dc6038c09b818904c610b404c91df2b6208040be8111298a0bda131c0770e1a1e2c0718137077e062436590510c624bbc14092e90da61b3cb8094150dfe1c1c29b862b0dc630f421b8263170e0fe43c2875c84c71b8c0888adf214220cc9b481d7163e07f49b98785176641ec22840e380ee1b2c828863125de0a0436986cf2e021e2ca0a86ff0e0e14dc31586e30f26038c216809923be56c4100817d16f20442100c6e315aa05bc56f823704c6080452e8cc081c70efc318828125d21b4c36786ff0e0e14dc31586e3187a10dc08883a70806024c0be84df2142038c9b987f5115730645c6479380ee414431892ef05024ba438686d30d9e1c1c62c478b8e0e01dc82892e918921b2c828863125de0a0497486d30dfe1b8c3c5971528511e2e828863125de0a0497486d30d9e1c1c3ae90a50f1618d460e478b9d7e067c736475d97ea3bb232ec3b109c90fa627296f507470f241df8530870714ac243429d80e22d3432e8bc281c7180c2bb9565157e0fa2064c793002501de03b943125de414403b86d30c620a0406480e302fe47140a9cdff066e2fc2071d2ef20a201dc0af86d30d9e18c4afc8281019206d4649409f865a027c13282350a1101de37180c920a218c497782812bf21b3c36286d302a601dc3ae870525d2505414e92d90312038c9f1886507460fa412a8b9e813f0cb4132809f0bc6044214ec0c925de414431882812bf21b3c36286d30d96054c03b875d0e0a4ba48e2819d0a56038c06c86e31e664f8c088829d2b6a300c795860307f2121c4d28bad174d0a7656f83290706080c7958b5f053a0a8c5d5429d969a01c432e8f2a80ef054ca0a90510c624bbc14095f90da61c340a9875d17364ba406c87050d961b14367970101921b8c8e2819d0a6205dc27d817502e222ac34280772a861e2c5d8829d053e2e4c5a68f3320f62f34795429d83860a7452e823504c91e2e31890512bf24bbc8fd858f14ba1e2a03bc70d065a4a8c03b8bbe8ebb054ca0a875c9737024c059475d8192167cb38862d25de1b14369875d04061b3c82886310502054cafc8c51238a1e2e5c98b9e82a7414431892ef05021b2c369815318a22e6cb8a878a973703243678c5120a218c497782812bf230345cd4bc1865a08fc14a9676974f12e45a682bd19092e6e62881928037175c00d445196b203645a68b5f17123ccc5d58725190a1cc414f82a508a2077c5d34b79a98a32ea3fac865074518f6205802d078a48da0a9c63d20a218c436595f9019259c42ec8b7902a62e6c96c87f4973718c482895f90c7a0324b3886cb16f2054c3168c0b25fd054e0a9818f25fd2de6b3885d90bba173c31890512bf24b9c20092d902a61fd65bc801e8c7b414431892ef05021b3cafc80c918a2064c03280b3005253e431e44df934a1f348408c7f24f20a3c1f840c981921c1c36786d320a24ba48e2863125de0a04afc8c1f283a1c1c5e08635171a2f0431a8eec855b1f8428187f4826f13dc29840c98d961b4c367863120a257e438186ff0e0e1b8c26f8c8d02be197c27291f519322c8484780c9026e1a74a5292968193057c272835920a218c497782812bf20ab4064818d183d0ab698b863120a257e432f8c9902be13941ac92ef14fe0f4c14080c90322063429580d9055a0adc52e807117362f0431a8cc317b631ca661ceef141e3b32156d08f055a0764660c685197f00cc24340c9a62e197c828863125de0a04afc840b17ce02bc0c58cb70192007a65bc26329fa32da64cccbb03220bda646c4df193214ac29e465d81b219746464c998e0e1bfc3658c512e021b8c0ca853d25b21f8464c44dfa0a218c497782810e061c1c26f815f09ca47d49749431003e032c063802918524c5ca8144dfa0a218c497782810e1a1b2c36986cf0e061c1c3718cbf0196031c016802b005208e47d69433281a098cad884df04ba0804303931723fd32fe6289051197e503401480b3032532fe3838c51003d32f68c6850e997717442f08400934b42044d282b497b31a0433f8bd8997323c48404c21820658ca606d2d90c792f066108c0d17823be25cfc0711bfe2d345af88651e562e7c01c82a3179932de52e82b6996b0a9c1518f40993350a400f449d893a3e22649cbbf18ae2f0477b4c8f9dea0cdc7814c8d973e2f32642d07b1799320e1d98d08979b2d7c5e6804b23411fd60ba85010fea1a12209cb0b082531ce9f88c73186d31fe974819c98e70e7c80643a396be2f1c1d184911e3e3bbc31a8f1698e30a3c15d4c6d809e012c71c4c6b80e22e6c3924bb1807a00dc5d84c6794a6389a632d4d91805316629b8c5898c707f4a314785971a1e1419e8d8c870747d4ad8954d070600cc0fe463d8c7a004a030cdf71e8e3ab47be80611eb5316e072801e98b32c2c298841388262f1a0ffc1bb03fd302e1d684e502b2302a62bcbcf17a618d4629ce59033e3aba628d05125d13126a0d8423003d302e065801e8827104c6058fb4978f2f1c7944b7982b22de2603c55f0bc2301a622c55f0aba17841c38c3f8c564c24b47449d893a366261ed3951561) (ReplayFast.packedGroup 6 0x313a3d3c7a70ff9094e074918d04a50f061e08406976f3c4cb6f8ebc87830f04aa84247848e09442f54bb59e6a3a2c0d18db08ba7174c2f28404976722d468d4bb1976235cc71c81a51d352ec65d88d5f0346388a5d8c1a1033e35324e9c55513a6004a5d5c3bf23192e9e1df968e92bf58344af4b5f8c0654fa586c47d2071293e62b8a4e807f02bc01f4a53a48e294a56fc513161915560b485549443146451042578136095a35dcc3d16bd053e35d8ade828f051c0a74ba58782583a5cfc6212cb92a2e0aa911e907b1e5c54541ff843a07fa3d5c3c710790b9e17387aa97275ba428541cd807607324aec6e512b924b6372892c91eb17a447a4b8d8c0a1c4a0f9c1f305d9137e5ea84de8bb7176c2f2843c8a37394c75481a51b090f6e1ed891712b2146c49f4b87875a51a2333c6672bb12de621a916916bf17842ec8438969f39fc746857f1c9d2b5656a8ffd1a5e0f5c7f6425784ae41f231cd0b5217218e2434c14d0282397a3c5c78b10d12cf668c83d907ba3eaa56acad51a4e0f546954ad587b20f747f24abda6d648041744a4f9e723bdc31a8f2a8f171e2c5274a659f6e0ce47954a5da99e0cd24c3cd3301163382070c26f130d034e07080d31b59294e9928205051e0ada526ce01054237b2462c057283e0df45d248aba62a18ea2f7c5ef03d921964d281de80e301c479a47878f0e3ce241bcbd31e711fd66298ef68f270ec4205478b87b20f546834785957e17aa3b5c8f120c51d7667b81a319c91d0e12d91ce8e6b08d45e046ff8a02539237ec34b090d0c1603d83048cbb0d1c24345ada862007a26fcc2328b911460e081fc88570f0c924441b831e546a209ccb51be20a846f343e98cd61a0433f88c4874f2af45db438d8e862192054c0a9071a068441b438d9ac2067c6a743839d6e36540d28e64853b35ec75181a51c85095621596ec840335c45e281a1033e352a0e5ca65039606840cf8d44839735ac0d28e30827b56e45a18515167903be72b8ead034a3622071ce572a123ab2064c0ef14b102a671d8d75034a3a7203bcc6714a61bf474f40719d92067c745405980b2057c32e80592862057c03b863100e2041409080c902be18ac27296f5079202a2064c69920a218ac29b87070dfe1394b8092ef0da647d41d3828101925a1c050843681931a64315908d04021daa038c70d00b2057c03b862b00e20fa4ac480a982be18ac37186c50d961394b8096f50bc20f1c1e5908f15ee23c48ae4071a0a21c3402c943102be01dc31586e30c6214dc38386ff0cbe1b3c0da84e525de1b4c1c691f5074e0a0436580710a6206441e983bf2aca326406c8bb1003610dc57b9317196e080c06280870eba2f6c635873101524fc2038c63125de0a040af84e5074e5c0432f943100e20efc20588df19322f9c21b8af701ca4c5c65b40718c624bbc140815f036a104a02cc0770c561b8c31880e3019201641d8807120a2139454286d308e2505c80286c50d9659c409e97150a5656d209ec3bf0c561b8c947830f0622477c83b919d087901c602c83b10192038c03b862b0dc618c482884e5150a1b4c802967100e2477c12c819d2e2a4baa038c0770c56038c02c80c9027a59c431883b120a211c41df86c50d9e2a1463286e3087a072ca31825500e104f602c83b10192038c03b862b0dc618c48288a8508e21b14b3883bf251e0c448ef843d039601c6975819c80b30324a0a80e300ee18ac37186310e1a414414e83e925d21b3c3698081027a401436286cb2ce2016415e809923be550c12d82592a9a301c088817d079214ac0c48c3f28d203645268b59053e01c45df8c370c6a0b7e19c8f7e80e301c46428bbc80b318ac9ad928f00b2477c8c1429da0a2032407180770c561b3c36286cb2ce24ba414e8c65057a477c12d954d2d1610cc1e480a0857b4dc40508438853b4a3c8ef91831191032607180770c561b8c3189051053a0ec4238970125de4ba4272967102b20af41f980c905be0e0c0618bd9100d0e0e196938520110b7e31882810dc643c48048c4b1832314a064c631053a0ec482880e309ca0564977828125d21b4c06442bda0a24ba40cb429da0a2038c03b862b053a056409a924d0062550c35d900705c61cd421a8bb5074e2c542d69462853b414438680e300ee18ac37186310d9e1b4cb8092ef25d21b1436596710502106c1f48081057a11441df918308660b7caa180c304b609645ec954d149a518c1f58b4f053e00cc0ec8c5705390b7e07180770c561c3431886cf20a24ba436286cb2ce2106c1f48081057a11441df843323060cb4062802d00525a2ca3182df07064192228c62b0a624dc40328192857b4bbc315935b21e201641df918308660314016802b18c5016631586e30a6231149b89009057a0164303441b80ee038c318870d20a24bbc14092e90d9e562462b930b178d100e3a48c32857b18ac3718bb5201203142ea802d2dea5a2c61f42638d060bb2071c0770c561b8c26886310a6e1c1c37f878b282a1c34828970125de1b3c36992e905021b2c071843f082e106c21183b108e2098c28883ed07e655944d281df057a5c545c342bd82d205cc0b790a126d200d41a78473057a2e34adc8b432362153215ec631057a3bb48cf95b9168644644ce426380ee1b2c82892ef0f161bfc29b82630c620a0497486d32e2a)) (q (ReplayFast.packedGroup 6 0x283450089e50683183435290c283f729ac04f81fb07160d54302937b06810e2e0fd809f26f6001c38883550c0a1b8446b833121c60f540ce891300ca4ddc4c9838b13a10f568718171030a0f54a6c83611a463f547e38fd908a639aa1ead0e302d21bfcaad83d515ca2bd454f812b28e20ce472d43d594520e2e36f8a25141a28040f689bb2cea11d435285570d1e0a248f241fb800e274418e89a2800f027c00381fb07b20d5430285d70baa173c9bd86e10a7e07042d2838b09be1fbc46b81730b122ccc262857b07aa3cd22bdc5470b460ce42bd45a38a8e0cec7cf41c19082070226fc2692cfd1316798900106760ce44208f9d2e563eea1eacf1d1a1e114c720438b8b4a0e2c0cc819d02de04821c5cb33098a00a426f41fb94d6001a093c60d1001004e224851f14c5001e04f937b0dc20f641aa85cf0bae181400386ed0a7e004c60c833111ae273418e899e802714fc0d78c191e623cd4199833110821ad423385a5286a39042508f23083e0e9400992f3180609940fd8386800f027c1ec8007142a0d5430281af142227f44f0860d0892147c59b400786aa181400381af141227bc269851f1e5d001e1aa8605000e4dec093816906834fcc0cb80652862007c0fc8330824f1a9437c882d0eae06bca3881a70246049c0fcc28b05f64a5c35a961c824f0cc44d889b50a3e3c42003c69506aa18142f685d70baa173c9bd86e1024e4fcc0cb850d28f20194a18800718b640142d2815d04ca0d041c59318824f1a9437c882d0eae06bc0b48171034e137c093836303f2134c109c9cb063a26720fcc6f9105a1d5c0d781690352012438d8f0f2456154c7988f190662035c2a18501007a0f541cb86b505b210340fc8bad1e02166476a8337042618e489a44df80fa020409088c887b31c4404fc71315fa29ac04f41ef846a5a7a04fd5ef15fa29ac04f416786062f32057d573056d027e04f8c53013e07bc57e8543035e0f240b38699015e0f640cc819700ca047c5c943d9835e1b940b8850107b21b1c36896e12ab631cc0fc891300ca54eca9343d9991e194c0fc85a282cf06bc2a1809f03de2bf452f970f0b460ccc198916f16ba1be4416875702ce06640cb89452136019403b41678c420f2420686310dca05a40ba850102ce06a405a843720660f64a998c8f0d9a0b621eccf1b1e52451468641ef813e195c2a181af08be11842d18c8f05fa0cc20e0cc671e6902be2ff95a30786100431080af032e24b4a1880e500ed02be31080af0bfe0f0c3728171030a321448c8bd326e61e5421b409f95fa29ac0f7884115fa07bc284802b0dca195c3288645035e0f64a5e935908b61194231906f0cda19d498c80c703820bf404f8f1287b306bc3288c932b0e4912170c46508c60212112c64518b107e6632833083df06bc2a18afd03de571c6468167ab8e02bc104845b0bfe18841e486e502e206140b38c8517a62464a42969682cf1404ae3818502e2082422d85ff0c420f2437281670ca6521421b96eb102241e480e88e1284645dc0fc84de82cf08245e986c30da21b2457585af0d0a318c0b3944b05c2279a0f7c5430c422bf41e486e503de14340cc819719261a0c33a8c5900ca50c421b801f288e0cc42ba82fb2c3a4a5a0f7c1af07921b942808171192632640f792a306623c342a28f0e83df18840c2955b03de193c32994850bd655cc21b82b7288e06f4112927683df07bc2a28bbe83df3c9c68581ef07b2148418f8ac89933195c328845f08c22324ac3811f066202141808c629927297cb2341ef9e4e07bc6854c8d832e2514a188c5b8666316a642c6d10b6e16bc4d24c7f8676323a635c03b009208522d1d53b18d63c4210ac2150b4531ce372817105660672635cfd31f12152c32b8fcc98cf3ff42a5900098cb0b643bd4c639ef20cdc776484198c621047984c638a8e15247fc4afd8e26318c9858afd0a7e1b9c79a833b0672577c7ec8f9f1f7a1a6417d83030d8e08ac9828b491769318e985853f18a5316632680f114b1315e866935298a7400479a854b06763ff432b8f9e988b134c7f94b45835e51c257ecbd9168a2b749858afd15d22bb46228acf189328ac8e14c4595fa1c4c57486a515da2b8426994f11e5e2b6c19c8fb900b63f4a5a2cadd17b24c2c184c30916aa2d142698c3f8a7e4002184c7eb0e2628f423c831d0d4a04bc3c187cb02d20c243fd91c30332065c2e295e91356047408f89ed015e2bac5038919187b1a3c0f64bd9863e273c18f89db139a5ab44e54aeb8b6a2f6256ed5d715ca2bd45798aeb2d5a0c7c56e4c338c8a30ca108c2190422082c79f4b79acd62de25d1c6452a350f7600783dd07aa2e8a3d4c0eb0f5130de74595711d9130ce32685ea966703c45994baf97d2300c0858bae984738746ac81a31d29253e310843c8f270eb43c9438f801e0e6c1c78cc6922f245c4a7835311d5307e0288057086930760fc8034983306bc7894275916a10e2054c441015109ce139827501090cae1959316981b06bc6064825904a407c4139206981b14842a7871b2579302e35395e0980f1884a9c843297eb1b6c35191e50ded2f6e3678bd297b317fc2d78abb08ca02c41e04bd5a5ce19625e9c5ff2bcd2f462898cc4979b0c040424bc788ee45548d24bc5a4161f4a4c9c9932a4d2f0e351922a978317d40f64bbda716) (ReplayFast.packedGroup 6 0x312a006c70f2655002e0078351072e002c65d9391001a013460d83dd160e122c2488bec809b003c2ad89170fc2174464e835501f62c2c5cb8cd2801b002c885800f06a232ec33985d90bc617443358c67032a2c2c386871109d601941168be3074e0b6c16b82651085002e08a800f06a217842e8800b19aa13dc368800d045606242028ab1026e1c34388827929c20904068867f0112150420680bf0e761cbc053400d801e0d442ad8bd71861002e08a83970ed2003c1a885e10ab617442ae85610abe002c0c4840503d2245c47085310da21c445eb8c5904f2401412091d70582003416a881319621ecc517400b872e003c0c4804d06762f7c6448c8700162e6208ac1150456156c2b08193299210ec34090630bc62f72558d3ed172110ee38887dc822b1b442f1868108760c640c9811517ae33545ca852d0a5e1c340328a318cf219ac29f8ab10a8119fe5dc8bc90a962f2a21dc6d1022a2f5c2f1868106320b6c5ca870d14620b5c5f141158cfe1a0408a843b03252f5e00783510ba215845eb4c3197f20cec5fe4bf78d020adc5f7443b88760e9a461c73911865c525f7c5e30d022f7618c8a5e97af089c93b4b97a29e2fba5cac68120c6297e52f8c3113551d963b28bf6809b0e5c0078c43188201345eb4397801e0e5c1cc8cc8946317642f1914910870cbc5f1400d801e0d449e39161001a2e5a3b4d3db27c107a600780911462310c620804d80162e42006c04d001e00f439087230e5e1da40f48843001a3174a218b94972f003c5cb8c7718ea002c5ee4c1b801e334c6658bef00162ea2409c00f06a2329c9d68ca30f66204c61c4be3801e329c5f193b1183530d611482b6985730ac5078c4e97ef310c0a28bf697f701340258bfa960718bc5814bff80de01a42384141828230d40a18bf6828305040a68bfe98db1b042a484bb2111151e2a38fb28987130c25d87f6981f013c0258c0f18da152c73d4ce3a28e338a672c5fb210531c6b5f8c71047d2c362a08b0d0a85338e29f90dd0a85308e6118ce31ada06947194ce38342067c6a342f185e20baa670c6e705be193c2f54cdd81ea41b2215c42b086d336685891c903ae00cc1ad4cd78bfe568a668d5cf1925333e114961303b92c262ae86e507922c2230fc61f0c421502666c6c105d92afe55f90b303bd2ac62608ab10f79331e24e8f891ed63d4c7ed8e691b323f4c06a81cc89b313640f64745840a5b1c10144c9898e132435e8384828f051c3a24cc585360452633c00f17de30949d88cd2845b531c11687dc896712cc8b44a7181d629c23a2c74518ce05146dc4c27998a309c7fd839b1fc133161ce8cc494e3107c5384cc5872e0e7c7f54c2787320e847f34c1d89c613840424bf58b4e076a540c6a7229a414a53acc2713511f663ec8a7494e30e9423747d994e22a023a3c07b0e8d1e1699982290c061e121f7c6a907dd16c63ec855086b31a5c2d88358929f014402b894e89e31afcac6941f06fa30720dfc697037d11b6278846d0fb518a631495768b5715645fa43798c4e0de42d595769987055c9824cc186a2076a65bc6272a25224e414882724ea224a178d4ff05e132d61e783cd036200d264cc6b10d2e4cba16fc23704ed081e16f820699270f0c9fb4c8d84760a640e24c859f4e39ac1628f6c98e72a7c897492d925a3c4a633c1470e8a377a00ac20f00290bde007835105ed319611e80a28dff169498f411382261bfa58cc3d916310c169f785a5060a11c262dc22703ad3166340971120c5314e040807908dd312ea77972b045b08b436b49e793ce3c3260ccd991cd2069475d4bd9aa763e22420c8411e1d2be675c8e67034a365a0dfcaf9037d24865e98b9f25c25702422c1bd29911d9e7638f9d1a5a38547dd884512421d9a5afc35f16be40925d0c04b009235423f7cba10fde52aa5eac5d50bba19625d0c621087252ac2d48ba0979b03d482e4bbb9b363af40d28e6a95bb2b744948add0a3e23da3a6d3550d6a1d32334c6691f3d2e4e14a935495fb17fc5ea41f38cea1a0c0f94ae59fa23d3c5078fc095c31ad42a44add8a42148c4714acf828a052c6df4247848e0cca565d2e5005a515a16fc33b05bd2b261aa871295870fd404783ea925b24b45dd8e28953f175c2ef8658950f1b1c36681572869279e75b819f1cc9264eaad810726c9251632b8712925b067c73548a7886203a432782549083495475c48119596112450284d3142120066cd8e6b03463c4a3f7c3a90869110e4f28443144917d62fa95ba87fb0ff47e147959fd2400c2b28f568ce319c433e82ea8ddb117c23090868cd33e742a38ef68b4735f472481a31db1162613495cb206515ee33486710dad122636486c30d090e2e244967483f70e2c0fd85450a8e3c322a4c699264d137e7e18fd7141e3d42262cab309a62aba228ca430df10f6634586890d1a2a1a1eac3ab074a0d3a0e8c1d1056d025e2f580972d7d0e2e0fd8fcb0a923c3a110c22108a10c264c889c3158628d20fdcfd31f9a152c788409f8bae0992003c0071582027c0fd80070cd617448098adc83f7001c56080070cd617448098713013e003c1a88bd903f6281c65d82090cae14eca97833b189507ee003866b0ba2404c04f8bd90aba229c5ae8b0b06122bb456791cb15c1027e3f08007813e001c0fd83550e2218145148a25142e))) (q (q (ReplayFast.packedGroup 6 0x11e484f4aad8c4210e2554d26902412a8e34e8b3b252d2a1e35a8699108607e2540d025101529b618f832314d9133693593412101091611885df0bd213341224a778fce1f2c416967494df1acc467867294b32d0c50d4a4f813a1582522c6e10c0206fa4c2c26f1309097e8da825f100d28c607591c489870ce4540400b8016130a517c00b18d9190e0058642941f002c55f49938016338a4afc00b2b4924d60058ce08f0b002c3c244b3801612ca489c00b1985032600580c8918b002c56142478016091a453c00b114d230e0058a8686bb002c1ae48c180162b82450c00b2cf907be00581ee9133002cb4f44898016122244bc00b1865152600585489127002c9b248918016264a04bc00b012d0896005822490db002c5d7486b80162cca421c00b286909560058254842f002c10b4573801615ca409c00b16dd20260058898900f002c403480580162aa23fbc00b14b11f860058af68fb3002c59047c180162c7a235c00b08d51ef600587bc8e97002c3a547b3801620223d4c00b10d90b9e00582e68f43002cb4c476980161ea2169c00b05a51d9600588968573002c15c47418016556239dc00b2cdd1ce600595b4895f002c257472b8016577238ac00b20751c0600595d48de3002ca4146bb8016554a342c00b20dd0976005825c8d03002c9fa467f8016524233cc00b0de119ce00587f68cd7002ca1746358016504a088c00b022117ae00594508553002c15442d980160b62159c00b0565178e005946e8bc3002c98145d980164baa2e8c00b0f41170e005933887d7002c1f542ef80160bba2e0c00b20111596005908e897f002c25f44a78016129a2b0c00b0bd5157e00586848abb27ac87089b08ab7224c82942758c5609d2294c13b027200a403c80c68a4f002c3718701180112d60168033079a206221dc3c91a35101618f96b487e30a2c17643e9900a123c10043dd84de0cfa1d4c2c10256438c72043a7a68e5b2a129c7150016094a1cbd23b1e610e561e4957e871f274c9dd8a4e86df002c146936510650bde1d4912a85b7333c0eb42bf8a2e315a156c513178d0a1e341895e849f307c5d9422d8dca0ab210ac683158d083634c893483d32cd4063414182122ab208ac0912bd103de61491d281a31ab4395403b80760852055c3fb07e102462e185c0811318ac29440678cee2312026c3931545011e347836e802b0e5400a401182aa4c7a007c52d0a81002e00788530015003e008800b2642003a008c00b001e03d4008873925721f02008c00b179a003e02697110016011c02682870022019c3f0800f06a232ec2e8835515822c2c34082b7001e0d442ad8c9719be3184b8682a114de2a5a026c0670ba20d5400887e1001e0d4465d804c80cf002c0238163223e002c0c782f7031a003c1a885d90d02156c2e885610da642040ee8be10d9e19645fc833701564ea453b40478022011c5608066809b2c2c02640678ba20d5439c800b0d02019c840939d1729019e2ad856102fe5b3c5fb404d992e0cdc64540478d020044005818d21021ce45608a5f0e225c7a008c00b02c200443f0911f0da2003c1a88cbb0ba20d542ec865915922c2c655870719b50046005818f158206340c186d10d022f5c8318a5f0e1a14b4339867928c21efc1f482bf146232b2005c681022a02440f481150122002c367804d00aa034402b838f001e00f4023805300220504390874124ca4d2402b805500a61a042ad855d2e220aec5f088911142228c2938a45193621ac5f9404d8122045434081e90ba2019c1aa800b009a0454007835101120ec407b8657094a06145f7408980ce17441aa87e10122003c1a88cbb0111019e04881150d0207a403340d181a2086c1078c6881a3326c1068c7a80cf013400581150122061c36792d5213603445de800f06a2156c19c938903d9013604881150d021744b8882bb009a0d54033404d822a0134005824f0969013608a800f06a208b4026824f8a5e0b6a033cac114bd013604881152e222f8434082bb00160b6c3888279072e093c35d87d900ce013216dc11501220b6a1cbcc9118710b6e56097110d020aec52f422d9976244a0f4d711056d0576617832c822b002c3699714817f4bbc140404d8d020aec02640ab992a31f431a8c9a81231b4c00540899616311c19c8c968017002c461404d98824e043ec400b801601349dc86d10ab60344b9b8088809b002c9dc815d001e0d442ad85d10aba15842af804d020a53d414f82fb26da024465d939106aa061448b87e1006a2c2c0438ccb18c22ea463c83d7015502460058187009b02fc0cc800b2772003c2ad86d1012203449db8a0f00990246368800f06a217842e880bf080a002c9dc855b01a2024438687110a5a315408a8301023a2304a708088822b156c9dc80d121360cec5fc822b29c20e9a048c00b27721b4404880d1801e156c6154091817e002c9dc86d1001e0d442f085d1080a0e5c01e855b0aba15842af809117de0bec180811d26da245c8b088c1006a49ac043876517f61c8419d872f17f22d246519443173902fe00593b9001e0d442f186810ab6174436880bf19764e44885831906aa2c2c6128c6119be15945b2816b15dd02fe0c8800a809b317c2a58c5c80171b44005800f06a2156c5eb8bfc8017002c339866b009a1b445eb855b01130cec5fc404d8cae) (ReplayFast.packedGroup 6 0x145cb8382bf2dfe24cc39384470be23fc4438840f009a165c70886d1031a29921b8c2c300a2015c0298727093e0dc4223805910963fc21b8c2c306e2145c387897486e311e424f96ff22da1f1c3dc870f12d60dac3548ae709450b0e4ac870f14021b544aa42bf803a1f0c161863906e2113415f96ad140111364ad849f00d6015c028806f09ca31144954371803a0b0c31c87c31046256c49e8517089a1344495868b11060ab4b41896906a20dc2411c01d058618e43e1882300ae24c428b9037126e24443ac92090d4624ca411c2c3003a1f0c31c805700aa014c22688550a22433436786b30da652cc48484730d06208c17686a70d4622fa42ac05100ae00743e182c309ce0f6cb8346398f8624a44bc8959145646922d5c511016d0b0e00e82c312961f0c4948639016d0b0e16185ab293a24522d5c2c314021f0c05b806b00ae0144029806f122a2444272852b1fe61c9c47184a1237d0b0e3e1806b00ae0144037868b10aa1484b838639129a0b0c49784e518890b0e02b805500a6113435986cf0da62424a59859708e61a0c4a18ccd0b56103c45c8f7105863ec231cc02700de14ac1ad949d00de01ac272805700a2014c31c818d030e274a42ac7c312b624fca4e8931234e209c87c960711d6214629580b69093180cad1427f8c1a480cb4d401d803a1c4413f440f80aa01442bf8d83081e3dd22cbc05700a23fdc6da840f1ffd09fe0288057086a09fc386890e84ff015c02a870d12b625dc223827f0b2e25c47ba8ff106d615fc49e8fff0d9e11322cbc6b10b2d09fe4bb806900da223413f826f15c1007600e87c380a2015c21a884c803b1c4402b8055004e0144029806f0d2a2154a4e86b3089a242426886cf0da611cc341921b05da0d6c00e91c9122e1f0c28881a710a221648f088488f871f0c4598c0b12291f0e3e188e906a625023e1c7c3181622b242ac05100ae014c393806b00de13947f9885d15ce111c7f884a110a92b9e49b84d312492b8602b805114e729cc7ca43f185f60fc2564c54121aa14fa563c05700a2014c5d844eb85ae4d048ed84eb06612b0e307964c8c2b1aac30a4ac18cf22f6a553c1992c6e0672552cf051cbe067c7594a878d9e4aca539cd8b081e3e62536c5451f3d299e72b8f7d058a3d6a19fd033067d23c634c88f10abd074601588f102ce07423e8c05100ae307cb818bfe8e9f443c3e8874e94c71a4caa74a478a3e48b24b9d23d237516b62d6819692af49ac0cd473f8f9220ac39f84e885cb3c746d181a31ce9085e172821728611a7e7868c131cc9042634c926912ae0be43738a8705f64a8c37388c102124a5c35a82f90d320a4c93489730bae08f4421869f05da0d1c5fa8b3a945f0e9497849819d7e39b40d28d9c92df06bc63148a5832e066c076c0ed03690a167768d8503423aa2048c69308ee1a9c14280908bc348e490c84eb8d72178225bc4eb096e493242bc10b24711fee1c99150895701a40378471016d040e0af943124d6040c84d908b095615223b7c48d14011d5e405835e8e4f215c6aa46ef8d322b04469464b866a226c132463b80ee570c18882b08c730074708848f1fe517364b7936d0dad15767418fb7058a3dd22adc7b924a113c60d18ee689d7178485644dd823e2292227ca6d14391136029918a8277178409d433f887a1bbc219424583aa010210dd4bd0a562c320d4c6b30e810246048855a834f4dec0f64129825227bc13789810e1a27b418f8323138e57144cc413d85f628ba094c129138e2b0c4ef813d13c2069c15c89e30252271c0b58adf13c9069e4ef8129138e04f44f086f3109209bc4c0826d0c6226c42ae8289104e20b435990f90eae0cc40d389e308fa22544f2969b035e27b429683e50a1a4ddc0b490e4834f05ac23b92b0825309bc4c082370c6204a426e92c913c626c42ae8827219627940d3899924d217344ef41a793ca171c4ef412984de26044f681292b3e277cb5789e2827b127c35281a7027a278c09189ed2412277a0d3c49f138e048c18f89ec827b127c13789810246567c4f6812986462662093d58d00ae13c2091c9e5022b04544f087fb0d4a42d44148a63048a1bcc09189e90a7e13ac30085ed0bae11e44178789105a1d5c41587b10c1a18c40d7812702d240bc0d481a7009204a455292c904f204f477b863b0c720cfc0bf844d089e086c3938df8824f1de44f086a50db649a418c82830526049c9698998824f299c3258aa6822b27843fd86a5216a20a45318245024613ac30085d708f21de4093816924d20c641418293022a1dbc5338691154d1dbe9698a7289d71a9428985bc848b298c09189e913c21a943fd90b510561dbc30686f309d6144409391ed2d0a05a41db853f0b7a1bcc57f91110eb6291c21f826f048a297652e831694c7048c4f189e9acae14b42eb84ea8247048c3fdc71113d516f6269922a8247271c09189df13ca278435290b510521ee4561904f06ca2b9c2cc852d07ca217c2e781ed2aee166c4f4412393c21a9485a8827219620a43dc882b0f62271c56186db13be11d44f2827d209e048c1b285bd0a5a217c0fc81ed1362155c34796948b7b27944f086a50de6278ca7885130ff6277453185bd076e10fca8b8a6113012b0e18e8998958305a456f44cd827604342664a4fa42e293c0664abf8d4a48aa558c6a52176)) (q (ReplayFast.packedGroup 6 0x14960078c1c8a13003c3764167801e059a003c00f000d0b8600782e089e3003c4364273801e09ca274c00f15d50a1e00782868957003c65c44a3801e1daa116c00f0459085600782148157003c0554497801e1f02238c00f106911be0078496825b003c096444d801e1952222c00f157510d600788948857003cb2d4421801e29aa20bc00f202d103e007877487e3003c4b243ef801e25821f4c00f12b90f6e0078948841b003c10643a9801e249a1c8c00f12310dc6007850886d7003c4854369801e23d217ec00f11cd0bbe00788e48587003c47042bf801e237a158c00f11b50ab600788d88503003c469427b801e23420f1c00f119d06c600788cc822b003c45e40a9801e0bf2042c00f100501be00787f880db003c45b406b801e22d2034c00f115d015e0078818806b003c01a4055801e0212029c00f111d014646282ef038101362ff868529da1582013cb8b1f3100967ea854b1f9d008e30688aa80432f142a6400f804e003a00ed04b0de9003e007802300422564007806b12da4c7c00e402380d2015c0378759009a5bf2010c02500420c8c44e4021864601ac007931f004a0084379801d0e26008c451401d80420074379800f00aa01440298ac7035e1c4c328829d0afe38bc6b481a51d210136313846e804b21d489f801d00421bcc14680252449007600e8027801e01a403787110d2a486c238401d803a009c0bb83da804f009c00e88d511b9009e013801d0a22003c026948b07ca19345ff404d863e21d2013c31d107500760358069036a009c01086f300ae0144029804d09ee05dcae183310666402c42e8021001e10fc5b081af0c2e184c2a889050fa614cc80d801c809b009c0b4806b00d201b403782b1009a01b4034805300d60144037863b0dce0084379800f0a82108420b8561112e2e34255404d80421bcc02a8ac9009a24fc4a886a324ba48844ac83bb0a5e23aa026c0210de6003c2a08055159210fc3ad8b61035e109c3098551220a250c8f888ec804f05a4028805310a62ed402680530042003c21f8057022a131c05486a5004e1be441696ab127d04560298051176a003c01086f3022a14bc3888bfe822b251405bc6d3040d02a6010800f087e24bc85f87d321d224c2026c00f00d201bc29584fd08d2253c5ff40278d4a5792010c02110f9008e02b80550ca2164a010c0270e1e003c035806900ae008c010805100a601bc23787d110721c1c0be81b5003d009e387806d004e01a4007806f08de09ec3e8870700ae014441c806b00a606d4386952700d601a40da95f1233e1cf40f18a58804f0ca401340258d6a0092013c1b114061c02012c05500a60fc200ec6f70df21a94499400f803a003c37480250e26214c013804d10a60454013c8510b56015c3ac802700a2014c037835b0aea0a0405b84f709ea593c2a1844509a20ab448780a911f10ab66068bc312390a064ad8951140217d434590d883cb14945004115a20a1502012c01d00ae01443838115107214d4387802500b221740358069036a0144029801f09ee570c28881fa804b01ac03481b500ae008c0108025004e01444aa8719120d045600e87030e0e003c03580690e1e06d408a8955128e078e28b81e4822b04540358069036a17c4374805100a60f6c00f95c302d204dc0f1853911fe2404b0588fa83c7015c028842b0a7904560358069036a1ba41ed81e5055a17c40f1844702290796011802100a2014c00f95c3084e05f20f1c93f088e251a08ac8711401013629880b6801f078c0f2870d001e25dc4aa82c3128e490c47987731249003e386800f0d2a256c161893f243623ac53b8a00801f1c34026800f057e0452007c01d001e0b0c05b853f0a5e0a0447c42c38a5a02da140c53312562534289871f0fcd0456007806900ae0154028805300da18341408b030e7a39546c381150f4e592a08ac01d022a14cc0d288e315be23a2007c00f003901363868447109a0074224806b00d2015c011802700a2014c03782bf11f20454b3a8533104e20b4471835b11d206d4865871b0a2611dc56f84e9235657d40b483b7118e0fa40268436857f14bc05b41e583c600744ba89590e261c1c38181e5055b01ac034805100a606d434f41e580ae01442238449121a2fac47b41e3803a1c44387892912f2015c3ac896d0d4625640f1893b03ca441448694f110a2252a0f2c0570eb225b437b882b0f36184c351802700de23dc1ad90c30aea252c4b385332cc224320f1c6f710521ee4309805700a2134c1f7890d220a593c56e83b7079247b44a5400f801e02da026c5df1551007615f96ff00a2015c21a805500a600744828853009a232cab088b121de21fc0f38d8309e2393a026c05300a2015c21a89d312025bfc482805500460084183817d0f2e23f402688b102560ea45a78e830a961b3c1cb404d80a2015c21a96ff120a20c402a80532a8621fc0d78f2b1c823b9c7918d7903ca078c1c8836901ae02ec80c401d857e0074026806b00d206d4427404dadfe015c0288053127e25443cb893106d61c9c6d4812b017a22ecaa18880803b0afcb7f801d00ae0144161804d1fe60ab42238ff117a21b3c48e840f0b2d0ab638789750d9e2494345887111060ab42f68cc112c5013600e82bf06e20b0c02b805309a2131c026870f126d013602b8051003a014c26884c71276) (ReplayFast.packedGroup 6 0x1c44141902b13d21b6c4288829063a27344ea8a631395214637b96751465213e34c90130e221814233401d8882185c00e48078a6a201a426c5230a42277a425d64b2436048a411c159104520c623991c08d4706bc418461382d20ea22c7c6010b1e511c5fa45958c261a8c86187a68b1f169c2ca936b2161019e033858e90771e9c571483982462b4241ac9c71392181488148318a2a448c8e041a383463bea2a3ceff0a8e3ed2411d24d0d6a210a2c3cb3d1a3a3eba248c4910b0e3c642468dd8805300bc014811100ad20663fa91cf17e1205e3d580348eab0a2423c816b25621d5481746678cce255a248c587091612446ef480d81ce51d465e48099b5a152c6d746c18d821d02403c6b929b210c2401ca07063e272a2d6d54b0b591f96179833918c51f8631690a0834736340d18e5a8fb33acc6c881a11e09035e311865919ca027a069c0d31e56035c6bc456f85aa15ba3e1cbcf1d063f3c0d180ad1b59009e0138ef68e1304740c946bd83da022c50f466b820a0aca321c6ad23c64e620d9c8a10366172a31fc449149514261e78034889b19043248560845f020c03d822f00aa113461a413f827e1eda260c28d21d61a64373831506321d241f885e90b961c242af44bf8dce463c075872b0b81111693b906284cb0994207c303023e20ca1e8c6990ca21dea132c2650602103c2db95870e1e0a34041807b03a24894419817f0d790996388840f051a1a6437382e10c7e1acc0d882810352014c2af889f0a6211fc32b83d12102418c9519531088a12fca56861f0eb2416c132870f0669111626383a5292a01521e8c2e10dce05cc2608643088a11841e844c1a56e1424260463f8cae1c3c1708711081e0a3433582fb263e18fc912466b8e1e103c1468833056e19ac07a80eb000e103ca1887c30b5e561c0c3928a8f8707e484181d9037a192c9b4466b851a20cc387840f088a561c98f86bf244913061e88896881f0a3420786d32101103e362871107620a3434c86e70abe1594081840f046e567c990926902e6061c3f0866b09661304075846516162ed2207c6e7051a040c34c85650abe1f641d887c324d205cc0bb87e10cd612cc23f870f09820cd4232840f03f11f86a7688968f870ec418887c28fb3057c1d8908d26d208f42cb84e48f87057c1d484e48b9308ac2e447b7809600e48d0479f8f5a1e3480d920c8edf33ac2478d1e84cf15143b7425d8472202412e82668f372a041b1409f8b9e027a3ccc2a3054e3d323b6cdf71bde090c69d47659f3e0cdc7de47319d163ddc1628fbc8e5f05dc1f847219c2e0a8c7de46bf830e001a35ec18702e6165c003463f8c7e001a333c85724d6067232dc4fb0a6118fe0bb8530804b009478946399e12304473146279cc6364c0d18f088c33096c9ff45c589a61a948278ab10f6e1714b2c45e18082263c0de90b68b9713cc02b45c1819618842e045ab89060d3a192c6e5064910c637287c283a300cc0e840e181c228421b7c6e706dd03a621880e887c70ae4af643af875e0f8a111c6e30bc101be037880c80f34acc86a822307022a1c26382e30c4e10f412d81fd0d7a44a403c93fc845b1a6411645a599a2335a12ac4a716f103a6074825483d31a0c0f4449780d2125a2a4c6cb0fb114660b98034826f064c09b819c89df17fc200413390ae0c5414d9238821b04cc09c8481021a1d92267c34716bd109621288070c7218d2052c6310149130629286b30cce133c3f0847f03a2078a24dc6310b49037e10c80df0e590f8631f8dd687bf45046ff42978d7e0a5c2af439f8ce61524198401d8a46007432d91ae864b11f499f87bd0995072614685aa80871454021414b890a00d205ec0bd04de183c2238ac30ffa1db43cf90af0c3503761259512814f1b9c33f823d0476078c22d85ff26e60dec26091032b8200d40c881891989022eabe97210c32022a046c7a1107e08dc4778623064a0f140b781f50069022e4f78a090936200c1918a3d011621ec43b851906a617dc1dd869109de218451087c90f8e07241d0879b0f1a0f841ef814b01ba1c8439780a7011a1c442e58a3a8117200c24d96930a320d4c2fb83bb01161e641f0408b90ee21ec28c83530bee0eec045879907bd022e04581c90d220e7c06e80a70e621c940a595750f59126e4f787e514111256543933c829711dc28c83530936052c24a4803951a29ec54a90a9153646dc3888a9c8ff32a542248a7a8f4f1fe439fc711140916ce30683bb0f4e16cc39f47f98e1a28244ff8a010ff218644ef47f98f4e22223f3c3bf0f511f4618681b08f831c344ec89d10e1e1f044eb47c388fa583400747c18a46112487487d521f2581c4e54077aa9601da3dcd6090222065a3d3c5150a3228023cbc46102cd1dd6b4d8521102d1dae0918b1a8e7b16940e04727aa8a0662021c44921d24124021471f8aca04440c947198332066c0ad931e8deb40840974415882a1582377c53f0a821304b2746ed8232399a374c4410aa51b56220861700391aa62ef87052119198e99696808cab399c3838e868c7704bc37587cb104e1e04afa866324ad16ce28a83bb089218da16ec5b303aa0b7231cc5df0bae03ac2e0457382b215ca2fac5652b41003e00788f083a3003c0e84109801e04222d5c00f0ddd165e0078a6e896b003c25a4275801e09d22c9c00f1859)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5a091c0132615034636795b0817f069c7cb409180261c4a045c2d702ae1cea011c513088e1cda009c70d0122004c4fe8695004602440098a0d1416022c388921b142202fc0914091804602444ff809114020344a4581be81a3024406841bf80461e9c10940d180461c443d389cb13be010c50240918d2a022c048921b0046285c4f1851f111207d205fc5b3215207b2048c08b0d660244a458711017e2794289863b0392271a048c71101161a5405f921b08ee1acc34a89e51332144c56f80912bea05a44d889c705260a0205fc77314ee2892045c0231452287c504847701161af434d8711243627bc2d086a28117008c50f8a291412144c23b948b13de46b487687d30e22022a05bc2fb254604240c3817f2a41004e388801281171684874401381a2004c05b870d017e0a7c12f808b03d902fe34d921b13de097c8e187c70f9214541dd83d30c020a7c23c86dd093e008c37080bf0542134c34991cd039a2bec1a88ac50d6a06fa150c25f077614548e187c916a202fe14f84490c6e182430589f7146d02de068801305420b4405b870d0e220d043fc8a9a816f1c34068801304be0b44289849f05a64bbc38880bf016e2a141d683b523921b4c01189a5031a14fc3b240b7893e0b4c38880bf004614fc05b42d381a20b44269849f05a60bda1a0c25f0a26134c23c854d0faa432c8e089ee85ef008c29f96e285a7127c068801304be0b44269851305a6008c0c6818325464a2c198853f1fa90b4e0118c3e85a3034400982a104be277c16880430e7d0b46011883b00461e9c3e042a18a5e4deca45801305421c3454c42a1a916004c12f870d0115097e011870d143d073638881cd1465004e068801304be008c14bcc4913fd097e24f825e8027127c009825fa486048a009c6a50026472c01181f58e22286a068ca0103ea1c3406882970e22127c01192430ed60a8412f8b6885430d04512429780462db40458b7481a31c340fa8695093e0a5c4d1921b14021a4c38886010d2a127c011876b29d2073432e831d0542097c5b68af516f6170c2ac80d115710a860118b7f16d22bc42ca8b76852f008c52286c3239107d63868a29093e522c3b58a0103ea097e1a08023142d07d624f948b0ed61c445008b7f0d4a2dfc01191cb16d107ce212825e83bf1f947bc40bfa0a202fa0e6c6b10b1d06a67cc81a794da3e72011c85b0e22008a094c51f2455008e0118129134604a44f4831d13a104a60d3802313d214b41f2870d0d2a119c0d781cd03be06a41988f0d1f9a51848848f85025217cc28f8a092cea3f3c1c5882d0a86166438d855309a207cc95b41df8e1a008c4d681cd00460f943ad89990a3e26720e6c023135206bc0d3802313d20f94386846703ea06a60d781a7004627a41f2870d0d2a119c37081df066609e4786946116e236547e7854308fa06a49008f4f039a0a847d141cd9e9e3e1406a86d305a61b441688fcb1cca3f447b38243039907d619889c11e1a0bd47d181f38e8e41720efc1af034e14b41f2870d0d2a119c37086b503be3c340fa946128f24424a3a937706a9077e296937b00461ad434a86e1052e07740ef935714322eb403f81f30986210a14bc02307ca1c340d3852d052e06bc2338ed30b021b4436782a10a8d0a5e34a81a708ce14b437094612276166c2f681df0b72536c805837105ee150c14b837f12360b0c1e794788bdb14b49bd459ba27651842c08cd903bd160634a852d034e1b84a6d83710a8611f40d482d92ae6152460b45079ffa1c1c7e643e5834e110a011c1a70e22008c4f4852d10be522c1f284670baa141c23e870d11ae0cc42218fce8047069c3868543057211f438886e109861acc147839f086a14b442f948b07ca143442785ed0046518489d817f03b226941b186d10ac7110c57240238ac606bc514844313762894353833b0045158e7868443888618fc4ee844713d5133627c843489871a540d441f58bd217741e783cd03ea0fbc65a84850abd114e19a87a9066106ce1e481b2834f14b40d343f787e20cc449643e9879218bc1f441a78e1a0fdc4f481a7132e0fdc4f4902b29160f9441c85fd13b6275c4e689d10026272a1fbc9e920560f24386856329160f9442f81ed11ae0cc426683f702d2143458784c302d217f40d78581034a114c2cd85a102461124a698a471421166e0d7859b18a21b4c977896f29de3c322cdc8410dfe3f2a229c4d11022001c89086ff1f0a3f346ca8fc1066e01943df84531a2d160671a8c510dfe399c4088e6489870cc43b58a552d6628021fbc5fd07ee28944dd8a551452283414494710c1a130a1fbc5fd291616040d783f7142a27f44f0851f11110fde2fe859b07ee28222cdc12328e2004c4da4581942227045a28a3a8ac7069c4ce870d034e268c4d6902b133e06bc5238ad71331069e38889e9034e0c744eb43f789a6180430281ed0b4227bc2a987af2029069e18e852d205627a40d383f712fe1a54308826f139a2744b10882b0f62212a0d3c1a713d20fde38689da834f18bc296902b13d210344e689d12c4220ac41487b10ef24b4c4d783f713aa158c2cd81a68ac71ad434a862f0a5a40ac4f483c90dc2158c2c0812306ca181442883e91142157c089837087ef0a7c1fb8599139a27444fb962103da17bc1c5882b0d2210fc22487e3266e20d2428c52d2016) (ReplayFast.packedGroup 6 0x24402594730e0e1c0c2b1826103fa544c66383890aee099c7028df3130627e2133c2671ed21bb47a845779c0e3f2c24681be8ac7175c97b857708860d8c57241db800a0dc418181b500fa2f343df911f01da0bec18086c70da212142418501006a028c632863d0bae2a7c11c835b01220cb40ed92772bee158a2d9cad3063e12a22d5c4d30f2a07b22d0c4ff0869156642685588a2b1454234459b93a20c7c14a40138026196a09bc013026d0e8e00983a2889f004c22745958026590a184c0130611163e0098a90898b004c262458180262c122b5c01314f1156e009856a8283004c0a045598026591a2a6c0132c89151e009963a8a63004caef452f80262c2a296c0131bd1145600987ea8a13004c8cf450380262d7227ec01316e513e60098b8289eb004c55a44c980262aca261c01314ad12e60098ada8953004c594448b80262a0a238c01316d511a60098ae8884b004c57643fd80262d521f7c01316a50f960098a5087b7004c55b43d380262a4a1e6c01315550ed60098af28717004c5ab437f80262cb21aac01314b50d360098a3c8683004c439432b802621ba190c01316550c5e00989aa862b004c298430780262c0217cc01313d90bde009899085df004c50942e9802627ea16cc01313b10b5e0098a3485a7004c51c42d18026181a167c01316610a760098a968457004c5ad422780262e02100c013155d07fe0098b3e82f7004c503417980262c920b6cd0f19f2067c67e411d81b62d2a080c101023a3f142468e02823b123c2458e0a82030ff47e940ff8ede3482078cb17286e071206fc29b006902ce1f98304810b08641058f6e80df065c0b088a4800b04b4002806f0e92316a037c421000a089c37284fb2402224a002c0050841012e00985370e250016009800500964fbc3a3806f0d9a1b44389905d02ee0fc43a495230e0e13d429a853702f20c5c01a85d7044215dcaa683890b560bf4a5b811c80df004c0bd90470e0e1c4a025c0130d9a0f6c38940058026012c3278647000a1c3c36686d300de297c14985c3266a0c54241847080df4ad437282cf05b21b0400384f909f613cc2b082ef048d012e009800501e21b4454f94d114bd0016078870f0d9a1b4c368812d010a07fc0bb8bd5153e0c1c9f787470dca01bc1f88749062e1ef482e889b153e18c42738685131e02cc0c88065296e316c0438147071a309c115804b01be080407f8b89000a2e8207fc1470076391c7228e2d01fe36ea06fcd3f1c3231ac710404b828e012c08080df1d1e00ec74c40df809605b401d8ea701be372a0b6c33b1d55037e025848f0076037c7524101809612e4080816d0ea21c940cf907484570a741158e2b1d0a371c73b8e8901ff03fc933422b8456067c6b3422b834a0cec7584005809601240028d311a9e499c6a5415784321f3a042d3ef0e8e475c323822b126a02140ab82d107e213d403642d1879a0f2427e85030a0a132400341ff825a05dc096874720ba04761f882ad0dca0472096c01314bd03c600980f10dca19340ff870f179a297c395833505fa05dc0968225023b22440c940f180261b34078871514bd03c6009811d015203d407882ff0e1e1b34369800705a2170c52f42d1890a13ecb3341ff823a1c3c37286cd0da60f241e183cd079e11a407a874707de224c36084f9000d047636686c70e1e1b4c1d28325023a117c2a1411d80261cbc52f40d1869a1214284405f8026297c17d92970d6a0be414587130ba2017c19581f905da075459d8c9901a229fc254905080bf004c38986e314be4a8c0df811d05f64a5c35a81af05f20a2c34c81031086178c36b82b92a86166409181ff05d2017c168868b063e25fc4eb826f0c221ffa168c01313b2004c8cf8281147226442dd877f0ff907fe1b981ff2ce10a560098a268503004c50e425f852a55b2109c4b10ae507d63f991cf12590736b4d855b103507263cc8a4c822706640ce81130cd505c64dd801302e207344e181f51382084c0e48b11063e26ba0fac70f02e3004c4e189c5050226dc16889b904be05c429589b1136a17e434590d912e626fc09889b282e3004c12f82d3135e270c4e28321132a0b444dc8281136e40ac4d987db104e43e490e81f503da27044da91e91362086c0ba81710b5e0e42169c281136e0b444dc847d05a6209c87c82d7246226c216bc013050226dc16889b908fa270c8dd868d0d6619cc4ca42d3850226dc16889b9138a1bdc4df81310fb626ca168c013138a270c1688815154226d2168c0131386145c80d86ea8503004c14089c1138a1a944e1825f136a1a2c150c79f2d620d44940857517810a0600989c513861dc44da41cd936e1c3c4e081cd137207d414084d313690a0600989c30a2e47e20e6c9b70e1e07344e0425f8026270c29089b4842726cc0fa881f0e36004c22389c3136a148487441f58026270cb4d89b4839b01644da8013138614842c6969b09a626cc40f85370e36400481f852b089226c20e4c01312fa18c44e181cd135e26ec38981f5039226e20fac013138617c405e81af13660f240bb89b52b021dd44db41c983920c8c4ca41cd80260c7c4e141c99376004c4e185f1063e06bc4d789b523b2582c30989b6837f004c401411b802614d43598713205611f498883c326c617fc0c081b525d24174ad1840902aa046c26581a7a03a)) (q (ReplayFast.packedGroup 6 0x11dc0b881ed05de155c347864280730c7c4e7400d8d06121ca499062800b0c0c17d80030d8e1b3436986d1000a02442a0853f0c3e00a401c91dd009200340278331014210dc34f837702ce062407c864f0e72166c61d854b1951013e339828d036256640094049813210b4265867b0902078c18a867f04765a1a01cc0050122000c2a0853f223600a4206863105f61b1c36686d30da21d7c02487bf085a00e4265867b062a229c5e940398f7a49ac8ed8ca5193e30ec6598be5195200bc02780390b9a11541078c6e8093150401480490f7a179437740498606007c006d11f17a60c52002c30305f60a7c36686d30da21c1c086800501da06d488f87bf179a033c0c681830a360e0c57c839d159e260410c800d1a921edc69b400d809200343db81a51b99003667a83b31b7d001636687070dc60c0400186c70da20014006804b8d06423492f936900a6175c08881870cba1112006c6cd0da21b1c00187070e060014341830305f604343718301001a007c2cd831500961594157873303da014432e83f900120f9c29c856100fa073a028c1af13e5012e831819307d60fec48f80e4801b2fa439c818720c607643018314800b1b3418182fb021a1c0c383870f0dc60c0400186c70da61b44339889305520aac1488005001a1ccc02581932d0e1ce41fc83e10c4e06fc24784de80970a3c3ee83eb012a02c41fd821503d2474c11f400d80060c52002c28f052201a418a400380961b94028800309ee13cc448852b032600140068225012100163668003018e014429586e509e6224427b804b03260194002870f0e0e14dc0ed400580961b94028800309e6224436986cd0d8e001406381470a5613dc0c98065112619cc368809100ce021c051859a818f1b943de40a38dca0aa4147867306020bec14f80a3071a0cbc0fe80c71e5a3b444458ee0818f55a42a5833b1f09028e14786e506020bec1cf8260810f191c32780c880cf175c2ef80c9153d015e19887a1066900a622f87968007001400183f10d9a1b1c17d86e506d61d0448984b500a21334287852b00960c04368802903260abc496816d13a620dc1fb832d102615bc12c929d0e1e09040e287f505a2172c2bc808725da0e3c138402980ca274a001c1770b36014429584fb031205dc00286c70dca05d402b870f0096061c369830305f61b3439d928d1126133401486d101461c14147830305f61cec0a3800f05520c0414f81bf0006444c23383d500ce059c3c8833f019e03ac58983970ec21e1c5f884d5091e08641d98d2680070c0c17d873b0602000ca70843908861f0c795400385f60cb4181873b053e000c58e824f06ea059a001c02701b2051c2218003018e15bc03e954d04220e2460781af1e5a320c6ee4003804e03640a383970ec21e1c79584d50432000c3ae40a38e1e1b94002830305f61b3439d804b0d8e59c4afb862d08ce0334133869e80af1b4c36386e5000a0bec154804b0da2024419880410b360094ade89bd03d9014602580050d8e1b4c028870f00ae5364218800680af1b4c36686c70096014438780a30842015a051c6e50aca0acc23e800680af0014028870f05f60cc436986cd0d8e001402580510e1e1b4418186e5114a001c28083250552541c9b9810080a31b4c00280910dca0c0c17d86cd0d8e012c39d845706021b4421080510e0e1c0c29b80570fba4b6400f850111260a3c05191d30c5228bc04440a388424b6400f80930dca08fc435808983f6166a028c4210dca0c0c17d873b08ae0c04a6c837100564bf400780a32bee18ac19682350d7602240e9963905a201442cd4089846a57dc1e486e503ee0714044825b233a0e941ca40a386060c041b892fd00560bec05180d1019a18b4b3881990056033411a80c700fa00bc2828a310176124c3a1950d05a103465da83970842115c2cd81bf09a6148417740a386e200bc01594d908421f7496c89d3030a418c3be81bd185e0cb40df87612b8612341cb40858dca052c00740578dca5674089404b8d8e00140258435078610ac1a280d109fe11f41e783c916fa13342ee85e906060bec36986d1223e2f342108bd5012259c41968c2f0376166c0df84430b5627840f881ec80971b94002830305f61b3439d86c70da61b440258033005600bc0078057010a108407681b50f7e2f3403e80bb06b6028c0e98578814700cc18181b500fa00ac01780ed179a02ec1ad830125fa028c4238ae50b36137c2a28c1881470abc05140bb88160e4400440a3961e0402042c04b00ae0014181830125fa0bec2108331065a1c1c11a911f0f7e142c61781bb108d015e36686c7000a0c0c01986e50056003c01782fb0e7613ec279818d223e1efc3a484a30efa06f45dd815d0661012e002830305f6012c07681b5223e1efc5e6807d019e06340c1852b0146015c04240a386de0ab41f8405786620cb438380570472028a042c6e5000a0c0c17d86cd0e760c0414f86c70da61b4492f81bf0b362eec1c1851b15f213cc1ce84d7055230141338631153e0104130836303fa03fc5898085023a16741d980bb130d099e04895f70885076e221838280971b94369800503b6224428686c7055219cc1b88303036a01f45e687bf223e03b417d86cd0e76012c44f8cd700820d8c080c101037d012e37288910d8e0014154867306020bec36686d30da2) (ReplayFast.packedGroup 6 0x185c2084039adca060cb0b401b82ee1304210400d801a024405a80390036018402580a38bfe099420786e711820bec95187cd01461d241d483690282197420040a38dce23040b98187030a13a405d87932b0d012e01c800d003601842ff840f0d3202d4373817100961f9c3d0928b0e7615041db83c506d205a40b7812301461b441c881ed243a2054876901b09da1fc450f40a3851a20cc15b818703761cc2025c17104ca0a34abd85e904765b4402b823d0476165c14686990dce497c929816f0a7e00d4642830111261b1c368804b068e2f9a030c01b016a00e4030840f051a1b9c96486b511824a8c084801302fe048c09380b704ee193c329807d2b0e1394081820d03f1018600d8039001a4a2c0b480b502e2018450f89ef21462822030c0b50d4e01842fc80a3142e148c940868b13fd028e28e925c80c3278c4f285810f89006e08d800d8e1e0034298800d00c2144401c800b0d5e02d434c840f2b8a19cc0868a1702e2262c51295f104f218442f88a01062a1a2c43887ff13ea16641d1801b0752014c240853900f205cc1c88a230e9e07b200dca551ca61c1c72c400d80c202d418a803900c2028c34c800b081e043405a86af0ce61b9c070925f24d20ea42eb801b10f200340a0818d03e61c1c4e94055845e2d8a006c8330602003200dc0a30072038493485d70e920da41d4925f00c21a64005840f021a02d4ae286af0ce61aa40b880bf051a1b9c16e96ef06b2467402a80b100360fb432e87cd0e1206b43df84370e0e4a0c13c85f101c6073409580c71cb1038e4fe887113e1006e2eb80b500721b9c00d924b08ba1da429e89d281c300e403080a30d5e19cc05f84730a2205a40b9816f030e20cc07086d10721038633181ec817f00e405180b50d5e19cc4ff8061001657140d78171143626240e6969b141620841d4847f0f1205cc0c384ab05e60f72051c0610072002c35780b5064605c44d489a10be2267401181cd2c16266c0518169074614e4a078b110e9201e453a827912f608144d381e71eb9018601c800b016a0c8c05f853102e226a44d085f1035e145cb6094612212038403080e302d2582c4ce40e38016548c0cd840314ea47bc5334061a8c244240c0818b0e92548c037840303ae29d403040e1821e199a05fc039001605c4ae28279027a05bc07186af0ce611cc34c840f021a02d409180e11cae03bc32e94ed0dfa294c7ad82c5058e0b247c48f7d0e521c1c36981ed017e19a415f86fe81df00e4ae282790d5e03bc02940e1816a048c01c813d02e605a407195c5051a0cec0638a5923b20384b0596c10b2e2f040e98846827b038c01c95c5016a497c1d48279024603bc19d80c701c2476452c40ef8e0e3e7a071c6990072002c207810d2b8a02d4373813d24d209e4af885d70bbe048c071895f01dd04f601c95c5001602d40b4813d142e09e40b8898b144a57c4308812314025bbc345886714a6288c3ff87e91eb615fc30a413d807202d40b7817302d21abc33984732b8a002c50b827903da05c44c58a252be21a243a78b411446048c4f286fd1f120e9c383841713e902de17d8c7f016d049e18085c9191e0ce4a9b411b816a0c8c4d089ad104a267205ac11b016a00e4210817707e213cc28882fd064614c44cc899d135a581cb51881f2d4e266a08dc039022710840bb83f109e6130491140b5807202d4210817707e213cc3799222816b00e40bb83f105fa0c8c2988999133a1a2c606897309a6266c29980a280730c7c4e8831f0072275c0df80b504fe276a01cc31f13a206fc05a831f13b6046c4e39607102a406c08989cd0d1600e44b989c90262101208dc31f037e044c09389cd016a04b44e88039057211f429583c300ae4d640d7811b1e2100e618f80b513b6209401c41278a422742089c31f13a202d418f89db0d4a1a2c29082a0816b1c3c05a831f13ad02d618f89d1037e049c089843f0c620c7c36c8449088e5a6c29089c71392207440d8815103e1fb43a9871b035e254c4e685392d2249ec02f9183174e273c4ea8171016a0d9423b86ab0c1649840d582c70b09049e34581be82270c7c4e88717037d04060c983f5032d03fe0bb831481f300b48c940d18c320bb2062c477085d01760018bcd02462f62005d2c9089603440059561018a0c9c13c86e300ba03e4a0e82792a0903e684d813d2861034600580d1089605dc13c8327140227fc0bd85171f110346ab080c504f2112c19386e300bb060c0ef86cd0f79002e063800b064e1424af895610e061abc213805d16864d14afb80e10b1a260a02ec3270a1257c40059561084e5a6c40d878d0be21b8c06282130d1614448d9960b02d2497c02e943f1305017653a85090d160c9c37188c301c20174269849926d63e941528f508017002c22540c7930a2812005c3270a1257c4ab080c50d5e1b8c0b4817714b2145c06387cb103e002c46192c5286201fc4198abd039229d2005c293001612ec4058b18818f142428b832727325b2cac280e1287e261459140c5aac20c9c14986af029e0314366827a818b053c371829311261b4400183270d5e112c29e829302e605bc0938cbf05e1028e191899e8133000c36b4087886204b2034c6970b5e1dea033c0670136027487f96b916e1019e0628b7d21fe17a4b5c4051846e485a027d4f9108600c42f2968c8093))) (q (q (ReplayFast.packedGroup 6 0x18c418242798c62312a13ac6310dfd09ce5ea81ba84e32bf40dd426b953e06ea133c589037507be0f781ba84c322640dd4255912e06ea127c2e10375090e318858e844b08940dd4241974606ea11fc273037508ee5ed81ba846b301c0dd422f97a606ea116c63126f9088e31895f8843f18c46044209841206ea10bcb9f0375005e00b81ba808301040dd42158f4206ea109d465037508463ac81ba841f20fc0dd420d8b2206ea102d5410375080e31981ba83fb571c0dd41f98cfe06ea0fbc679037507c6a5581ba83d718c42ec405b80b606ea0f4d16f0375079e88d81ba83bb15d40dd41dba2ee06ea0ebd185037506de2d781ba812318c404841a98b5206ea0d2c70f0375063632981ba829f19440dd413f8c9e06ea09ec64d037504ee32481ba8267191c0dd411b8c8a06ea08cc6410375040e31181ba820318840dd40fb8bfe06ea076c5fb0375037e2db81ba817716d40dd40738c624012035c6570375018623281ba809311840dd404588be06ea01cc45b037500d623181ba804f18c4168401b8cb206ea008c29901bd002e0058329003605dc091800b2b660a0c9648a89003605a40dd8011001a14c40bd82810dba0124011943f05d1004600595b30536006c9b4851926d2002c54495b30cde18b414d84970d0608dc964802d008a0044a75821f00c1004611b90ef0c5a1abc0dd853900d6016438080110b9a0d3c039855b200a475c36b4011885a0df408d400b8016004200dc00b2a46004600682f680034174000400b83d606ec13782410dce002c01c87070e0a009ca30801b243249ac91c822316ce215c5c78011093e00c401780fb090217ac364869700fa07f4ad3835f184e55341c2880f0872460c1d1852f1bf23e6ca6e84da803706ec005801b0072009c1208707006a1b9c07686ff020202ec072813d0e31040617e818302463e7a076d4610a6206a40c1818d08061d240eb8e591bf23d7408c8f488177396475781a51b1500d6a3087050e0e1abc37380590d96152499086d328761b3c3e88f990a62111c01a82990536480413a8413017500d636982410dce0c64259874104aa060cabb8203006a02ee006848a806b048c081402780721c1c00d82410dce06ec01a88190fea2fc418781772c060394298802700b21b2c2598aa7174e0c5201ac00b048249ac01a80e5036e064a01ac00b24d600e4382870700361abc37380350e920fc40c98197062a0fac08083ff07f60c34ac181dd017606c409d40bb8d9a1b2c2098027134500d6005926b00721c14383801b04821b9c188817321c650048a09531010201fc01a81e3097a4c6405d85a7040632342b685710ac203b41d18c53004e29cc53e832306fd02eea98824124e2053c209800d062d00d6005914100fe00e4a98940121c605bc0bb8173061e05a493587070036090435786e70376149c40595a70d0e40740768511062a00d40a782030826105c05d40ed8cd2280424883391bf500d603f81bb0a2221942098c8d006a1eac05dcc53004e0f4c54783a714f900e600580390176549c14291dd03bd02ee01c824101ca000201cc2410072039c92c4039801602ec0bb803924a6146a05dc00b017604cc28d40bb801605cc0b7818303024da401a80bb01da0d24aa4852f1f1103b69b482412986081409f40bb8016060c0c0816f02e64da401a80bb04821abc07a80ed15b20d0c5d294c30e8a04fe091849c81db03d407685cf0baa1c2c66e834e81db12947c483a5164e14ba05dd36904821a0c08a834b068e0c4c10285d7093a1024297401b8016090435786990ce60a3400d86a90176497c846827b26d21c2c0b790e30bae14f432e888701da4d7c207931f0b2503b6a93925901ca52b403e813f03b63e2205dc6a900361abc3398699001609043738707081e1cec72c80bb17e21fd440c80e523be580c188807d03b63e7c18a83a3030e15844198df907f21b4c07e8f931f3a009c8a740bb881e06d4076931f00fa039c6c581a51d5e05cc0b7818302fe3e7c05d883283b7144429784cf081502ee36880bb0a5d06ce0d983e883a3144c2e2410991de04220e7c2fb07a101ee03d81d0839b006c1f1404d8cf601320e4c4f7045906ee00682d280f314e403c41ad89a656ba0d5c2790da6077a053c53f014e15020cdc52f1769057686b82f682a31a94264414f85c64c920a5c15f14fd051610b926a827f0624adf8314827b0fcc0f94127829a0544798411da1c61894b4e411b8b9a09aa074c0e904a5043e2248447060d040e3b682a31b1e3d841218f7c81df030c40b40db895a10da031c3792566139202ec0030e965a1a01bc00d052900060008037035e14c201bc03700ba3e1400081df0da63e1c2a5803703be1b1c64086990e3e0bec00683db0602000c2358e53214e549c095968700a60e2a02ec0371f16077c002805c806f0cec000c1df18763414776800d0da21b4c78a8f0f04320d0407782fb060200042358e3480030a7c06d803700c60514081811d0e463b443b180008207018c14f82af027e375a077c6cd0d8e30ec006812d062e4da462d8ed1054e17d46eb40e388364bfa070c6db14c6218a063c17f0d7d01e624a838121aa2a1c03c8481098e0dcc1d183bf24721cf205fc2350472021205ac697016902de1619228816b02642d7809080c3548c19487e128ea47143a381de8097) (ReplayFast.packedGroup 6 0x4202044c089034a10fc007852b24520604424946102fe002c001809b934a04b2044c00f0a5610fc01381a50e0e01640058088804f003c9ac800f087e069402c852b297a120c33a866d0016026401381810382166a02ac2c100bd009e1e18407075e102a009d6910a6e0f0cb479183002603942959548802714dc001862b2ce21abc0d2805907865a3c8c180c104b60964009869901324d64341805509ba4202009c3c30dca4d64a5e868309064c6416187850389003e372843f01e214dc1e4968f01ee1adc1be80272c1a003c0094027887e03c40d285370c564dc407b80b1090a1a0c336813100b2167c35b800b07925a3c3728003013232642c58065004e06cc409809b05d902c60d2813100b214dc1e4968f06fa167c005817509f60b0c0018c990026009c58488a1016250c463840f781ee004e00981a481ef1abc0d2800b01e214dc21f862b26e21a6407b96892d46061c1e4960d0ba25a3ca2386e52bee003c3d5837500b2000c04c8813056a15b411440f781e210fc29b81a507925a3c33a847d09060164a24809881e306940788449088e003418340f1834a003412140eb82ee04b2073c33501c7528c40040cf82f6134c17740bd876a109425c897f088e09bc05e924f0b7e1e9438e861a81870c5429794530a0d017e0d2805f02e102fe02e87bf00020aba02fc00b001a017c14a409b8dc650c440281352a56064a049c0932936026c12a40b18bd2597c39a40178d32083400b820304c20d5c05f40a9802a2eea033c52303c90056496801501ce4ba40da905d01220204058818d0d921b0c0db81a9023204ec054867b0d060b4c12e935516fa019c26384291271019e341867b01ce46740338433087617341e3878e8153039c054951f195e0b4c12e8b7d019e030c5d582f1031e0a62067d0330866085ca1240b181ce06d40ad80810122518482e801525d2383405880e720ba4ba498c80a90af6518406180fb1756038c3d9801a81870c54059c52f1fb102c698c951f01523f3c7358fd52ae64d542bd80b1034e040c9508fc901fa3f6405983e7062902ce0818a6116fa026c07b813f0ac1005607392e9231e06d482e80910102053c09e811b263215ec16d85612a3e1da412b8acb081a32147b68fc9002a3f72058c0e705a62dc42ea80ed01f609a416340a9ad3a203204fc13d05b5015633a868300fe015204ec53f1001024e04e8419293501de09388691e0901c62a18800808b1e3403a403d80b2002c0088059007a14e438384b10016011403b95472b8500f602c800b0dc6024ca1f80a900e200f45da40718dc6002c02c8093287e02a435c80712d0e1b2c0884071824601c2049c00b0dc6024c054809f25b206740cc81052d0d02a60a281970216582204fc05900162ed44e9852f013e061439387930c7a08b43698152813f1ae437187b90d3204b2049c0590d721c2c31681aa808b14bc02c86b900161b8c25887070a72011434c84a70f720aac083809303321e4c39396870c7a068c10f87e481274b640c2801e808b14bc55392d90162088c298844f0d3e145c289844702f100f60918011900e04b2000c0010dce1b8c1988091008a012405440018002004436986d12b0e0244009c00b02590046000801100160242008c0110002000c048862b179a0cb400989d30832204c0618259007a4fbc05981eb0e4d00f64e980eb02ce1164014c3150a5e01c2009c32d179a1b1c36680030e960174601817d0142024c82683a5070e00a40b3848708ba0acc009402981221b3400186d1090e070a008c0010da61b34368951f098e120420f841d0022541c97a86c70d9a000c048800b179a274c39c817d0c06024c009c3150339004636984c70d8e00049b9841d06ee107ca8f84810da24acc24f86cd000602440058bcd13a61e1c1cb82e50e722fa41d0803d00220b5417f958701522c4c0908149019e051c3b08219091e4b42008c32d26da050c136809e800306940228049000202a4198400180920114054813d00d6046c01c86c70da61b34368814d002208dc1128221196e004c1868000802701148ce82db2941004636686d30d8e046c09e814d00920114014806b0072069431a856107960f1c008855f01e205844e98013000d03c61e383cb002202a40d288a901e2045416e831a829b4a2426381b1082905260488bcd00161b8c36386cd0da609e45f8805d0fe9050e5e6800b0dc650fc29c84eb098e0a7c13c8bf0824f05340a181270292313472081451bc50b8e199833105c606ea114c2290acd03f607e84a10a8a1fea182c34d052a05ec140877305f10c0e23e9623267d04260bb82fd0211094607d87e70119037619a825101b9069e1a19423034d06eeb2081ba801718c400540798c6201e20d5c6310355029e05381ba80cf019c0dd4029805206ea034c06903750bde63981ba85e313bc0dd405780ae06ea051c0a3037502ce31880b2811b02340dd405f8c62017a06bc0d70375099613281ba85c311340dd42dd8c9606ea16dc4bf0375073e0e781ba85a717040dd42d18bc206ea122c2450375013602681ba85932b040dd42c7ad7206ea15fcaad03750abe318838e855b335c0dd42a98b4a06ea153c98f03750a9616d81ba8547264c0dd42a1926a06ea14fc63114e10a6e64981ba853324840dd42918fde06ea142c367037509feb2781ba84f7)) (q (ReplayFast.packedGroup 6 0x52c2a4821104fe07241cf875f0c32098a031c1371736019461183370395015e0008c510026451c0809051076204f4272815f0fee04da027c65f2b5a0a9c1128136803f4144369804f0762108c272801f02be13dc464404f820e013c00f8065010e279c02b863907ae33d202bc19f1481013e08384f71736161c3c58011867a0b2a007c0130002314482892ef0202069409f806b001e14fc8a380e90792032413f814b026d003e000806b027e004c62892ef0202069436586c5170e00540078b49057e0a144e980110141005608086cf0d961b140ac8063009d003e08380a91002038c12486bb00ca003a009c00120a24bbc0d28039047601dc164821703ae004c2e98b15169200540c482088027000403b81d7042e08ec977905102020efc1508c51034a1b3c36286d3075a13940ac8057011602a4009824d284101de000823b25de069429f807700f1022e3698001034a08ec1df92ef20a204041508057007203ec36586c5172619c498b82e703ee0b4403c853e80af000407d8057048e0ccc33e874c811319f417640879e1234141eb8f0c80f30efc000803901f60404372852b055a1ecc10496eb2a3101de1df823b007203ec977810103ba01041ab86c500e614fc8a382a30a560ab45078095037a0212039c1d703ee2d24657405f89fa08ac27c851f157d01462ac859a809b0cc401dc001034900260798008805b03d4016402f801a0b5a005c52f01f60f040db82708013001c000800b036a056c82e8081034a00b4a9a946105be0634ab9938f02aa1d3408182a1231a103c8e880dd04960e240918008805b0004035800b000e417401681230ec900b60da815b081e41740c1818f0ece008c298400780020694005803b000e00b400080a30a6100b602c802d002200040d290e32c5e4892016c00100b2002c01d81a5000e017407d86e725b2094c02882db00be00b40398103041e11bc153801b01761b44364944b09120f040268141005e05bc43c82a50fea2a944d1833d22fd01ce19a81f4805b03ec16d92d90dce1ad4149808d019a0b4c527802d01f201f43ab92fe80bf1fcc0468528800f0c54003403b80b200ea02ec0fb0dce075c0fb87e701ca0a6202cc001034a14fa01dc00b035e3cc4011c00d019d004600081a50016274c1cb8555018e001c3b0851100220b941cc848f140227fc0118783001a0fba011c47b08f2136a008c001034a274c0058801000e1b9c188831501f605bc32e83e700ae15842e186cd0266081a005cc510022002c0008023034a1b9c29f82c901fe02ca011c0110dce00042b981a50a7e24b2008c00b0dce00040d286cf0ae614fc164801102c64c8488f943b0521004629f800100220c540cd8107013e02b4032823504ce2b52008c53f0051003e18a8ad480171b9c00081a50d8a1b2c36786d30ae614f4977905118a2002c03b80110052274c5d5800f019500460d2853d00160594373816f061e0c448e2855f0f0e53b432e848704aa0774172803301a600ec0ec85a2801724b48e2809c80131c84398970714d1000600080910016003416c40018122002c006800100be00dc0bd81af004614ac004801100b20bba011c00d012205ec01b800b0002017c14486df05821b8c0918281035a05ac062802308ee0bbc948823105d21f1c31583bf287e01e42b082d70c0630f49304059a4a2134c961855280ab0ba48d28280808711dc28986f4807b09442e18831020d000602a8295007a0004021849b28a609d409c853700be06bc9a182ee808700f4004800100b20cb483880430a6e4dc402f8003023a096c2ae405980b23f2c26281af1e1a486408582ee808700f4004800100b2041c02f8707000601740958e8321c64864294804280bb17cc25481ff0c1e147c0d78fb7066e16c201ec001007a11c427a83fd0a9a01cc24d813900ba016432a407388e2041c224805900e63fe43838fca80e70ff402ec4d313fd010e7628f2b0342202201ec001007a11a40838043071500f602f81070f820a243568479025605ac3aa92b10eee0b32000c055007a514c044800100e6041c2f9805d010e0cb405e8ca104660d5402184c2810f0ee41dd832080bb000c29a8fb6807b0004a1f80550659000603986b90dc618b40618539287e550c043803d0d3214bc18a805d0116126c39d80011f79022e34c8fb50da20c0404580bf057a30da02ec10708920a5201ec073018614e4aa180870c5a041c3e0803d00ba0c742b5403d8d7209d424d80a522520c5401e405d810e50fc29c86b90dc604343a386cd20ba022c014805d0579043629783151f69029613a849b04f602941ef87d8810f14e435c902906060dec04340c3821a14d404480c2821b022403994531f6e000c061407380be0a54087853508fa583416081af020e112417986b9025a004434c87cd107a10c40c18187095e00cc15a837b1236416ca298ee3177e0b14039810d1c75043e08387c1020e010c140410b82563992083c00d05f104160b9823d14b903f6006834c81d304fc07440f78d32074c10940f185c21b5a073c84504d502c636782f68113043c121406f8d9e09ca013c0fb096e03a402b801e8027438c048805701ce08bc0fa8800801f024410a4009801e57440d28089004e13cc280843f001e004c00587070b5a1a0c096806f023e062c0da840b109201f4004406f80de) (q (ReplayFast.packedGroup 6 0xdc28f86e5011a1b6c00b86a509a611d480a96e70f5a1e3414187b50fae00ac13e854f033e3b0200bc00d05dd004e0008015000607740078107002600341154013806e02342698c0d00750046008801500260fc40964013802a00442798018801f000429594bd0412013a001c01500261ad40018017003a48a4241800f00890076001801d00822c3a00ec00300261ad400a8017003a008c007c00f010d008ead693312ae5007600094470422000c00b86e50f36202c03e808101060eac1a28361006200040278135020210dc06882ea802f1b9414384b5297a0d84020880a802b00440754013802204b400986830029004e00e8001002607749188107288e08440468a43006e147c011922a80270004372801709120a0c04681a914861664008801d2462041c009845110561f8c88b829d044e0384115402b8d8a1b2c2af40178022005c096401d802204b200bc00302ee00541589573001f003c027401582ee018a008c00100061b9400b801111820054146959f00ee2634244826501cd005637280111182005c00a81070d32000c046801d001e00ac37c882b0fc607b44919117038e1664057402b80021a8452181a90131007600080170d32000c00e82110d6206a401f809920a2052c4d2401d8dca00444608037002e0054083851f0d32023436d8a4303da1a3c2fb8353003a071c01e855f0506011c04c84d10056199423a85b2808f00dc00b8015020e147c1a9859906da1e74174403d80064c8a00ed4770ad21f7c2ca4011802e07b400e84f30842004400b8015161e00dc083851f06a601347e2401d802e00545878107003a07b41a98fc680571b5401b401d8e5e0134008c0010cea00fc241868308e600dc00b8015020e147c34c80030dca023400884f3056e13340e3908303b206f412a81db01e21344b458047058e00ac00e861d045500ae1678075165d00460018037007a004494b8001039e121433a86990dca06f412f80f126a216840e04011807a00ac24286750006004412f9351282a0662008d0510d9e00f40158675007e00545878683020e000ca6d8b3918a209dc27284d9076200442c3403d800600f494b403f8002037c9778b62807b5b3c0ec92ef263100ae08484850cea1a0c00a80030cc2420c34e82ed0056076403f81348057000433a868305da019401581bd2a66022200ac00100061b9407d852b07860bf401f80150d6a230424182a9010a011433081ef0079005600082fd0a5600dc00a935924520134027800f007207f40c081fa802b000407d852b007e0bf400186830cea120c04281ef008a0244104801500dd01160dc95192631010600081b703ba120c7d69318802f000402081dd06a206dc07b8003011a00dc00b86770cea01a405b81070a3e420408b800d02e2025c3f884d3008a20a203ac68b225901a60008037002e19d40ee86b120662e94083851f00820d440468069022e003404b84d300ea1eb480d8450812f044c28a4069802e19dc0019080802f000402081b701ee07740468037010e005c26883ad0cbe40cc5218a8500d2025c5d28129020d025e05b8fac80d3120c2429025058614ac05581948083000402081d5036e03dc0ee80ed00061b9435a88c100d2120c24283ad1f5a02141618a850a5602ac05296348123000407d86e5000614ac1e182bb053600f61208096806708c4130402f877a11b2005c08d014e00040db80332d9e002c01b800d005e1b4415b828b02e20b640f68a2d02f500ce01786d1051e0adc00081bd005e0a3c019800d0da202ec06f81b7029e04ec01e84890bca0d7c04585d3080206444d2403d800200dc33d82e1076e010c0bd400b800200bc01b86c30da202ec06f81b7031a053c14688330ce60adc23994d502d2061c0c2800b0f0500be00080370d861b4436481a9036e16640539333005e1bdc41588270fda432c2c181e1025a323437381e1001a00f418485c305260bb404881e3100a001a01ec001007a0272053c00d05010296000824f07da047c0ca40a3900213c45db40a18bce08e40de81e306b9027e988830b0e81027609787bb02f605c456f92510b8e05a417783a9062d026e353815080e3139c296847703fd0056610817f00e20134828801480db003402a81be80bf007c0368fd90a8a3f5201dc03b00bd025601d80a8812300ec082408d807603f2013c03b004d022e01d8304811300ec1714087807602d203cc03b014d01de01d957a80e300ec063406f8076086a036c03b1491019e01d8a6080c700ec912405780762d1a027c03b0a8500a601d8332803f00ec29d401980da04b200ac03b0a8601c48e280a8802717e403383d92501003e3698c51001e005400981de802b007c000905125de1b2c0ac8b151046005400c85da8027007c009800120a24bbc08081a50d961b143698029075a2e1cad6950b288e04f41018453087a186404481f28053007c0078013000231440d286c50da6013c09e80570052274c37281f280af054c8c7960303e6114c12d8088809f00040ee801f001e004c0838c5120a24bbc08086cf0da607c4037823500ca5bd40a58ad516b22d3418a804f02ee026a027c0d9000208d425a87f5154a20dc0b683870afa013c19e8f1c809f0f5c1cd8bcf182a055a00fc00f00260004628905125de04040d286c50da614fc8a383c90ae6013c00f805700c6) (ReplayFast.packedGroup 5 0x68037035e0004004800f006e0234008812f0e361f2c0018005000e002c3738123011605ec2a880fb0086015421f83b7020208bc0fc86f103ee0b4403c827e8023001c140400fa5920012004c007050200dc002809d0119000e000800500061acc3398473075205a437380530622023401b8adf110a00bc08381f902f1001e00180052626041cafd808d006e001caf1800d0a8e1bec415882d0f461c6c174904523ee147c1f24007801a000c0029313020e57ec0468037000e0f340d7861708822cdc28f8200800f000401b808d0fe220bc3c4882d0e3620a43bc882b0f461a9c00180052626041cafd81cd062e0ba41a0832b05ea459495f81af159a185c02580b923ee082c09286e907261672002c00d000204b434c8003000e079c00282b905f60a2c005877b21020adc3e6800f0012000427084e30d6608fc05080130a4a012406080110161004e00084e309c208fc122807b043a56b407781ba80230004024805701ad003e000869905f61dec27084e303ce08bc11f800980522a8a002c001000604b40038009000a138cb48800b045e138411f83bf01f6040434c86b3223e003c12285c9040a19f439c8026801f000401c83bf020228fc06d8072800b00040019691001608bc01c8699006e4adc02d92b5004a00140fd4009800604b4003808b0d321acc3a090290a660a3c161837b0605001e0018007025a1acc34c8009011a0ba43ed88270f020b64000931102d21d04141809f00660572004c051020e023401b8b8505d1001e0bd8037011a001c00887da800f023401b832102f204bc3e580548007003400381070006023401b800907fa1dcc0ff4009800e041c001808d006e0a5c04686a5000600dc003852f0b79001e0008037001e023409787bb001a0024003821103d20d9404d82ef209e05ea003c08d001a140c0bd8009001a003c038808d000600dc177812f0f96001c289804309a607441db802106ca10fc033806c801f000c05340098002000c004801f000e03ec0058029195e3f74007811b00d6024c03080351f16028c6cd81b525d20864a30890301aa056c7ea80951cd638341d0818321f61cb2007c00100060024046800701f6002c007801b0c121bec41390cb00da00da007c0010006002400f8007005232bc07d803702661a040518c511516017c0c1809480130004001800b006e00e41178059011e07da003c003000e0164000805c800f000407d80030016007c0078103000e0024016801a801f003c006808d0a8e000c01b86fb0023209c8658054801f00340bd4003801a05ec00a8003001e041c00983530022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31290 : (runProg 6 (evenMask 217) (s31290,get4 s31290 0) p31290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h22 h30 h31 h32 h47 h64 h78 h86 h96 h106 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7843 u47 47),(R u1 Z4 1)⟩,⟨Z967,(R (R (R (R Z5150 u22 22) u86 86) u106 106) u112 112),Z967,Z967⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨(R u117 Z2784 117),Z7124,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4228 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5369,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6460 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7279,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4528 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u124 Z1435 124),Z5661,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2334,Z6781,Z2334,Z2334⟩,⟨(R u128 Z3244 128),Z7439,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5061 u22 22) u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨Z2634,Z6967,Z2634,Z2634⟩,⟨Z3591,Z7641,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5172 u22 22) u86 86) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2011,Z6270,Z2011,Z2011⟩,⟨(R u117 Z2835 117),Z7180,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u30 Z1299 30),Z5427,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2198,(R Z6577 u31 31),Z2198,Z2198⟩,⟨Z2999,(R Z7304 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z490 u106 106),(R Z4574 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u30 Z1507 30),(R Z5709 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2360,(R Z6851 u31 31),Z2360,Z2360⟩,⟨Z3351,Z7470,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5080 u22 22) u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u4 Z1838 4),Z6002,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),Z7012,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3682,(R Z7685 u47 47),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4134 u22 22) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1129,Z5231,Z1129,Z1129⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨(R u128 Z2890 128),(R Z7199 u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z317,Z4362,Z317,Z317⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨Z2233,Z6630,Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z7372,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4628,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),(R (R Z5761 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6902,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3413,Z7501,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5098 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6058,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z7047,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,(R Z7770 u31 31),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4167 u22 22) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1176,Z5305,Z1176,Z1176⟩,⟨Z2066,Z6386,Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z7246,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4474 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1379,(R Z5549 u106 106),Z1379,Z1379⟩,⟨(R u124 Z2276 124),Z6713,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7414 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4679,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1763 u106 106),Z5813,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6926,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z7584,Z3493,Z3493⟩⟩,⟨⟨Z917,(R (R Z5129 u22 22) u86 86),Z917,Z917⟩,⟨Z1949,Z6126,Z1949,Z1949⟩,⟨(R u117 Z2747 117),Z7078,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3778,Z7803,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5156 u22 22) u86 86) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨Z2806,(R Z7140 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),Z4239,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5378 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2143,Z6474,Z2143,Z2143⟩,⟨(R u57 Z2951 57),Z7285,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4540,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1453 30),(R Z5668 u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2344,Z6787,Z2344,Z2344⟩,⟨Z3256,(R Z7453 u31 31),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5065 u22 22) u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1816,Z5958,Z1816,Z1816⟩,⟨Z2648,Z6978,Z2648,Z2648⟩,⟨Z3619,(R Z7656 u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5177 u22 22) u86 86) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,Z6286,Z2016,Z2016⟩,⟨(R u117 Z2845 117),(R Z7185 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4314,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1316,Z5460,Z1316,Z1316⟩,⟨Z2217,(R Z6584 u31 31),Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R Z7334 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4584 u106 106),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1594,Z5723,Z1594,Z1594⟩,⟨Z2382,Z6861,Z2382,Z2382⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5084 u22 22) u86 86),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u68 Z1854 68),Z6014,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2697 124),(R Z7019 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3691,(R Z7703 u31 31),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4144 u22 22) u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,Z5254,Z1158,Z1158⟩,⟨Z2044,Z6336,Z2044,Z2044⟩,⟨(R u128 Z2896 128),(R Z7212 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z330,Z4378,Z330,Z330⟩,⟨Z1361,(R Z5522 u106 106),Z1361,Z1361⟩,⟨Z2238,Z6654,Z2238,Z2238⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7392 u47 47),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4642,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R (R Z5770 u106 106) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,(R Z6908 u31 31),Z2469,Z2469⟩,⟨Z3420,(R Z7509 u47 47),Z3420,Z3420⟩⟩,⟨⟨Z879,(R (R Z5104 u22 22) u86 86),Z879,Z879⟩,⟨(R u117 Z1911 117),Z6078,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2731 53),Z7053,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R (R Z7779 u31 31) u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4174 u22 22) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1180,Z5316,Z1180,Z1180⟩,⟨(R Z2078 u112 112),Z6406,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2931 121),(R Z7261 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4484,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1389,Z5557,Z1389,Z1389⟩,⟨(R Z2316 u47 47),Z6734,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3158,Z7421,Z3158,Z3158⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨Z1779,(R Z5819 u112 112),Z1779,Z1779⟩,⟨Z2585,Z6933,Z2585,Z2585⟩,⟨Z3505,(R Z7600 u31 31),Z3505,Z3505⟩⟩,⟨⟨Z938,(R (R Z5133 u22 22) u86 86),Z938,Z938⟩,⟨Z1957,Z6142,Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z7087,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3786,(R Z7809 u47 47),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5161 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1998 u47 47),Z6226,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2810 53),(R Z7155 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4256,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),(R Z5399 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2154,(R Z6498 u31 31),Z2154,Z2154⟩,⟨(R u57 Z2955 57),Z7294,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4556 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z5685,Z1487,Z1487⟩,⟨Z2348,Z6821,Z2348,Z2348⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7457 u31 31),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5071 u22 22) u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1825 4),Z5970,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2661,(R Z6989 u47 47),Z2661,Z2661⟩,⟨Z3644,Z7663,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5182 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2023,Z6302,Z2023,Z2023⟩,⟨Z2859,Z7190,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z269 78),Z4328,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1329,Z5476,Z1329,Z1329⟩,⟨Z2222,(R Z6594 u31 31),Z2222,Z2222⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7341,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z535,(R Z4596 u112 112),Z535,Z535⟩,⟨(R (R Z1602 u79 79) u96 96),Z5741,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6884,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3375,(R Z7480 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5090 u22 22) u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1862 68),Z6022,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2706 124),(R Z7031 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3710,(R Z7715 u47 47),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4152 u22 22) u86 86) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1164,(R Z5275 u106 106),Z1164,Z1164⟩,⟨Z2052,Z6350,Z2052,Z2052⟩,⟨(R u128 Z2902 128),Z7227,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4386,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1369,Z5531,Z1369,Z1369⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7402 u31 31),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4656 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,(R Z5785 u106 106),Z1712,Z1712⟩,⟨(R (R Z2478 u47 47) u64 64),Z6912,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3445,(R Z7534 u31 31),Z3445,Z3445⟩⟩,⟨⟨Z892,(R (R (R Z5108 u22 22) u86 86) u112 112),Z892,Z892⟩,⟨Z1919,Z6094,Z1919,Z1919⟩,⟨(R u117 Z2738 117),Z7069,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R Z7785 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4182 u22 22) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1205 u22 22),Z5352,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2082 u112 112),Z6418,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2935 121),Z7267,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4499,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1393,(R Z5568 u112 112),Z1393,Z1393⟩,⟨(R Z2321 u47 47),Z6743,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3209 u94 94),Z7427,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u78 Z632 78),Z4708,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1789,Z5834,Z1789,Z1789⟩,⟨Z2602,Z6938,Z2602,Z2602⟩,⟨Z3543,(R Z7615 u47 47),Z3543,Z3543⟩⟩,⟨⟨Z943,(R (R Z5139 u22 22) u86 86),Z943,Z943⟩,⟨Z1963,(R Z6160 u47 47),Z1963,Z1963⟩,⟨(R u53 Z2755 53),Z7107,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3795,(R Z7820 u47 47),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z5166 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,Z6246,Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z7174,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4276 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z5407,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,(R Z6524 u47 47),Z2159,Z2159⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7299,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4566 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1498 u94 94),(R Z5691 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2353,Z6831,Z2353,Z2353⟩,⟨Z3331,Z7463,Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5076 u22 22) u86 86),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u4 Z1833 4),Z5982,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,(R Z7005 u31 31),Z2666,Z2666⟩,⟨Z3671,(R Z7675 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4126 u22 22) u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5188 u22 22) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2027,(R Z6314 u31 31),Z2027,Z2027⟩,⟨(R Z2881 u64 64),Z7195,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z290 15),Z4340,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1337 u94 94),(R Z5493 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2226,Z6610,Z2226,Z2226⟩,⟨(R u121 Z3037 121),(R Z7365 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4614,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5753 u106 106),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2444,Z6895,Z2444,Z2444⟩,⟨Z3382,(R Z7486 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5094 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1874 53),Z6042,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2715,Z7038,Z2715,Z2715⟩,⟨Z3719,Z7723,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4160 u22 22) u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1169,(R Z5294 u112 112),Z1169,Z1169⟩,⟨Z2057,Z6370,Z2057,Z2057⟩,⟨Z2908,(R Z7235 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z345 4),Z4408,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1374,Z5538,Z1374,Z1374⟩,⟨Z2264,Z6682,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7408 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4668 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1750,Z5802,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6921,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,Z7567,Z3467,Z3467⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5113 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1939,Z6112,Z1939,Z1939⟩,⟨(R u117 Z2742 117),Z7074,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3761,(R (R Z7791 u31 31) u47 47),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4186 u22 22) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5361,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z7272,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,Z4512,Z384,Z384⟩,⟨Z1423,Z5582,Z1423,Z1423⟩,⟨Z2326,(R Z6761 u47 47),Z2326,Z2326⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7432,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z644,Z4732,Z644,Z644⟩,⟨Z1797,(R Z5845 u112 112),Z1797,Z1797⟩,⟨Z2610,(R Z6943 u47 47),Z2610,Z2610⟩,⟨Z3575,(R Z7634 u31 31),Z3575,Z3575⟩⟩,⟨⟨Z958,(R (R Z5144 u22 22) u86 86),Z958,Z958⟩,⟨Z1967,Z6178,Z1967,Z1967⟩,⟨(R u53 Z2761 53),(R Z7115 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3806,(R Z7834 u47 47),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7846 u47 47),(R u1 Z8 1)⟩,⟨Z968,(R (R (R Z5151 u22 22) u86 86) u106 106),Z968,Z968⟩,⟨Z1972,Z6206,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z7137 u31 31),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4236,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,Z5371,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),(R Z7280 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4532,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u124 Z1436 124),(R Z5663 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2336,Z6782,Z2336,Z2336⟩,⟨(R u128 Z3245 128),Z7440,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5062 u22 22) u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1813,Z5862,Z1813,Z1813⟩,⟨Z2635,(R Z6968 u47 47),Z2635,Z2635⟩,⟨Z3595,(R Z7652 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5173 u22 22) u86 86) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2012,Z6274,Z2012,Z2012⟩,⟨(R u117 Z2836 117),Z7181,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,Z4296,Z225,Z225⟩,⟨(R u30 Z1300 30),Z5429,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2210 u47 47),(R Z6578 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),Z7305,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,(R Z4575 u106 106),Z493,Z493⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5713 u106 106),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2362,(R (R Z6853 u31 31) u47 47),Z2362,Z2362⟩,⟨Z3352,(R Z7471 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z5081 u22 22) u86 86) u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u60 60),(R Z7013 u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3684,(R Z7699 u31 31),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4136 u22 22) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z5233,Z1135,Z1135⟩,⟨Z2033,Z6330,Z2033,Z2033⟩,⟨Z2891,Z7200,Z2891,Z2891⟩⟩,⟨⟨Z323,Z4368,Z323,Z323⟩,⟨Z1343,Z5504,Z1343,Z1343⟩,⟨Z2234,Z6634,Z2234,Z2234⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7373,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),(R Z5763 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6904,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3415,(R Z7503 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5100 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z6070,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2727 53),Z7048,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3733,(R Z7771 u31 31),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4168 u22 22) u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1177,Z5308,Z1177,Z1177⟩,⟨Z2068,Z6394,Z2068,Z2068⟩,⟨(R u57 Z2928 57),(R Z7257 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4476 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1384,(R Z5550 u106 106),Z1384,Z1384⟩,⟨(R u124 Z2278 124),Z6716,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7417,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4680,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1764 u106 106),Z5816,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2560,Z6928,Z2560,Z2560⟩,⟨Z3495,(R Z7585 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z924,(R (R Z5130 u22 22) u86 86),Z924,Z924⟩,⟨Z1951,(R Z6134 u31 31),Z1951,Z1951⟩,⟨(R u117 Z2748 117),(R Z7079 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,Z7804,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5157 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,Z6218,Z1976,Z1976⟩,⟨(R u53 Z2807 53),(R Z7141 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4240,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1265 121),(R Z5380 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2147,Z6478,Z2147,Z2147⟩,⟨(R u57 Z2952 57),(R Z7287 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4546,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1473 u31 31),(R Z5670 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2345,Z6788,Z2345,Z2345⟩,⟨Z3263,(R Z7454 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5066 u22 22) u86 86) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨Z2649,(R Z6979 u47 47),Z2649,Z2649⟩,⟨Z3620,(R (R Z7657 u31 31) u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z5178 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,Z6294,Z2018,Z2018⟩,⟨(R u117 Z2846 117),Z7186,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4322,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨Z1317,Z5462,Z1317,Z1317⟩,⟨Z2219,(R Z6586 u31 31),Z2219,Z2219⟩,⟨(R u57 Z3014 57),Z7335,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4588 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1597,Z5730,Z1597,Z1597⟩,⟨(R u78 Z2383 78),(R Z6871 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,(R Z7476 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R (R Z5086 u22 22) u86 86),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u68 Z1857 68),Z6016,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2700 124),Z7023,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3696,Z7706,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4146 u22 22) u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,Z5264,Z1160,Z1160⟩,⟨Z2045,(R Z6338 u47 47),Z2045,Z2045⟩,⟨Z2897,(R Z7218 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R Z332 u79 79),Z4380,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1363 u31 31),(R Z5525 u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2239,Z6658,Z2239,Z2239⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7395 u47 47),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4644,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R (R Z5772 u106 106) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6909,Z2472,Z2472⟩,⟨Z3422,Z7516,Z3422,Z3422⟩⟩,⟨⟨(R Z885 u22 22),(R (R (R Z5105 u22 22) u86 86) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1913 117),Z6082,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2735 53),Z7054,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,(R Z7782 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4175 u22 22) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1181,(R Z5317 u106 106),Z1181,Z1181⟩,⟨Z2079,Z6408,Z2079,Z2079⟩,⟨(R u121 Z2932 121),(R (R Z7262 u31 31) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4488 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1390,(R Z5559 u112 112),Z1390,Z1390⟩,⟨(R Z2318 u47 47),(R Z6739 u31 31),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3179 u64 64),Z7423,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4696,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1782,(R Z5821 u112 112),Z1782,Z1782⟩,⟨Z2598,Z6934,Z2598,Z2598⟩,⟨Z3506,(R Z7601 u31 31),Z3506,Z3506⟩⟩,⟨⟨Z940,(R (R Z5134 u22 22) u86 86),Z940,Z940⟩,⟨Z1959,Z6146,Z1959,Z1959⟩,⟨(R u117 Z2752 117),Z7089,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3787,Z7810,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R Z5163 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u47 47),Z6234,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2817 53),(R Z7160 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4266,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),(R Z5401 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2156,Z6502,Z2156,Z2156⟩,⟨(R u57 Z2956 57),Z7295,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4558 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R Z5687 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2349,Z6823,Z2349,Z2349⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),(R (R Z7458 u31 31) u47 47),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5072 u22 22) u86 86),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u4 Z1827 4),Z5972,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2662,(R Z7001 u31 31),Z2662,Z2662⟩,⟨Z3645,(R Z7664 u47 47),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5183 u22 22) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6304,Z2024,Z2024⟩,⟨Z2865,Z7191,Z2865,Z2865⟩⟩,⟨⟨(R Z277 u86 86),(R Z4332 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1330,Z5479,Z1330,Z1330⟩,⟨Z2223,(R Z6596 u31 31),Z2223,Z2223⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7350 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z540 u79 79),Z4604,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5745,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2438,Z6885,Z2438,Z2438⟩,⟨Z3376,Z7481,Z3376,Z3376⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z5091 u22 22) u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1863 68),Z6030,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2707 124),Z7032,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3713,Z7718,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4154 u22 22) u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,Z5281,Z1165,Z1165⟩,⟨Z2053,Z6354,Z2053,Z2053⟩,⟨(R u128 Z2903 128),(R Z7229 u31 31),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4394 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨Z2243,Z6674,Z2243,Z2243⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7405,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4658 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,(R Z5788 u106 106),Z1729,Z1729⟩,⟨(R (R Z2479 u47 47) u64 64),Z6913,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3460,(R Z7535 u31 31),Z3460,Z3460⟩⟩,⟨⟨Z899,(R (R Z5109 u22 22) u86 86),Z899,Z899⟩,⟨Z1924,Z6102,Z1924,Z1924⟩,⟨(R u117 Z2739 117),Z7070,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3758,(R Z7787 u31 31),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4183 u22 22) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1215,(R Z5353 u106 106),Z1215,Z1215⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7268,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4500,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5570 u112 112),Z1394,Z1394⟩,⟨Z2322,(R Z6745 u47 47),Z2322,Z2322⟩,⟨Z3211,Z7428,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z633 78),Z4714,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1790,(R Z5841 u112 112),Z1790,Z1790⟩,⟨Z2606,Z6939,Z2606,Z2606⟩,⟨Z3546,Z7619,Z3546,Z3546⟩⟩,⟨⟨Z945,(R (R Z5140 u22 22) u86 86),Z945,Z945⟩,⟨Z1964,Z6162,Z1964,Z1964⟩,⟨(R u53 Z2756 53),(R Z7109 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3799,(R Z7824 u47 47),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z5168 u22 22) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2008,(R Z6258 u31 31),Z2008,Z2008⟩,⟨(R u53 Z2822 53),Z7176,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4286 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z5414,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2161,Z6526,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z7300,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4568 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1499,(R Z5692 u112 112),Z1499,Z1499⟩,⟨Z2354,Z6833,Z2354,Z2354⟩,⟨Z3337,Z7464,Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5077 u22 22) u86 86),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u4 Z1834 4),Z5986,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,(R (R Z7006 u31 31) u47 47),Z2667,Z2667⟩,⟨Z3675,Z7678,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4128 u22 22) u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5189 u22 22) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2028,(R Z6316 u31 31),Z2028,Z2028⟩,⟨(R Z2883 u64 64),Z7196,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4344 u112 112),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨Z1338,Z5494,Z1338,Z1338⟩,⟨Z2228,Z6614,Z2228,Z2228⟩,⟨(R u121 Z3038 121),(R Z7366 u31 31),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4616,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5755 u106 106),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2448 u112 112),Z6897,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3384,Z7489,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5095 u22 22) u86 86) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z6046,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z7039,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3722,(R Z7724 u47 47),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4162 u22 22) u86 86) u112 112),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1172,(R Z5296 u112 112),Z1172,Z1172⟩,⟨Z2059,Z6374,Z2059,Z2059⟩,⟨(R u57 Z2914 57),(R Z7239 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4414,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1375,Z5540,Z1375,Z1375⟩,⟨(R Z2266 u60 60),(R Z6690 u47 47),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7409,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4672 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1760 u106 106),Z5805,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6923 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,Z7574,Z3488,Z3488⟩⟩,⟨⟨Z914,(R (R Z5114 u22 22) u86 86),Z914,Z914⟩,⟨Z1941,Z6114,Z1941,Z1941⟩,⟨(R u117 Z2743 117),Z7075,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3762,(R Z7792 u31 31),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4187 u22 22) u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1231 u86 86),Z5362,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),Z7273,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R Z4516 u106 106),Z387,Z387⟩,⟨(R u124 Z1424 124),Z5583,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2328,(R Z6770 u31 31),Z2328,Z2328⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7435 u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z645,(R (R Z5057 u22 22) u86 86),Z645,Z645⟩,⟨Z1802,(R Z5846 u112 112),Z1802,Z1802⟩,⟨Z2611,Z6944,Z2611,Z2611⟩,⟨Z3581,Z7637,Z3581,Z3581⟩⟩,⟨⟨Z961,(R (R Z5146 u22 22) u86 86),Z961,Z961⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨(R u117 Z2780 117),Z7120,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3823,Z7835,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R (R Z5153 u22 22) u86 86) u106 106),Z969,Z969⟩,⟨Z1973,Z6210,Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z7138 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4237,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R Z5374 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z7281,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1441 u96 96),(R Z5664 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2339,(R Z6784 u31 31),Z2339,Z2339⟩,⟨(R u128 Z3246 128),(R Z7441 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5063 u22 22) u86 86) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1814,Z5871,Z1814,Z1814⟩,⟨Z2639,(R Z6973 u31 31),Z2639,Z2639⟩,⟨Z3596,(R Z7654 u31 31),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5174 u22 22) u86 86) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,Z6278,Z2013,Z2013⟩,⟨(R u117 Z2843 117),Z7182,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4308,Z228,Z228⟩,⟨Z1302,(R Z5444 u106 106),Z1302,Z1302⟩,⟨(R Z2212 u47 47),(R Z6580 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),Z7308,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4576 u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1590,(R Z5715 u106 106),Z1590,Z1590⟩,⟨Z2365,Z6857,Z2365,Z2365⟩,⟨Z3353,Z7472,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5082 u22 22) u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1851 68),Z6010,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z7016,Z2693,Z2693⟩,⟨Z3688,(R Z7700 u31 31),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4142 u22 22) u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1153 u31 31),Z5234,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2034,Z6332,Z2034,Z2034⟩,⟨(R u128 Z2893 128),Z7209,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4374,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1349,Z5505,Z1349,Z1349⟩,⟨Z2236,(R Z6642 u47 47),Z2236,Z2236⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7385 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),(R Z5766 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z6905,Z2465,Z2465⟩,⟨Z3417,Z7506,Z3417,Z3417⟩⟩,⟨⟨Z859,(R (R Z5101 u22 22) u86 86),Z859,Z859⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),(R Z7050 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R Z7772 u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4169 u22 22) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1178,Z5312,Z1178,Z1178⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,⟨(R u57 Z2929 57),(R Z7259 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4480,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1386,(R Z5552 u112 112),Z1386,Z1386⟩,⟨(R (R Z2290 u106 106) u112 112),Z6725,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7419,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4686,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1765,(R Z5817 u112 112),Z1765,Z1765⟩,⟨Z2576,(R Z6929 u47 47),Z2576,Z2576⟩,⟨Z3498,Z7586,Z3498,Z3498⟩⟩,⟨⟨Z930,(R (R (R Z5131 u22 22) u86 86) u112 112),Z930,Z930⟩,⟨Z1954,(R Z6136 u31 31),Z1954,Z1954⟩,⟨(R u117 Z2749 117),Z7080,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3782,(R Z7805 u47 47),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5158 u22 22) u86 86) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,(R Z6222 u47 47),Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R (R Z7142 u31 31) u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z181 1),Z4252,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1268 121),(R Z5381 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2149,(R Z6482 u47 47),Z2149,Z2149⟩,⟨(R u57 Z2953 57),(R Z7290 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4548,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5676,Z1484,Z1484⟩,⟨Z2346,Z6789,Z2346,Z2346⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7455 u31 31),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5067 u22 22) u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2658,(R Z6983 u31 31),Z2658,Z2658⟩,⟨Z3641,(R Z7658 u31 31),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5179 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,Z6298,Z2021,Z2021⟩,⟨(R u117 Z2847 117),Z7188,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4324,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1322,(R Z5469 u106 106),Z1322,Z1322⟩,⟨Z2220,(R (R Z6590 u31 31) u47 47),Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z7339,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,Z4590,Z517,Z517⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5736 u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u78 Z2384 78),(R Z6875 u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,Z7477,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z5087 u22 22) u86 86),Z758,Z758⟩,⟨(R u68 Z1859 68),(R Z6018 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2701 124),(R Z7024 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3707,Z7707,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4148 u22 22) u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨Z2047,(R Z6340 u47 47),Z2047,Z2047⟩,⟨(R u128 Z2899 128),Z7220,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4382 u106 106),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1364 u31 31),Z5528,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2240,(R Z6662 u47 47),Z2240,Z2240⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7399,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4648,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1703 65),(R Z5781 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6910,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3424,Z7518,Z3424,Z3424⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5106 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1914 117),Z6086,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2736 53),(R Z7059 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R Z7783 u31 31),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4176 u22 22) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1182,Z5332,Z1182,Z1182⟩,⟨(R Z2080 u112 112),(R Z6414 u31 31),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2933 121),(R Z7263 u31 31),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4496,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1391,Z5564,Z1391,Z1391⟩,⟨(R Z2319 u47 47),Z6740,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u128 Z3195 128),(R Z7425 u31 31),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R Z624 u14 14),Z4704,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1787,(R Z5822 u112 112),Z1787,Z1787⟩,⟨Z2599,Z6935,Z2599,Z2599⟩,⟨Z3536,(R (R Z7602 u31 31) u47 47),Z3536,Z3536⟩⟩,⟨⟨Z941,(R (R Z5136 u22 22) u86 86),Z941,Z941⟩,⟨Z1961,Z6150,Z1961,Z1961⟩,⟨Z2753,Z7091,Z2753,Z2753⟩,⟨Z3789,(R Z7812 u47 47),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R (R Z5164 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2004,Z6238,Z2004,Z2004⟩,⟨(R u53 Z2819 53),(R Z7164 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4268,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1276 121),(R Z5402 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z6510,Z2157,Z2157⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7296,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z436,(R Z4560 u106 106),Z436,Z436⟩,⟨(R Z1496 u94 94),(R Z5688 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2350,Z6825,Z2350,Z2350⟩,⟨Z3317,(R Z7459 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5073 u22 22) u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1828 4),Z5974,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2663,(R Z7003 u31 31),Z2663,Z2663⟩,⟨Z3649,(R Z7670 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u22 22) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z5185 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2025,Z6306,Z2025,Z2025⟩,⟨Z2878,(R Z7193 u31 31),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4334,Z281,Z281⟩,⟨(R Z1335 u94 94),Z5486,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7362 u31 31),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4606,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5748,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2439,Z6886,Z2439,Z2439⟩,⟨Z3378,(R Z7483 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z5092 u22 22) u86 86) u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u68 Z1864 68),Z6034,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2709 124),(R Z7034 u47 47),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3716,Z7719,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4156 u22 22) u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1166,Z5283,Z1166,Z1166⟩,⟨Z2055,Z6358,Z2055,Z2055⟩,⟨Z2904,Z7232,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z340 4),(R Z4396 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1372,Z5534,Z1372,Z1372⟩,⟨Z2253,(R Z6678 u47 47),Z2253,Z2253⟩,⟨(R u124 Z3098 124),Z7406,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4660 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1734,Z5794,Z1734,Z1734⟩,⟨(R Z2480 u64 64),(R Z6914 u47 47),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3462,(R (R Z7536 u31 31) u47 47),Z3462,Z3462⟩⟩,⟨⟨Z905,(R (R Z5110 u22 22) u86 86),Z905,Z905⟩,⟨Z1935,Z6106,Z1935,Z1935⟩,⟨(R u117 Z2740 117),Z7071,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3759,(R (R Z7788 u31 31) u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4184 u22 22) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1218,(R Z5356 u112 112),Z1218,Z1218⟩,⟨(R u57 Z2086 57),Z6426,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z7269 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4506,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1395 32),(R Z5571 u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2323,(R Z6755 u31 31),Z2323,Z2323⟩,⟨(R (R Z3232 u47 47) u64 64),Z7430,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4716,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1792,(R Z5842 u112 112),Z1792,Z1792⟩,⟨Z2607,Z6940,Z2607,Z2607⟩,⟨Z3550,(R Z7620 u47 47),Z3550,Z3550⟩⟩,⟨⟨Z954,(R (R (R Z5141 u22 22) u86 86) u112 112),Z954,Z954⟩,⟨Z1965,Z6170,Z1965,Z1965⟩,⟨(R u53 Z2758 53),Z7112,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3801,(R Z7827 u47 47),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R (R Z5170 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2009,Z6262,Z2009,Z2009⟩,⟨(R u117 Z2833 117),Z7177,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4288 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1282,Z5417,Z1282,Z1282⟩,⟨Z2162,(R Z6570 u31 31),Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z7301,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4572 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5703,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2356,Z6835,Z2356,Z2356⟩,⟨Z3339,(R Z7465 u47 47),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R (R Z5078 u22 22) u86 86) u106 106),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u4 Z1836 4),(R Z5994 u31 31),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,(R Z7007 u31 31),Z2672,Z2672⟩,⟨Z3677,(R Z7679 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4130 u22 22) u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5192 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2029,Z6318,Z2029,Z2029⟩,⟨(R Z2884 u64 64),Z7197,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),Z4350,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1339 u94 94),Z5498,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R Z6618 u47 47),Z2230,Z2230⟩,⟨(R u121 Z3039 121),(R (R Z7367 u31 31) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R u32 Z1623 32),(R Z5757 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6898 u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5096 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z6050,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),Z7042,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3726,(R Z7727 u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4164 u22 22) u86 86) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1174,Z5299,Z1174,Z1174⟩,⟨Z2060,Z6378,Z2060,Z2060⟩,⟨(R u57 Z2917 57),Z7242,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4416,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1377,(R (R Z5544 u106 106) u112 112),Z1377,Z1377⟩,⟨(R Z2267 u60 60),(R Z6692 u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7411,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4676,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1761,Z5809,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6924,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z7575 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5127 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1942,Z6118,Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z7076,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3763,(R (R Z7794 u31 31) u47 47),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4188 u22 22) u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5366 u112 112),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u121 Z2121 121),Z6450,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2941 121),Z7274,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1429 124),Z5586,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2330,(R Z6776 u47 47),Z2330,Z2330⟩,⟨(R (R Z3237 u31 31) u47 47),Z7437,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z5058 u22 22) u86 86),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1803,(R Z5848 u112 112),Z1803,Z1803⟩,⟨Z2613,(R Z6956 u47 47),Z2613,Z2613⟩,⟨Z3585,Z7639,Z3585,Z3585⟩⟩,⟨⟨Z964,(R (R (R Z5148 u22 22) u86 86) u106 106),Z964,Z964⟩,⟨Z1969,Z6186,Z1969,Z1969⟩,⟨(R u117 Z2781 117),Z7122,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3826,(R Z7837 u47 47),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,(R (R (R Z5155 u22 22) u86 86) u106 106),Z970,Z970⟩,⟨Z1974,Z6213,Z1974,Z1974⟩,⟨(R Z2805 u86 86),(R Z7139 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z175,Z4238,Z175,Z175⟩,⟨(R u57 Z1242 57),(R Z5376 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),Z6470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2946,(R Z7284 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),Z4538,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5665 u106 106) u112 112),Z1447,Z1447⟩,⟨Z2342,Z6785,Z2342,Z2342⟩,⟨(R u128 Z3247 128),Z7442,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5064 u22 22) u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨Z2645,Z6976,Z2645,Z2645⟩,⟨Z3613,(R Z7655 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5176 u22 22) u86 86) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2014,(R Z6284 u47 47),Z2014,Z2014⟩,⟨(R u117 Z2844 117),Z7184,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4312,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u30 Z1305 30),Z5448,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2216,(R Z6582 u31 31),Z2216,Z2216⟩,⟨(R u57 Z3012 57),Z7315,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4582 u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1592,Z5721,Z1592,Z1592⟩,⟨(R Z2372 u14 14),(R Z6860 u47 47),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨Z3355,Z7474,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5083 u22 22) u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u68 Z1853 68),Z6012,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2694 124),Z7018,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3690,(R (R Z7702 u31 31) u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4143 u22 22) u86 86),Z88,Z88⟩,⟨Z1157,(R Z5248 u106 106),Z1157,Z1157⟩,⟨Z2038,Z6334,Z2038,Z2038⟩,⟨(R u128 Z2894 128),Z7210,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z329 u79 79),Z4376,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1355,Z5521,Z1355,Z1355⟩,⟨Z2237,Z6646,Z2237,Z2237⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7389 u47 47),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1694 65),(R (R Z5769 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z6906,Z2467,Z2467⟩,⟨Z3418,Z7508,Z3418,Z3418⟩⟩,⟨⟨Z864,(R (R Z5103 u22 22) u86 86),Z864,Z864⟩,⟨(R u117 Z1909 117),Z6077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2729 53),Z7051,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R (R Z7773 u31 31) u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4170 u22 22) u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1179,Z5315,Z1179,Z1179⟩,⟨(R Z2077 u112 112),Z6404,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2930 121),(R Z7260 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4482,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1388,Z5555,Z1388,Z1388⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7420 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z595,Z4688,Z595,Z595⟩,⟨Z1773,(R Z5818 u112 112),Z1773,Z1773⟩,⟨Z2581,Z6930,Z2581,Z2581⟩,⟨Z3500,(R Z7599 u31 31),Z3500,Z3500⟩⟩,⟨⟨Z935,(R (R Z5132 u22 22) u86 86),Z935,Z935⟩,⟨Z1955,Z6138,Z1955,Z1955⟩,⟨(R u117 Z2750 117),Z7083,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3784,Z7806,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z5159 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,(R Z6224 u47 47),Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7146,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4254,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),(R Z5390 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z6486,Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z7293,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4552,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5680 u112 112),Z1485,Z1485⟩,⟨Z2347,(R Z6790 u47 47),Z2347,Z2347⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7456 u31 31),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z5069 u22 22) u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1822 4),Z5966,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2660,Z6988,Z2660,Z2660⟩,⟨Z3642,Z7661,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z5181 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,Z6300,Z2022,Z2022⟩,⟨(R u117 Z2848 117),Z7189,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4326,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1328,(R Z5471 u106 106),Z1328,Z1328⟩,⟨Z2221,(R (R Z6592 u31 31) u47 47),Z2221,Z2221⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7340 u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z529,Z4592,Z529,Z529⟩,⟨(R Z1601 u96 96),Z5738,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u78 Z2394 78),(R Z6878 u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3373,Z7479,Z3373,Z3373⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5088 u22 22) u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u68 Z1860 68),(R Z6020 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2703 124),(R Z7028 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3708,Z7708,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4150 u22 22) u86 86) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,(R Z5273 u106 106),Z1163,Z1163⟩,⟨Z2050,Z6342,Z2050,Z2050⟩,⟨(R u128 Z2900 128),(R Z7224 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z334,(R Z4384 u106 106),Z334,Z334⟩,⟨Z1368,Z5530,Z1368,Z1368⟩,⟨Z2241,(R Z6664 u47 47),Z2241,Z2241⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7400,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4652 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,(R Z5784 u106 106),Z1706,Z1706⟩,⟨(R (R Z2477 u47 47) u64 64),Z6911,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3430,(R Z7533 u31 31),Z3430,Z3430⟩⟩,⟨⟨Z888,(R (R Z5107 u22 22) u86 86),Z888,Z888⟩,⟨(R u117 Z1917 117),(R Z6090 u47 47),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2737 117),Z7068,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3743,(R (R Z7784 u31 31) u47 47),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4181 u22 22) u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1191 32),Z5334,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2081 u112 112),(R Z6416 u31 31),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2934 121),Z7266,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4498,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1392,(R Z5566 u112 112),Z1392,Z1392⟩,⟨Z2320,Z6742,Z2320,Z2320⟩,⟨(R u128 Z3196 128),Z7426,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4706,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1788,Z5830,Z1788,Z1788⟩,⟨Z2601,(R Z6937 u31 31),Z2601,Z2601⟩,⟨Z3540,(R Z7603 u31 31),Z3540,Z3540⟩⟩,⟨⟨Z942,(R (R Z5137 u22 22) u86 86),Z942,Z942⟩,⟨Z1962,Z6154,Z1962,Z1962⟩,⟨(R u53 Z2754 53),Z7103,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3793,Z7819,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5165 u22 22) u86 86) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2005,Z6242,Z2005,Z2005⟩,⟨(R u53 Z2820 53),(R Z7167 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4274 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1277 121),Z5406,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2158,Z6518,Z2158,Z2158⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7298 u31 31),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z440,(R (R Z4564 u106 106) u112 112),Z440,Z440⟩,⟨(R Z1497 u94 94),(R Z5689 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2351,(R Z6830 u31 31),Z2351,Z2351⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5074 u22 22) u86 86),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u4 Z1831 4),Z5978,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,(R Z7004 u31 31),Z2665,Z2665⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4124 u22 22) u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5186 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2026,Z6308,Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z7194,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4338,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1336 u94 94),(R Z5492 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2225,Z6606,Z2225,Z2225⟩,⟨(R u121 Z3036 121),(R Z7364 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z543,Z4608,Z543,Z543⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5749,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2441,(R Z6892 u31 31),Z2441,Z2441⟩,⟨Z3380,Z7484,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5093 u22 22) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u124 Z2710 124),Z7037,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3718,(R Z7720 u47 47),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4158 u22 22) u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1167,Z5290,Z1167,Z1167⟩,⟨Z2056,(R Z6366 u31 31),Z2056,Z2056⟩,⟨(R u128 Z2905 128),Z7234,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4406,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1373,(R Z5535 u112 112),Z1373,Z1373⟩,⟨Z2255,(R Z6680 u47 47),Z2255,Z2255⟩,⟨(R u124 Z3102 124),Z7407,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4666 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1744,(R Z5800 u112 112),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6920,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7558 u47 47),Z3465,Z3465⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5111 u22 22) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1937,Z6110,Z1937,Z1937⟩,⟨(R u117 Z2741 117),(R Z7073 u31 31),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3760,(R Z7789 u31 31),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4185 u22 22) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5359,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),Z6430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z7270,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4508,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1418 u60 60),Z5577,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2325,Z6758,Z2325,Z2325⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7431 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4720,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1796,(R Z5843 u112 112),Z1796,Z1796⟩,⟨Z2608,Z6942,Z2608,Z2608⟩,⟨Z3574,(R Z7627 u47 47),Z3574,Z3574⟩⟩,⟨⟨Z956,(R (R Z5142 u22 22) u86 86),Z956,Z956⟩,⟨Z1966,Z6174,Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7114,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3803,(R Z7830 u47 47),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z5171 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2010,Z6266,Z2010,Z2010⟩,⟨(R u117 Z2834 117),(R Z7179 u31 31),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,(R Z5424 u112 112),Z1288,Z1288⟩,⟨Z2189,(R Z6576 u31 31),Z2189,Z2189⟩,⟨(R u121 Z2981 121),Z7303,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4573 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5704,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2359,(R Z6848 u31 31),Z2359,Z2359⟩,⟨Z3341,Z7466,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5079 u22 22) u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1837 4),Z5998,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z7010,Z2678,Z2678⟩,⟨Z3680,(R Z7682 u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4132 u22 22) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1070 u86 86),Z5218,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨(R Z2885 u64 64),Z7198,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z304,Z4352,Z304,Z304⟩,⟨(R Z1340 u94 94),Z5501,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2232,Z6622,Z2232,Z2232⟩,⟨(R u121 Z3040 121),(R Z7368 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4624 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5759 u106 106),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6901,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3412,Z7499,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5097 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6054,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R Z7044 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R Z7730 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4166 u22 22) u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1175,Z5303,Z1175,Z1175⟩,⟨Z2062,Z6382,Z2062,Z2062⟩,⟨(R u57 Z2921 57),(R Z7245 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4472,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1378,(R Z5547 u106 106),Z1378,Z1378⟩,⟨(R Z2268 u60 60),Z6694,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7412,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1762 u106 106),Z5812,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6925,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z7576,Z3491,Z3491⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5128 u22 22) u86 86) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1945,Z6122,Z1945,Z1945⟩,⟨(R u117 Z2745 117),Z7077,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3775,(R Z7800 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4212,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1233 u96 96),Z5368,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2123 121),Z6452,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2942 121),(R Z7275 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1430 124),(R Z5653 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2332,Z6779,Z2332,Z2332⟩,⟨(R u128 Z3243 128),Z7438,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5059 u22 22) u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1805,(R Z5849 u112 112),Z1805,Z1805⟩,⟨Z2623,Z6965,Z2623,Z2623⟩,⟨Z3589,(R Z7640 u47 47),Z3589,Z3589⟩⟩,⟨⟨Z966,(R (R (R Z5149 u22 22) u86 86) u106 106),Z966,Z966⟩,⟨Z1970,Z6190,Z1970,Z1970⟩,⟨(R u117 Z2782 117),Z7123,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3827,(R Z7840 u47 47),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31290 ok31290)
