import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s31825 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 12550774955) (lf 126457662455886) (lf 12550774955) (lf 12550774955)) (node (lf 1777865) (lf 1035951066443415636) (lf 1777865) (lf 1777865)) (node (lf 8523735119) (lf 6494001593950499291158) (lf 8523735119) (lf 8523735119))) (node (node (lf 1138699) (lf 94566926155820) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 8265060173910305767468) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412305) (lf 1022408385615937568) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800631) (lf 7010609514903689986084) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 139647037456438) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 8486529190285791756334) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287332377) (lf 6051198665889813790732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 118760409858116) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 125355869110316) (lf 1318945) (lf 1318945)) (node (lf 12819341473) (lf 1117010363385823286) (lf 12819341473) (lf 12819341473)) (node (lf 1013430876934635680) (lf 8117423154432903200782) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359055))) (node (node (node (lf 1204363) (lf 9060139013) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 139652339056726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458688581) (lf 9372081019704308629600) (lf 51132458688581) (lf 51132458688581)) (node (lf 15973613744) (lf 8117504223624242528278) (lf 15973613744) (lf 15973613744))) (node (node (lf 81000834017446539126980612) (lf 918829990421299246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 9298122878036193493036) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 1022420480646676518) (lf 1728595) (lf 1728595)) (node (lf 1693419988130136120) (lf 7010609516003201613862) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 84023517546404981246148614) (lf 1144026464464650316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 9371783757939645825076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810643) (lf 107761535320076) (lf 1810643) (lf 1810643)) (lf 3260709)) (node (node (lf 55528357437477) (lf 138550143057966) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033730115) (lf 9371864826031473524794) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 5903651739295679725588) (lf 1892455) (lf 1892455)) (lf 3408215))) (node (node (node (lf 122887) (lf 13691297868) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 6641611587432091074604) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1022425976594284558) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 6125057710773940551712) (lf 2023651) (lf 2023651))) (node (node (lf 2214731791) (lf 927840488345157684) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025196665124454420) (lf 1008901980485500974) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 1022431476971077688) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980541660) (lf 118759067680816) (lf 16980541660) (lf 16980541660))) (node (node (lf 5972959257) (lf 1117010364258517078) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 8486511179185817124916) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 7305586271203111387150) (lf 139103322218701) (lf 139103322218701)) (lf 3375413)) (node (node (lf 56628540153895) (lf 13825065014) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 9371954898024021098554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040037) (lf 96766955749396) (lf 2040037) (lf 2040037)) (lf 3391845))) (node (node (node (lf 1106053) (lf 16644087928) (lf 1106053) (lf 1106053)) (node (lf 105015105904783) (lf 9150395803058917769260) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 1022405086409916438) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 8117504229121800667168) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879587985) (lf 113258623778870) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 927837186387722286) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384967) (lf 1022435875822960708) (lf 14564384967) (lf 14564384967)) (node (lf 3514795) (lf 7969876248729490063420) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 1144040758115811430) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341815) (lf 112155823800374) (lf 4228341815) (lf 4228341815)) (node (lf 53332287299617) (lf 90169483231246) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)) (node (node (lf 11342766245) (lf 136351925076026) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 120956211920916) (lf 1958091) (lf 1958091)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 11745452171) (lf 14362001492) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1135033558256894036) (lf 5302214667) (lf 5302214667)) (node (lf 2089199) (lf 7969822184643240591382) (lf 2089199) (lf 2089199))) (node (node (lf 10403029131) (lf 1035922481221517356) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 927836086876094508) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632368042000) (lf 1022424878290599968) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114800375) (lf 103365099356196) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836929063844724740) (lf 963872583764852794) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280857) (lf 9372080992216517935150) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297449857048) (lf 6493974566855176880140) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162391) (lf 120959567364166) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 139649520484396) (lf 15100813457) (lf 15100813457)) (node (lf 12685090993) (lf 1117015860944044086) (lf 12685090993) (lf 12685090993)) (node (lf 1876195) (lf 8117459183229922230286) (lf 1876195) (lf 1876195)) (lf 3490127))) (node (node (node (lf 1597587) (lf 11678031918) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 138553498501216) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9372081023002843512934) (lf 44535388872717) (lf 44535388872717)) (node (lf 958515) (lf 6493974574551758274586) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 1008901982968873006) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 9298167914032467279916) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 1022435873809694758) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521802424) (lf 104464745218086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963853893275631750) (lf 1135020364855738446) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916399648939) (lf 9371864822732938641460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728667) (lf 118756651761676) (lf 1728667) (lf 1728667)) (lf 3440941)) (node (node (lf 99517413499043) (lf 112162266251316) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 9298086856935755857978) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 6789122476433113088020) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539287))) (node (node (node (lf 1171591) (lf 1089620) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 783720898799976492) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 9530269710) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859763) (lf 90170691190816) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 837765193840148526) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974708232082422267924) (lf 1022421581634715708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089087) (lf 7674692312553558081592) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 1135030260326170720) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 9371972909123995729972) (lf 12685107373) (lf 12685107373)) (node (lf 2089185) (lf 6789095451536813932558) (lf 2089185) (lf 2089185)) (lf 3408183)) (node (node (lf 783718705347707014) (lf 15301640246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 47834058006599) (lf 8265069198701746569292) (lf 47834058006599) (lf 47834058006599)) (node (lf 2039977) (lf 7674674278363839266836) (lf 2039977) (lf 2039977)) (lf 3539301))) (node (node (node (lf 1646727) (lf 16912539772) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651750) (lf 927836086473244716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 855766399216762902) (lf 16040730831) (lf 16040730831)) (node (lf 16712114357) (lf 6789149506826970382372) (lf 16712114357) (lf 16712114357))) (node (node (lf 1543675923) (lf 123154228576310) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 9298086850338686091310) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 15235334214) (lf 14430134423) (lf 14430134423)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529))) (node (node (lf 2214780943) (lf 1135043454599921784) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 1144026463994478646) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 7305658328797149446158) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3350935)) (node (node (lf 11879653541) (lf 13690896460) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 8265105228598277226574) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 7231817313704694988822) (lf 1663147) (lf 1663147)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 16643981396) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 9298167937122211463254) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 103364159832086) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 1135001673023848492) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 9298086849239174463532) (lf 1450153) (lf 1450153)) (node (lf 15101206735) (lf 1022408385884373028) (lf 15101206735) (lf 15101206735)) (node (lf 17114783959) (lf 107763145932836) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516071190675) (lf 1135009369605242938) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1035926877187260468) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 6125057699778824273932) (lf 136904298930377) (lf 136904298930377)) (lf 3440927)) (node (node (lf 3422904355) (lf 112161863598126) (lf 3422904355) (lf 3422904355)) (node (lf 855787295642878112) (lf 1144040757645852726) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1876069) (lf 8117540248023215046670) (lf 1876069) (lf 1876069)) (lf 3260753))) (node (node (node (lf 172037) (lf 12080021511) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 138553766936676) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 1022420478901846028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811091) (lf 87971265249306) (lf 811091) (lf 811091))) (node (node (lf 5301985295) (lf 1116988374025961518) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 6862999539014284247086) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369429) (lf 1022424879364341808) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 101166881374256) (lf 2072701) (lf 2072701))) (node (node (lf 1677910037) (lf 125353251864660) (lf 1677910037) (lf 1677910037)) (node (lf 855787295844221098) (lf 1008905279020630068) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555767885) (lf 5903624714399380570126) (lf 53332555767885) (lf 53332555767885)) (lf 3440943)) (node (node (lf 6641602578041397330052) (lf 123157382692916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 1135009369000935482) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 7010501419716539875348) (lf 131407143297191) (lf 131407143297191)) (lf 3293533))) (node (node (node (lf 335879) (lf 15033475168) (lf 335879) (lf 335879)) (node (lf 97318524510351) (lf 810742494550982700) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1022407285298987028) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389599349) (lf 101165807632416) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219409) (lf 1135006071204577332) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 9150422825756193669166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1022435875286089788) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884832075838) (lf 7674701319752812838968) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563877013) (lf 1117018060839911524) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 927843783054671926) (lf 139100906021037) (lf 139100906021037)) (node (lf 2089175) (lf 84671925010446) (lf 2089175) (lf 2089175)) (lf 3522871)) (node (node (lf 1035923583015338118) (lf 17046683702) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 1008918473160163404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893003) (lf 7674692292762348781588) (lf 893003) (lf 893003)) (lf 3457383))) (node (node (node (lf 1646725) (lf 810742499852582956) (lf 1646725) (lf 1646725)) (node (lf 8781505959233624260750) (lf 7527109346167288709164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1022435872735952918) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982748852) (lf 96768029491236) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 126452897726518) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 14496325720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326217) (lf 7969876249829001691198) (lf 3326217) (lf 3326217))) (node (node (lf 4228079639) (lf 98967589650476) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 1117005965339246646) (lf 8523341871) (lf 8523341871)) (node (lf 15101304993) (lf 96766553096206) (lf 15101304993) (lf 15101304993)) (lf 3260741)) (node (node (lf 1450153) (lf 126457528238156) (lf 1450153) (lf 1450153)) (node (lf 14027399367) (lf 8486511193479468286030) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 6493974572352735019030) (lf 7315693613) (lf 7315693613)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 59927477755949) (lf 125358687682646) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663171) (lf 9298185957018279116896) (lf 1663171) (lf 1663171)) (node (lf 1958097) (lf 7969876227838769135638) (lf 1958097) (lf 1958097))) (node (node (lf 7453250302387237781643) (lf 95666437537838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1116987273641623596) (lf 3959857203) (lf 3959857203)) (node (lf 14027432081) (lf 1022431475628900388) (lf 14027432081) (lf 14027432081)) (node (lf 1693419988264583256) (lf 96768163708966) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 98966046916740) (lf 112159112200268) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665770) (lf 837768492375031860) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570648) (lf 101164465455116) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244321)) (node (node (lf 11476983971) (lf 123156980039726) (lf 11476983971) (lf 11476983971)) (node (lf 104465954111648) (lf 918836584202731578) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076771388835266596) (lf 5903633724897170210836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597))) (node (node (node (lf 1220741) (lf 12482723845) (lf 1220741) (lf 1220741)) (node (lf 846771849111306380) (lf 139653412798566) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793849485) (lf 1022401787338113038) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 103364428267546) (lf 2023669) (lf 2023669))) (node (node (lf 927837190414786694) (lf 98964972421172) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 64325255864341) (lf 837765192095285294) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076869) (lf 15235153968) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020088513050675216444) (lf 107763951239216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2214797333) (lf 136348368306260) (lf 2214797333) (lf 2214797333)) (node (lf 855786745484361882) (lf 1144013269855010868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1567305453124878412) (lf 81373390077966) (lf 1567305453124878412) (lf 1567305453124878412)) (lf 3244337)) (node (node (lf 8412526040113757855876) (lf 138550545711156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 112713432342723) (lf 8412724206189379584058) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040039) (lf 6789149498030877360148) (lf 2040039) (lf 2040039)) (lf 3440993))) (node (node (node (lf 335897) (lf 15301927012) (lf 335897) (lf 335897)) (node (lf 105015240155279) (lf 810742496564248620) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920481182758518798) (lf 1022431474555158548) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389566565) (lf 104464342564896) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 102263507337270) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 918829987132964910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 1022431477373730878) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243271870) (lf 114361557975096) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 7969822190145161576596) (lf 1144039658738401380) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100905971885) (lf 1116994970222805046) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 7674566188674247294990) (lf 1843297) (lf 1843297)) (lf 3309881)) (node (node (lf 3825541159) (lf 117660227125306) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 9371909871923351961676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 7969849205141493235732) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 1384601) (lf 918828890909671468) (lf 1384601) (lf 1384601)) (node (lf 1369121227842846736) (lf 8264979109117012951084) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8781587041621250719886) (lf 1022420479841370138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8121147479) (lf 7674674287159932289060) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 138547525812278) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 8486511175887282241582) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 5903597691702104670220) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 118760007204926) (lf 3293453) (lf 3293453))) (node (node (lf 1288063580436119574) (lf 113261241024556) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 140200551866543) (lf 136347495596086) (lf 140200551866543) (lf 140200551866543)) (node (lf 123709890961617) (lf 8117414147233648443406) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 3959791659) (lf 13825114190) (lf 3959791659) (lf 3959791659)) (node (lf 14564270277) (lf 9298194954321929224270) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 87970996813846) (lf 1957999) (lf 1957999)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 136353267253326) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1135030259721961556) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 6936723451720333836310) (lf 8523735087) (lf 8523735087))) (node (node (lf 1006739467) (lf 94563637493767) (lf 1006739467) (lf 1006739467)) (node (lf 1450159) (lf 8486421102795223040044) (lf 1450159) (lf 1450159)) (node (lf 53331750395921) (lf 1022413883174158368) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986798679) (lf 7674692301558441803812) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 918836587491065914) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622761) (lf 9298185929530488422446) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769417) (lf 81373255860236) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277077) (lf 120959433146436) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 126455380754476) (lf 6509830169) (lf 6509830169)) (node (lf 12819308721) (lf 1135024762163740726) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 104463134605326) (lf 1859683) (lf 1859683)) (lf 3408207))) (node (node (node (lf 1335435) (lf 11543085061) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 9298194966416557129828) (lf 42336231399437) (lf 42336231399437)) (node (lf 974965) (lf 114359276273686) (lf 974965) (lf 974965))) (node (node (lf 112711552835723) (lf 927837189676056622) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 8412724198492798189612) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1022421580158320678) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 7231970444888118886438) (lf 16712130777) (lf 16712130777))) (node (node (lf 118207768879251) (lf 113258758045774) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 918833285667848244) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810635) (lf 8117459182130410602508) (lf 1810635) (lf 1810635)) (lf 3309861)) (node (node (lf 55528894308389) (lf 139649654702126) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 927843783457488954) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 84672327663636) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424599))) (node (node (node (lf 188423) (lf 13691314252) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 6862972516317008347180) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280989769924) (lf 1022431474152505358) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023635) (lf 6789140497428692369440) (lf 2023635) (lf 2023635))) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 1116988373153005614) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327672045589) (lf 972878681226281016) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980541628) (lf 120958090969136) (lf 16980541628) (lf 16980541628))) (node (node (lf 5973155865) (lf 1144031962157006934) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 9298167918430513791028) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 8117243010447808053262) (lf 138553499295948) (lf 138553499295948)) (lf 3424565)) (node (node (lf 30239724199971) (lf 688182) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 9298185936127558189114) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876169) (lf 6936804515414115024916) (lf 1876169) (lf 1876169)) (lf 3424613))) (node (node (node (lf 1187975) (lf 16644104312) (lf 1187975) (lf 1187975)) (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448519) (lf 1022408384944848918) (lf 14027448519) (lf 14027448519)) (node (lf 7852433461) (lf 114359947362336) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027071633) (lf 113258757996598) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 8265069182209072152622) (lf 34638307680295) (lf 34638307680295)) (node (lf 16577667287) (lf 15235317828) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567))) (node (node (lf 2214813719) (lf 1144040757645852679) (lf 2214813719) (lf 2214813719)) (node (lf 69823216705591) (lf 963882476215304246) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098192) (lf 6789149494732342476814) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506491)) (node (node (lf 11879653543) (lf 138550948364346) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 963883575726997582) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 6125012669280108625942) (lf 1958059) (lf 1958059)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 15033172052) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1135043453861691476) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 101165136543766) (lf 1958095) (lf 1958095))) (node (node (lf 11476770955) (lf 1035922479140667399) (lf 11476770955) (lf 11476770955)) (node (lf 11879686289) (lf 7896134299634698403884) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573325) (lf 1022431475360464928) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 7231979450987862016036) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981044251920580612) (lf 1026922978548154426) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622825) (lf 837768490630168628) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 7305631306099873546252) (lf 136904298930391) (lf 136904298930391)) (node (lf 3277079) (lf 118761215164496) (lf 3277079) (lf 3277079))) (node (node (lf 123156108083344) (lf 98967723868206) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685090977) (lf 1144037459110920246) (lf 12685090977) (lf 12685090977)) (node (lf 1892579) (lf 108861181181966) (lf 1892579) (lf 1892579)) (lf 3178833))) (node (node (node (lf 1597603) (lf 11678048302) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 139653010145376) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 1022405085738827788) (lf 51132727140365) (lf 51132727140365)) (node (lf 974947) (lf 6789122479731647971354) (lf 974947) (lf 974947))) (node (node (lf 918828891447050372) (lf 1008901983103090734) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 9371954890327439704108) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 15235072038) (lf 1728707) (lf 1728707)) (node (lf 1024123) (lf 7969885243834116915238) (lf 1024123) (lf 1024123))) (node (node (lf 117657945956486) (lf 1144027564110495822) (lf 117657945956486) (lf 117657945956486)) (node (lf 103916399648923) (lf 8265069185507607035956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 120955675049996) (lf 1663131) (lf 1663131)) (lf 3457325)) (node (node (lf 125905692565667) (lf 113261777895476) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 963872580610719802) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 6936696429023057936404) (lf 16040911047) (lf 16040911047)) (lf 3211609))) (node (node (node (lf 1237127) (lf 688135) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 7895990184446622285868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990906280989720716) (lf 15234875406) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1728691) (lf 91270202834976) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1116991672560844852) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 7896044228741662457902) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 1022424880169648188) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1720444884832141422) (lf 7969840217733447778360) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563877015) (lf 1135030259721961479) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 9371981916323250487348) (lf 16980091067) (lf 16980091067)) (node (lf 15101255887) (lf 7231817309306648477710) (lf 15101255887) (lf 15101255887)) (lf 3424567)) (node (node (lf 8486285992611741450374) (lf 15435874358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 8486430127586663841868) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117019166727536808) (lf 101165002326036) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3359079))) (node (node (node (lf 1187973) (lf 17046741118) (lf 1187973) (lf 1187973)) (node (lf 8781442908838841073806) (lf 94563637575724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448463) (lf 1022425977131155478) (lf 14027448463) (lf 14027448463)) (node (lf 16980549861) (lf 6936723459416915230756) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111379) (lf 123154362794038) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 1008901980485746734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650887) (lf 1022435876628267088) (lf 16577650887) (lf 16577650887)) (node (lf 3227913) (lf 8117540273311982485564) (lf 3227913) (lf 3227913))) (node (node (lf 4228128791) (lf 1144050653720461432) (lf 4228128791) (lf 4228128791)) (node (lf 4228309039) (lf 113255335444534) (lf 4228309039) (lf 4228309039)) (node (lf 12986944727638820388896) (lf 8117315068041846112270) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3547567)) (node (node (lf 12416524453) (lf 117661435084876) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 8412679181188222074958) (lf 5973286981) (lf 5973286981)) (node (lf 130857051963562) (lf 7305604289999667413014) (lf 130857051963562) (lf 130857051963562)) (lf 3473779)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 16912449620) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 9298276023513268551766) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 7969849206241004863510) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 1135001673158066220) (lf 13624270987) (lf 13624270987)) (node (lf 1450129) (lf 963864884029325356) (lf 1450129) (lf 1450129)) (node (lf 14027448465) (lf 1022418281489170468) (lf 14027448465) (lf 14027448465)) (node (lf 16577781975) (lf 114360215797796) (lf 16577781975) (lf 16577781975))) (node (node (lf 810731505810817156) (lf 1135009369739460666) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638710399003) (lf 1135006070465806388) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 90169349013516) (lf 136904298930329) (lf 136904298930329)) (lf 3490079)) (node (node (lf 11208532131) (lf 113261375242286) (lf 11208532131) (lf 11208532131)) (node (lf 104466222612656) (lf 1144050653250650166) (lf 104466222612656) (lf 104466222612656)) (node (lf 13134604257418382426180) (lf 118756785979406) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673))) (node (node (node (lf 303109) (lf 12080701492) (lf 303109) (lf 303109)) (node (lf 846773498580123812) (lf 139653278580836) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 1022431474018287628) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 90170288537626) (lf 811059) (lf 811059))) (node (node (lf 783705509597364358) (lf 1135002772669693998) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 8264952088618760306734) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995625029) (lf 1022425978875985968) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792364093) (lf 103365904662576) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214797335) (lf 125353386082388) (lf 2214797335) (lf 2214797335)) (node (lf 855787295844221082) (lf 1026919677798547508) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 6124985643284297842702) (lf 68725987057749) (lf 68725987057749)) (lf 3457327)) (node (node (lf 8412490009117514285188) (lf 125356405981236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 8265105217603160948794) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 204817) (lf 15033171975) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 6862999537914772619308) (lf 105015240155303) (lf 105015240155303)) (node (lf 43435743043599) (lf 1022413882368851988) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121131109) (lf 8117414157129253093408) (lf 8121131109) (lf 8121131109))) (node (node (lf 9731956877) (lf 1144013269854748677) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 9297996778346138517550) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1022438074309378108) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529086) (lf 104465953177656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 1135032458745249797) (lf 12416458905) (lf 12416458905)) (node (lf 12685058221) (lf 102260219002934) (lf 12685058221) (lf 12685058221)) (node (lf 2089167) (lf 6493974567954688507918) (lf 2089167) (lf 2089167)) (lf 3211577)) (node (node (lf 1384489) (lf 112162668904506) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1135019264605585484) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 7969840197942238478356) (lf 892971) (lf 892971)) (lf 3506535))) (node (node (node (lf 1253521) (lf 810742499986800684) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 7600896322462261133356) (lf 1450033) (lf 1450033)) (node (lf 13893197967) (lf 972859991139221526) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 6936804524210208047140) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 136348368306230) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 8412679163596036030510) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 15235481688) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 107764890763326) (lf 3195149) (lf 3195149))) (node (node (lf 4228079631) (lf 11543167020) (lf 4228079631) (lf 4228079631)) (node (lf 12819325103) (lf 1144027563506122806) (lf 12819325103) (lf 12819325103)) (node (lf 15101272273) (lf 7969822180245194080270) (lf 15101272273) (lf 15101272273)) (lf 3342661)) (node (node (lf 1515689) (lf 136353133035596) (lf 1515689) (lf 1515689)) (node (lf 14564270279) (lf 9298167932724164952142) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 126458199326806) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 9371972933313251541088) (lf 1663115) (lf 1663115)) (node (lf 1958065) (lf 107762206408726) (lf 1958065) (lf 1958065))) (node (node (lf 1155085) (lf 837765192095219717) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 1135001672419541036) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 15235055652) (lf 15101206729) (lf 15101206729)) (node (lf 1693419988264583224) (lf 6936804525309719674918) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 98966248267908) (lf 1026932874152804428) (lf 98966248267908) (lf 98966248267908)) (node (lf 94905178124558541550665754) (lf 7896044232040197341236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117012018962432152) (lf 103363488743436) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3277089)) (node (node (lf 12013854883) (lf 125356003328046) (lf 12013854883) (lf 12013854883)) (node (lf 103366442483872) (lf 7896125300132025040954) (lf 103366442483872) (lf 103366442483872)) (node (lf 16443547813) (lf 6124994653782087483412) (lf 16443547813) (lf 16443547813)) (lf 3473749))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (node (lf 846773498580074636) (lf 138555109113976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510062301381) (lf 1022405085873045518) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007267) (lf 104463939911706) (lf 2007267) (lf 2007267))) (node (node (lf 927837190347636870) (lf 837768495663366196) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538661720085) (lf 918829986595913774) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327672078421) (lf 1022420481854636088) (lf 64327672078421) (lf 64327672078421)) (node (lf 14020088513050138345532) (lf 8117459201921619902512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825410069) (lf 138547391594580) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 6493929531958414721038) (lf 15101305037) (lf 15101305037)) (lf 3260721)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 8486511182484352008250) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892553) (lf 6936723450620822208532) (lf 1892553) (lf 1892553)) (lf 3490145))) (node (node (node (lf 598041) (lf 15435874309) (lf 598041) (lf 598041)) (node (lf 131404458762415) (lf 7896017206044386557996) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322920480632667160590) (lf 1022435872601735188) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389566549) (lf 107762877497376) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 102263641554998) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 8265060175009817395246) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 972881979761164350) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 118759604551736) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1117019160351539302) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913260) (lf 1135009369000722486) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555800657) (lf 8117288046444081840142) (lf 53332555800657) (lf 53332555800657)) (lf 3359035)) (node (node (lf 3288670245) (lf 123157785346106) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 8486529206778466173004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 104463537258516) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 1646745) (lf 918828887084204039) (lf 1646745) (lf 1646745)) (node (lf 1369121227708629008) (lf 9297996777246626889772) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1712209) (lf 1022431474957811738) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 7969822192339821985828) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 139646432886789) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 9150593962542034059310) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882121) (lf 6493893502061884063756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 120959030493246) (lf 3326221) (lf 3326221))) (node (node (lf 1288063580436119566) (lf 11543412780) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 139650796044462) (lf 138546787287094) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 103363622961166) (lf 123709890961569) (lf 123709890961569)) (lf 3375437)) (node (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 1646789) (lf 9372081009808703979598) (lf 1646789) (lf 1646789)) (node (lf 8523735143) (lf 6125057705276382412822) (lf 8523735143) (lf 8523735143)) (lf 3473785))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 11745452195) (lf 138552290541646) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1144037459110920276) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 91269531746326) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 963864887183458348) (lf 1812045835) (lf 1812045835)) (node (lf 11879702673) (lf 9298077842039919706156) (lf 11879702673) (lf 11879702673)) (node (lf 101553310987325458780586000) (lf 1022418281220735008) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 7969840206738331500580) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 927843786745823290) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 9371972905825460846638) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 6124994649384040972300) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293461) (lf 8117504250012521594950) (lf 3293461) (lf 3293461))) (node (node (lf 1297089471455625232) (lf 136350985551916) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819308705) (lf 1144031961552699446) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 7969876223440722624526) (lf 827491) (lf 827491)) (lf 3440975))) (node (node (node (lf 1597579) (lf 11543814188) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 9371981942711529554020) (lf 51132458688525) (lf 51132458688525)) (node (lf 958563) (lf 118757322850326) (lf 958563) (lf 958563))) (node (node (lf 112711552868493) (lf 95666437783598) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 1022425978204897318) (lf 1761491) (lf 1761491)) (node (lf 16712114393) (lf 103365233573926) (lf 16712114393) (lf 16712114393))) (node (node (lf 83573018345606) (lf 1117005966212005966) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559979) (lf 8265060178308352278580) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810587) (lf 108861046964236) (lf 1810587) (lf 1810587)) (lf 3162407)) (node (node (lf 55528894341157) (lf 12080037940) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8265069188806141919290) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 6051252713483388846100) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473751))) (node (node (node (lf 319495) (lf 13825531982) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 7527055302971760164908) (lf 34637770711055) (lf 34637770711055)) (node (lf 936861435992506508) (lf 972855591482097678) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023603) (lf 6936714450018637217824) (lf 2023603) (lf 2023603))) (node (node (lf 5435957263) (lf 963869285229969460) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 1135002771930923054) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 1022435875017654328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980345020) (lf 7010609525898806263864) (lf 16980345020) (lf 16980345020))) (node (node (lf 10268893333) (lf 1035951068658057312) (lf 10268893333) (lf 10268893333)) (node (lf 1423171021246464044) (lf 9371954894725486215220) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1843415) (lf 82472901722126) (lf 1843415) (lf 1843415)) (lf 3473717)) (node (node (lf 56628540203047) (lf 14362001462) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 9372080998813587701818) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876137) (lf 7010591491709087449108) (lf 1876137) (lf 1876137)) (lf 3457381))) (node (node (node (lf 1253511) (lf 16912449541) (lf 1253511) (lf 1253511)) (node (lf 131404458745999) (lf 837764092583657516) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 1022413882503069718) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582645) (lf 118757993938976) (lf 16980582645) (lf 16980582645))) (node (node (lf 14027202705) (lf 8926167094) (lf 14027202705) (lf 14027202705)) (node (lf 34638307680279) (lf 8412643134799017001006) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384919) (lf 1022431477910601798) (lf 14564384919) (lf 14564384919)) (node (lf 3383707) (lf 107764756545596) (lf 3383707) (lf 3383707))) (node (node (lf 2214813711) (lf 1144040758250029158) (lf 2214813711) (lf 2214813711)) (node (lf 4228341807) (lf 1008918473160097846) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401323098144) (lf 6936723447322287325198) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522875)) (node (node (lf 12416524455) (lf 139650460008506) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1008919572671791182) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 6493947550754970746902) (lf 1859787) (lf 1859787)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 12550758539) (lf 15301640276) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 8412724221582542372950) (lf 13758980291) (lf 13758980291)) (node (lf 1958063) (lf 7010609507207108591638) (lf 1958063) (lf 1958063))) (node (node (lf 13624254603) (lf 1116987274514333740) (lf 13624254603) (lf 13624254603)) (node (lf 1450157) (lf 8265069181109560524844) (lf 1450157) (lf 1450157)) (node (lf 14027448525) (lf 1022435873407041568) (lf 14027448525) (lf 14027448525)) (node (lf 16712130775) (lf 7674701308757696561188) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 1035930177802911802) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 918833285130797108) (lf 16711622809) (lf 16711622809)) (node (lf 136903762043081) (lf 7674566187574735667212) (lf 136903762043081) (lf 136903762043081)) (node (lf 3293463) (lf 120960238452816) (lf 3293463) (lf 3293463))) (node (node (lf 1335331) (lf 11677384750) (lf 1335331) (lf 1335331)) (node (lf 12685025441) (lf 1135032458745249846) (lf 12685025441) (lf 12685025441)) (node (lf 1859779) (lf 8117504219226196017166) (lf 1859779) (lf 1859779)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 12080021509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 1022407284762116108) (lf 51132458639373) (lf 51132458639373)) (node (lf 974931) (lf 7231844337501482516506) (lf 974931) (lf 974931))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 9371981911925203976236) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 1022418282294476848) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 118758396592166) (lf 1040507) (lf 1040507))) (node (node (lf 117657878806662) (lf 117656670355540) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399583387) (lf 9298086853637220974644) (lf 103916399583387) (lf 103916399583387)) (node (lf 120960373571738) (lf 5534689832924518449166) (lf 120960373571738) (lf 120960373571738)) (lf 3522861)) (node (node (lf 99517413531813) (lf 12080283700) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1008908577555513402) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 87970862596116) (lf 16040911015) (lf 16040911015)) (lf 3227993))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 8264925065921484406828) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 9530466318) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 96767761055776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288604689) (lf 1135006070465789957) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 8264979110216524578862) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1022425979681292348) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 8117414170323392626744) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805780629) (lf 1135030260460388448) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 9372080995515052818484) (lf 103916399665325) (lf 103916399665325)) (node (lf 17114603735) (lf 7305604285601620901902) (lf 17114603735) (lf 17114603735)) (lf 3473719)) (node (node (lf 1035920284480454790) (lf 16643981366) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687948871) (lf 9371873843126332932172) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 7010609506107596963860) (lf 909421) (lf 909421)) (lf 3408231))) (node (node (node (lf 1253509) (lf 17046757502) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651726) (lf 1135001672419295276) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967695) (lf 1022431474689376278) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980549813) (lf 7010510435711887654948) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127763) (lf 125353251864630) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730989123407855638) (lf 1135002771931168814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1022438075651555408) (lf 14430036119) (lf 14430036119)) (node (lf 3260681) (lf 118759872987196) (lf 3260681) (lf 3260681))) (node (node (lf 4228128783) (lf 1144052852743716988) (lf 4228128783) (lf 4228128783)) (node (lf 69823216672815) (lf 1008919572671742006) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305049) (lf 91268994875406) (lf 15101305049) (lf 15101305049)) (lf 3195205)) (node (node (lf 1384613) (lf 123158993305676) (lf 1384613) (lf 1384613)) (node (lf 5973352521) (lf 9298122896727891165262) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 8117261029244364079126) (lf 8389501029) (lf 8389501029)) (lf 3506547)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 17046683732) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 9372081014206750490710) (lf 1695947) (lf 1695947)) (node (lf 17114718383) (lf 8117423158830949711894) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476885643) (lf 1144008872278605868) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1008900880974118956) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1022420480512458788) (lf 14027432137) (lf 14027432137)) (node (lf 1144050661371723990) (lf 118758262374436) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 83572884127876) (lf 1144016568389681157) (lf 83572884127876) (lf 83572884127876)) (node (lf 33539064487979) (lf 1144013269854765108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454570696) (lf 7010510422517748121612) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3522847)) (node (node (lf 11476967587) (lf 11677630510) (lf 11476967587) (lf 11476967587)) (node (lf 104466222612640) (lf 1144052852273938486) (lf 104466222612640) (lf 104466222612640)) (node (lf 13134604257418382426148) (lf 120955809267726) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445))) (node (node (node (lf 565253) (lf 1089590) (lf 565253) (lf 565253)) (node (lf 792728653582860428) (lf 136354877866086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 15234859020) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 96767358402586) (lf 679987) (lf 679987))) (node (node (lf 927820697673220230) (lf 1144009971790233646) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286613) (lf 9297969756748374245422) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995624981) (lf 1022431476434206768) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020088513050675347548) (lf 7231979457584931782704) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410071) (lf 126452763508820) (lf 3825410071) (lf 3825410071)) (node (lf 855787295844155546) (lf 1035926877187506228) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 68725987057741) (lf 7969660050658608447502) (lf 68725987057741) (lf 68725987057741)) (lf 3522863)) (node (node (lf 8412526037914533249156) (lf 126455917625396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 8412679170193105797178) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 7969732111551181389844) (lf 1892581) (lf 1892581)) (lf 3375457))) (node (node (node (lf 335889) (lf 15033491552) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 7527082324569524437036) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758551622) (lf 1022418280415428628) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121131093) (lf 103364830920736) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 9371783754641110941742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788998) (lf 12617277500) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783983) (lf 8117459206319666413624) (lf 17114783983) (lf 17114783983))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 1008908577555300406) (lf 16980091061) (lf 16980091061)) (node (lf 17114521807) (lf 6789122473134578204686) (lf 17114521807) (lf 17114521807)) (lf 3227961)) (node (node (lf 2751782949) (lf 113262180548666) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1144026463994544204) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 8117414150532183326740) (lf 909411) (lf 909411)) (lf 3539303))) (node (node (node (lf 1384593) (lf 94566925910060) (lf 1384593) (lf 1384593)) (node (lf 26941189365777) (lf 837764094328520748) (lf 26941189365777) (lf 26941189365777)) (node (lf 13893165199) (lf 10067140630) (lf 13893165199) (lf 13893165199)) (node (lf 8523817079) (lf 7010591500505180471332) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 138546787041285) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 9298122879135705120814) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 14764761180) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7969885257028256448574) (lf 3244301) (lf 3244301))) (node (node (lf 4228046863) (lf 102266124582956) (lf 4228046863) (lf 4228046863)) (node (lf 17114325179) (lf 117653516222518) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 101164599672846) (lf 15101272225) (lf 15101272225)) (lf 3162439)) (node (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 8486529207877977800782) (lf 1646791) (lf 1646791)) (node (lf 8389500973) (lf 7231844335302459260950) (lf 8389500973) (lf 8389500973)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 136353804124246) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 9298194964217533874272) (lf 1679437) (lf 1679437)) (node (lf 16040730801) (lf 7969885235038023893014) (lf 16040730801) (lf 16040730801))) (node (node (lf 9887652990688889487364) (lf 837765197128482862) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 92484965266054652776169490) (lf 1144008871808499756) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101206673) (lf 1022413883576811558) (lf 15101206673) (lf 15101206673)) (node (lf 13872496543863466033208) (lf 7010591501604692099110) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1237015) (lf 1135019265209892940) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8264979113515059462196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843141784) (lf 104463000387596) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3178789)) (node (node (lf 8338730055520019054755) (lf 126455514972206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 7969669061156398088212) (lf 15369543845) (lf 15369543845)) (lf 3490133))) (node (node (node (lf 1613957) (lf 12483354682) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 118757591285786) (lf 2007251) (lf 2007251))) (node (node (lf 1187857) (lf 918833288956182580) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 927837185984872494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133264076821) (lf 882806688678707256) (lf 51133264076821) (lf 51133264076821)) (node (lf 114852565098911132447113276) (lf 108863462883376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972893717) (lf 138547525812308) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 9298122882434240004148) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 6789077437138304417806) (lf 16980386013) (lf 16980386013)) (lf 3309873)) (node (node (lf 30239724216359) (lf 12482723894) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 9150593969139103825978) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892521) (lf 7010510426915794632724) (lf 1892521) (lf 1892521)) (lf 3514795))) (node (node (node (lf 598057) (lf 15436128358) (lf 598057) (lf 598057)) (node (lf 131403519221903) (lf 8264952087519248678956) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300615) (lf 15234924564) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389566517) (lf 8117459193125526880288) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 112159112134710) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 8412634127599762243630) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384979) (lf 12751495230) (lf 14564384979) (lf 14564384979)) (node (lf 3416479) (lf 120958627840056) (lf 3416479) (lf 3416479))) (node (node (lf 12550627475) (lf 1135033558861054054) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 1144016568389681206) (lf 1564735) (lf 1564735)) (node (lf 53332555800609) (lf 87970459942926) (lf 53332555800609) (lf 53332555800609)) (lf 3391803)) (node (node (lf 3825541157) (lf 125356808634426) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 9298194953222417596492) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 107762072190996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506539))) (node (node (node (lf 1646761) (lf 927836090164428844) (lf 1646761) (lf 1646761)) (node (lf 11879702701) (lf 9371783753541599313964) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 15234973722) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 8117396144929766834212) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 139646903238710) (lf 14161207443) (lf 14161207443)) (node (lf 94300641405253634983526424) (lf 9298167915131978907694) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882073) (lf 7674485122781442850828) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 8117459212916736180292) (lf 3178773) (lf 3178773))) (node (node (lf 1288063580436086798) (lf 117659287601196) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 12819341497) (lf 139646433132598) (lf 12819341497) (lf 12819341497)) (node (lf 123709890896033) (lf 7231979438893234110478) (lf 123709890896033) (lf 123709890896033)) (lf 3457357)) (node (node (lf 11745468587) (lf 123159127523406) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1135024762163740756) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 6936714444521079078934) (lf 7449927759) (lf 7449927759)) (lf 3539321))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 139651802185806) (lf 12550791339) (lf 12550791339)) (node (lf 5302214723) (lf 1135032458745249876) (lf 5302214723) (lf 5302214723)) (node (lf 1958119) (lf 96767089967126) (lf 1958119) (lf 1958119))) (node (node (lf 9597722763) (lf 1026915281966759980) (lf 9597722763) (lf 9597722763)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 12396644407632502259728) (lf 1022420480244023328) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 8117414159328276348964) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 102263507550266) (lf 46732801122323) (lf 46732801122323)) (node (lf 16711622837) (lf 9372062977818008420398) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 82472767504396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3326229) (lf 118760544075846) (lf 3326229) (lf 3326229))) (node (node (lf 15100813465) (lf 138550008840236) (lf 15100813465) (lf 15100813465)) (node (lf 12819243169) (lf 1026943867054456886) (lf 12819243169) (lf 12819243169)) (node (lf 843875) (lf 107761669537806) (lf 843875) (lf 843875)) (lf 3457359))) (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140421) (lf 9372081021903331885156) (lf 51132727140421) (lf 51132727140421)) (node (lf 958547) (lf 120956346138646) (lf 958547) (lf 958547))) (node (node (lf 774698310208405636) (lf 95666572001326) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 9150593961442522431532) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1022431475763118118) (lf 14430134467) (lf 14430134467)) (node (lf 16711884985) (lf 8117423167627042734118) (lf 16711884985) (lf 16711884985))) (node (node (lf 963853893275631750) (lf 1117005966346223694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 8486421107193269551156) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728715) (lf 114358605185036) (lf 1728715) (lf 1728715)) (lf 3375405)) (node (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 8412643141396086767674) (lf 14161584323) (lf 14161584323)) (node (lf 13208364209366475784230) (lf 6125039689778361270292) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3490135))) (node (node (node (lf 581639) (lf 688133) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 7600842279266732589100) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990906280989769868) (lf 990869989991612430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859795) (lf 7305649331493499338784) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 1144009971319881774) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 15235219512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104597278908) (lf 7231970454783723536440) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10805780631) (lf 1135030259721961477) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 9298185932829023305780) (lf 12685107381) (lf 12685107381)) (node (lf 1843407) (lf 6493947546356924235790) (lf 1843407) (lf 1843407)) (lf 3522869)) (node (node (lf 88858040197222780681601030) (lf 15033172022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 927853679062138956) (lf 1630279) (lf 1630279)) (node (lf 2040009) (lf 7231952420594004721684) (lf 2040009) (lf 2040009)) (lf 3506533))) (node (node (node (lf 1384583) (lf 16912523388) (lf 1384583) (lf 1384583)) (node (lf 7010555477762724118670) (lf 918828887084285996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 1022420479572934678) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114405) (lf 120957017227296) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 117656670355510) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 9150512897748741242926) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1022435875957178438) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761))) (node (node (lf 4228128795) (lf 1135043454465704056) (lf 4228128795) (lf 4228128795)) (node (lf 69823216705583) (lf 1135019264605519926) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401323032608) (lf 7010510423617259749390) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309885)) (node (node (lf 1384615) (lf 113263388508236) (lf 1384615) (lf 1384615)) (node (lf 5973286983) (lf 1135020364117213262) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 6789095455934860443670) (lf 1859755) (lf 1859755)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 15435874388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679563) (lf 8486511197877514797142) (lf 1679563) (lf 1679563)) (node (lf 17114718439) (lf 8117414151631694954518) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 1135001672419213317) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 8486430109994477797420) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 15235022880) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 104464611000356) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981059645284720644) (lf 1116994971095728186) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1116994424494424216) (lf 98961684086836) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 87970325725196) (lf 136903762043033) (lf 136903762043033)) (node (lf 3408159) (lf 120960775323736) (lf 3408159) (lf 3408159))) (node (node (lf 2617548835) (lf 102266258800686) (lf 2617548835) (lf 2617548835)) (node (lf 12416589985) (lf 1144039658134208566) (lf 12416589985) (lf 12416589985)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (lf 3244369))) (node (node (node (lf 106501) (lf 12080685108) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 136354743648356) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1022418279878557708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974899) (lf 8117288053041151606810) (lf 974899) (lf 974899))) (node (node (lf 1171471) (lf 1035923580733145134) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 9372080991117006307372) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076883) (lf 1022420481317765168) (lf 51133264076883) (lf 51133264076883)) (node (lf 1007675) (lf 120957419880486) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 123154228576340) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 9371873829932193398836) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 5682263785514463297550) (lf 1810525) (lf 1810525)) (lf 3408175)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 1026922976333430842) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503777959) (lf 6936714443421567451156) (lf 15503777959) (lf 15503777959)) (lf 3277145))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (node (lf 105015240155307) (lf 9371729710346070769708) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139655) (lf 1022405086275698708) (lf 44535523139655) (lf 44535523139655)) (node (lf 2007157) (lf 6936804522011184791584) (lf 2007157) (lf 2007157))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 5436088337) (lf 5436088337)) (node (lf 6936804533563976614036) (lf 8412553062806469427246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 1022431477239513148) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884832141374) (lf 103366441533496) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 918836583665713206) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761487) (lf 8117261024846317568014) (lf 1761487) (lf 1761487)) (lf 3506487)) (node (node (lf 1035923583082487942) (lf 16912449590) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98530627489893313900199942) (lf 963882476215369804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 7231970434992514236436) (lf 893027) (lf 893027)) (lf 3424615))) (node (node (node (lf 1384581) (lf 783720902088310828) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715618958) (lf 1144008871808253996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893198023) (lf 972859989528608790) (lf 13893198023) (lf 13893198023)) (node (lf 16443547829) (lf 91270471270436) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422740499) (lf 126452763508790) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 1144009971320127534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 15235416144) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 120958896275516) (lf 3293449) (lf 3293449))) (node (node (lf 1812127759) (lf 95669054717996) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1035941170838618166) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 7969786151448175050766) (lf 15101305041) (lf 15101305041)) (lf 3227973)) (node (node (lf 12416589993) (lf 125358016593996) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 8412724217184495861838) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 84672461881366) (lf 7315693645) (lf 7315693645)) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 123159664394326) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 8486529217773582450784) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 104463671476246) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 810743599364210734) (lf 13624369291) (lf 13624369291)) (node (lf 3691421747) (lf 1035922479140995116) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1022424878559035428) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 7010555472807673069606) (lf 2039929) (lf 2039929))) (node (node (lf 810731505810817156) (lf 1144016568860000314) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 7600896326860307644468) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627905540248) (lf 96766418878476) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211553)) (node (node (lf 12013838499) (lf 117659421818926) (lf 12013838499) (lf 12013838499)) (node (lf 104466222547104) (lf 7600977394952135344186) (lf 104466222547104) (lf 104466222547104)) (node (lf 13134568224772871192612) (lf 5682272796012252938260) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3391829))) (node (node (node (lf 1155205) (lf 1105974) (lf 1155205) (lf 1155205)) (node (lf 846773498580123788) (lf 138553901154406) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 1022399588314824718) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 101165404979226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7600842263877932630150) (lf 1144009971924451374) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 9371756733043346669614) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1022435874480783408) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020088513050675347516) (lf 104465416306736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893719) (lf 126452897726548) (lf 5972893719) (lf 5972893719)) (node (lf 846779546229620890) (lf 1116991671688134708) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718556749) (lf 8117234003248553295886) (lf 68725718556749) (lf 68725718556749)) (lf 3211569)) (node (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 9298122885732774887482) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16711999717) (lf 90169885884436) (lf 16711999717) (lf 16711999717)) (lf 3408225))) (node (node (node (lf 598033) (lf 15301910628) (lf 598033) (lf 598033)) (node (lf 131403519221927) (lf 7600869300864496861228) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920481182758551566) (lf 1022420479438716948) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131061) (lf 7231979448788838760480) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 1144013269854748679) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 7600977388355065577518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 15235252284) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17114718399) (lf 108863999754296) (lf 17114718399) (lf 17114718399))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 16980091053) (lf 1026922976333217846) (lf 16980091053) (lf 16980091053)) (node (lf 139653010866382) (lf 7231844330904412749838) (lf 139653010866382) (lf 139653010866382)) (lf 3277113)) (node (node (lf 3288670247) (lf 12482936890) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9298122895628379537484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 103364025614356) (lf 909355) (lf 909355)) (lf 3359083))) (node (node (node (lf 1646737) (lf 837764097616855084) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 7896044227642150830124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714383) (lf 1022405086678351898) (lf 16040714383) (lf 16040714383)) (node (lf 8121147495) (lf 7231952429390097743908) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 138547391594550) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 8412724199592309817390) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 15235514460) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 114361960628286) (lf 3260685) (lf 3260685))) (node (node (lf 1288047087359016974) (lf 112161729380396) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 17114325167) (lf 123151745450038) (lf 17114325167) (lf 17114325167)) (node (lf 15101206689) (lf 7969840194643703595022) (lf 15101206689) (lf 15101206689)) (lf 3211591)) (node (node (lf 3154485291) (lf 139651667968076) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 9298185947122674466894) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 8117288050842128351254) (lf 7315497005) (lf 7315497005)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 1105925) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 138552827412566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 9371981940512506298464) (lf 44535388921869) (lf 44535388921869)) (node (lf 1712305) (lf 108861718052886) (lf 1712305) (lf 1712305))) (node (node (lf 9887797105876965343236) (lf 837765197262700590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 9150548925446248644652) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1022418281623388198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466033208) (lf 101166210285606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838921751) (lf 1135019265344110668) (lf 5838921751) (lf 5838921751)) (node (lf 94905178115550791936065562) (lf 9297996781644673400884) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454455960) (lf 7305793435686459179020) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195173)) (node (node (lf 1351717) (lf 136351119769646) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 9298077849736501100602) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 82473304375316) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359063))) (node (node (node (lf 1105927) (lf 13690830853) (lf 1105927) (lf 1105927)) (node (lf 34637904994343) (lf 139654889193596) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301325) (lf 1022420479036063758) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 120956614574106) (lf 2007219) (lf 2007219))) (node (node (lf 1140973581) (lf 927840488210939956) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 95663149203502) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1022424879901212728) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020088509751603462204) (lf 114361021104176) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3825475609) (lf 139646903238740) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 8412724202890844700724) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 7231799294908138962958) (lf 16980353229) (lf 16980353229)) (lf 3309875)) (node (node (lf 56628003282983) (lf 13690830902) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 9298167921729048674362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999689) (lf 91269397528596) (lf 16711999689) (lf 16711999689)) (lf 3375461))) (node (node (node (lf 79791760605869320014184452) (lf 15436144742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105904807) (lf 8486313016404165951532) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448523) (lf 1022401787874983958) (lf 14027448523) (lf 14027448523)) (node (lf 7852564565) (lf 108862389141536) (lf 7852564565) (lf 7852564565))) (node (node (lf 14026940557) (lf 112159246352438) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 9298077843139431333934) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748119) (lf 15235268670) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 104466221613116) (lf 3482023) (lf 3482023))) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 927853678659469366) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555735073) (lf 6125057700878335901710) (lf 53332555735073) (lf 53332555735073)) (lf 3440955)) (node (node (lf 3825606697) (lf 126456320278586) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 9371981929517390020684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 118757188632596) (lf 1958115) (lf 1958115)) (lf 3539307))) (node (node (node (lf 7379454317793767374980) (lf 927836086473162759) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524526737) (lf 7600977387255553949740) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412361) (lf 1022407286104293408) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800663) (lf 101166076067876) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 139646432886791) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 9371954891426951331886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769429) (lf 78074720927756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 114362363281476) (lf 3195157) (lf 3195157))) (node (node (lf 1288063580033433614) (lf 123156845821996) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12819341489) (lf 1035945568885194806) (lf 12819341489) (lf 12819341489)) (node (lf 123709622460577) (lf 7969849201842958352398) (lf 123709622460577) (lf 123709622460577)) (lf 3490125)) (node (node (lf 11611234467) (lf 125358150811726) (lf 11611234467) (lf 11611234467)) (node (lf 1712329) (lf 1026943867054456916) (lf 1712329) (lf 1712329)) (node (lf 7449927727) (lf 90170020102166) (lf 7449927727) (lf 7449927727)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p31825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x419e01c803b20cd42162bf818aa1071abc0fd835f0631420640e8fd8a0ff0af483ec7c50fc61d1283dc037007641e614081fd046941de0e28e6ea0eb087c839c7c30ff21ca2838c5a5208e0c62837c5e30c4141b639987609eb33d6431b506b834a325282bd05700bd41a630486d88f9f204c3ad83188f0b1f3c3fc8784a0cf0c1c16a50658fc61f12819c5fb0b451bae3f886eb00bd121e243903300bd1c7e02f871f034d418e32c85ed0b0a0b54169819f0676165435b90618f861fe4404505f829201fa81ed03f207a1aa2384c7ff0e114176289807ea07b054c81e42e785ce1f9e40387e70c6d416682c810b1f0f1eac37fc8010dfd1bce3798f8704f51cde39b827aa0b7298c19f8a7ca0b30fac2845057a0821ba23d6c7ad0fe2415638c8184a0a7144c828c49d00fd413e40b904d8ff21d2a825c6610fd31fe43f48636a0931fc43d65047a02e1d82822c68309aa3efc2d150438f1a410640086f2a07f055481ec0e100fd40ee1a0833f10e11c7e38f86e8a0733cbc3a450378a121bb602f86ed0f5d40ce81986eaa06b1eb4819c7f10f1d40c6147807e92b3255c4ac807ea05f036403f502d85060e62815c293052201fa814c1f906820c72813c281204b18341365023a00a14b42f584ad0956080c0ff802c9fab18547ea50218d1e183c36c501f8d5e0d8c3dd50038d0e400a7f8cff10db11e8e3fc87a2a03b1ef43c4501b8ed61d9280cc74d202f1f8c3e84fbb8bba3eec3b04fb98d5e0d8c7dc50158d5e0a6c1b08318a02720443ad86cd8d5a1b343178318a0233d3c401500f9f9217aa806c34b0d89402e1e68ce88f03204c3c04fc18b0e3f02804c67d0bf61b2a803c0d7016940162f286470a59400e08f82eea0030f342d14fff86de3bea7fecf4b06613fee24684789ff302c47e6c1c504953c5e78a83371e2e0a947e64ff78dda017a78ac5e90416083478a4ff58e321d563f887548f071f6440387828eb31ecc3ac4ff385ce092a7f8c64506613fbe30686208fb71f6c2ee4fdf8a7a1b1259bc4151fbd201632d8b368dbb1b7440246e58dca200c35b4fed840e17aa20bc4170f451b4635686d09fd708340af83369fd301dc03d818a9fcf18043684fe58c163e623ddc6810d9d1b8637087ba9fc703e40964fd789ea135a28cc5f51fae1b2a28ac51500f614627f0c6030d5a1a041b686cc9fbf182c2f544178ff2205a209c417082600b27eec6ad0d6a3f6e36f8fd98d5a19f42fd86cc8b53161c2d446118b1618441ea86930b651afe2f9865b0d7d3f5e36f86ba9fab0de436c4fd38b16163c0e547d78dca1f5c2ee4fd18bba200c40987d69f3b3e74119828103953f36153841b1f993f3e04b815d1f9b10640164411882210340164fcb9f86205a7e4c58d0b1e00b27e3c67f0d951df63f1877c8ebb150436247358d5a1b32397c5891f311b7e7d8881088a7161c3ae87610dba1b7c39787cd0fb6092c2d484530bb91b8e37187349f8b1cc47e1c7f90f9d3f061e685a89f7f1f443f187a49f7b1b4c7d782469f771f8c3ed4fb985360c627dbc1fb05360c827dac14b02493ece25184d48d971ab43654fb19026200a399c7e30e653ebe39987e31031049e05d80b9004201cc0934fad809a07243098f769f570bfc02f87570ddb1f843764fa987460f6212bc04d0b5a095c0e542d9807607840c981b4859f0b3c31f82d89f4f01340f182530391029e01b822f014d3e9607b80f50c993e8e14f83309f431834053808d041217aa271c0390cd2046a26ec4dd09c619327c2c5af07ea3e127cfc19303653e760f181e1046511be23783a907ad3c4e7898f9b07ba0f6c23183a308853e6e1f783f108853c4e2378f129f3308042f54f978c223e5620585ea8003002c00084c107653e160268f84822703cc0894f9382c20cbc7c8c52b0bd53e3e079814f02253e367bc80a91f1707f47c4c40f0bd53e1e40087369f0b073401583da9f07013c1fa807e9f030584080864c9eff0e0c7264f7d84623de27bdc2331ef300dc053471f90021c7a7b9c04d1ee53dde0f0804d032607327bac2531ee13dce0e6801500fd3dc602681e3039d1dd63ff87749edf1a247b54f6d864205fc387c75d100e1c3a7b5c61506ee1b627b4c365016205ea7b3c201047208cc19b808901ba02a27b2c66b0d853d8e185830d00fd3d86356868106de1b4a7afc3ff00fd3d767ae86bd10061b943ad87e50632176431b4f5d8b9e174c7adc63706323d663f487f90ebd3d5e07881189eab01cc28b47dd8efe177437087dc9ea7128c27a84d49ea310641ec4f4f90261d6a7a6c6ad05361a041908f310d993d2e31f86c29e9308041a483349e8f1ab41b3860303f61b44798831c9e53161433085f11e513d161ab86c29e870a7c16b4f4189ea158a79fc40f0a593cf631e852c9e770c1c1694f399e361ed279bc11f02f13cd635d85d306313cce32e85f506861ada796c6ad1e653c963568f2d0dca200c792875d0dba2054799c6cf0da2188c2e686b69e4b0c6c3148f249e632054797c8070eb93cb6356875b10220c6c31786ce9e570a6418c4f29834a1662793c47d0ac53c9618e85d30d6d3c8e356860303ee1b34790c5dd102a201c3ec4f1f85360c7a78ec3a307de199c1e04f1b9026204278cc6e110353c5e296864b066d3c5629684ab095a00b2789c3a907bd3c4620283cd08a9) (ReplayFast.packedGroup 6 0x217413481f50bd2221446a87cf11720d8c3a247cf8cb216142fa86ab034a0a643e7859521120d8c3e1881311de1fe43ad87e50cfa2024457831e91ab19642c285f50d5623f446a8961052e1a140d2859521121f0c40987f90eb61f944048f1f115f18dc35e815b094214bc296485d8cb217d42dc8f6f0d560d7442e88858cb216142fa88bb121a245c0d28595201221f678d87be8e8b17d435586590e8a21760fc87cf11aa23243ecc5fb12411f3e0fc81a505321f3c844474580761d1445d474180e201bc035806d00c216e42aa8f6f20f6219c438888910ee225432e88750d6f0d8c7ed85c1212a221a2aac2830c1a081c1b98f7304d1018643385c1007200ec35b80610cd20c1c83382cf052a0cec1a985b90aaa0d7484587d10e821f6444c836311691f661b3835f11f91f4643a886f06be21da2aac6ab0aaa1d040fc83190ec21f8c3e888290fb223b44a7874b8b0e1d2a3ecc585106a21743a5c5ff0d0a1d2a3a0c5f50d5600dc01e890b113a236448685850cb207dc0e285ff0d0a16943e587cd1026201c3df88030fb222142c94555911221d443788770b0e17fc34281c503f641c2030c8670d6e17046cd80612116155444b88c7117623542f6865903f620422aac0612116219c35b8d9b0b8219742aa85f50e8222b4485895703ee20461b38d148e83219c35b8d9b00c2155484581a50e82204444e88b506c63442408c81110f91d0643386b71b3601842aa889921161d0443e48858d7a1774297840308421124481487d80761d160d28e8e8aab422c35b86ab0b821554456890b12ae0d9c30185b91e56253c3b085870cfa1f8c3e885a5038a23b22aac65d21161adc01b803b0bda15542dc874510de227445a88af051a08d41b185fb03ea24823a2c6b70e8a20461af836d122d1d1635b8037007621f22aac89921161adc2aa874191b20d9c47e45558bda197484586b7006e00ec3a288110c060a3411a81f512421adc46c406190ce1adc6cd86ab0b820d7441a85b900c2225c46388bb119216140fd829b110a0c62030c8670d6e366c41a85b906ba1aac2e08db910ce1adc6cd88350aaa0a5c1ae86ab034a018444e81f906321d6c40987411149018643386b71b3620d42aa81a5002a17d432e806100de07241ae86ab1b7a3cac3ad8813211136f60d285b9007641dc48645558b720d7435b86ab0b8215546dcc8ad1216253c7958da78b0e22160e286850bfe42643b0455590520d7435b80370076155443ec74510220a3411a81f50c0617b432e892110751d2e0e285a48aab16e435b85490bda0a5c32e835d0d5620ec0fd8f2b0eb61d7c40987f910061d2c35e8da71112071434285ff08a6400c43e85551109369e297860900d600dc01d803d00e20a3411a86210bd211242a9849e9b3700dc01d833b1abe40ec45d834310ed357e146823a9a2b180c490c6ab1f61204632e86ab0b8221bc43b88871e5617b437247c5902620447ec47458b82255c2dc892112c11ade35b8669053e419a35bc06100de00540e485b9007600dc84685c10d6e422c6af87450f8a0d0c44b88d511920db40e28e6d043a34523e2c039007621bc44a887111120db40e28e6d057636f23a2c06100de00540e48037007620946cd86810e8a225c46388c90c0607dc1b68585038a39b468a82150b4a3f14123474580c201bc00a81c9007200dc01d8745115a253c1b681c51cda3a8468a8dbd042a0adc74b83891d391d162fa81a5052e1974340806100de00540e4803b1a220db43a282bd05ba39ba3a2c5850d561d143a387e30ed61f1440787ef0b321af431b84b31149366e01d88b511aa255c4b081a5038a0dac7364d5f807600dc84688ed1172226443a85ed034a07dc1a18d5f043e2264030806f002a072401d8d11047e39ba6afc6ab0e5a1dac4078f329a2300ec74746b780c201bc00a806d039216e401d8037211a1aac2e0801306ba0dd40928e4121221a0435b8d5f0686225c464860303ee07146cd8d11042e3ef26cdc1f70c06084c7de4d5f802201ac03080b3007200ec43788711112071473782b3057636e46998d9b070a05a46d346b78b8200ec01b908d0b720dd4720835d0d561adc45688c7110e3ccc30186811cd6200a35bc5c100de0054030806d007600dc84681c90b720dd472086810026049435585ed0cb2426c6af88970d6e23226afc681002201ac03080b306ba00ec0d28d5f213a22bc30186590bda1aac847509d838a20a23a0c6590bda161435587bf0e82200c2cc82c109821af284dc6590bda1a042dc86ab10de222435bc603038a1adc2c2880b21331f8c3e885a4a12f196484ac5ed21271aac35b5091807600dc84683751c821aac47688b9113221d447785ed0cb2180c0d2867d06ba423e8448e6b902620443694e41802601b40308125002201ac059806f002a072401d88b511aa255c47e889512c20d0c0d281c51abf39ac6fd8d5f070205a4720508d851a080411a508b8d1241a2844c5850f7e16526fece731bfa0b84735472b8fc61caa843c037007a125c22546b98d561ae2795c1fb1e55404e13982469f77182c24886209f631adc7d890128f0f1f8c3c349218bda161432e86ab006e00f448b8fbb116a07ec14c831908061d6c40987bf1006164c35e852f0842112449046e58dca1d6a82cc4bf20b13eee48b88b503f60a6418c85ff1f75)) (q (ReplayFast.packedGroup 6 0x2c46c150c38dbe424a860c197036142fe3ce880ca17b0e8c1eb4fe78a6a411423e8fe7101942ee0b184d68f3717bc27a865f094614c41d884c5085e1df43cd50b98f4e1f7a85bc1631c2d42d61bb9020a167079c0e450b18cb64112857c3b30ed2017a26ac4f709a942b633586c0a157355c23c50a98d5a0da414c8735214f1f9c40a50a585e20b42851c08f0165428636e87f4a13f03e484ec1490249426e136826f040a073284cc14f022d425610383308e7b023c05d42798dde1cf413c4f8d8bde3e32848c1af05a1423e3b683b2a10317d435e46e782421c2437350778cd641c629e86c0a0cf023c7d45063811e02d282ec6831032405c3f150598b261314829c79d0f8d411629a903b8be61ad2819c53f0d8140a63488f6a8fdb11f43f6502786963d92803c0d901714006071818a9fcf1b842b14f418a663d027f1cd5d02d635127edc18107313eae0ef8faa9fa707a40dc428785160a1c03f4fc781f204927e2c5f51fb93ef632a8fb789fe1a627d0c6ef0e7a09ea7cec5f30a6a3f727c6c3b10b253dfe2f686bc9edb07ec1904f5d81ae02e27a6c1f70f853cd61d183da9e5713dc34c4f138cc24222229c60508a53c4635590629c831ab47de45198d5614626fac6af1ed9366e3558f5c9ab71aac79a4d578092390213fc27f1be923562c48d5690bb161c82248138936414a403c04d1f39200601b8fa08fff00dc7c647f986d6366a3fbc68320011fc60278f128fdf0d8c7a647ed8bfa3c423c4c5870f111fae3568d5a8247048c46a47e58d5e3caa3f1c58720651f86346885c8fb71abc81441278096049a3e5c35f1f6d1eee35687ba8f830e147bf45a78b0e169a18ec6af0639164e2c28592821300c408445a38b0e168a0d3c033034d0ece01a83b2876b00d41da40a1805e028204ec02f0139027e017809e8243010c090410d806204320e3c045038d043e018810e876f00d41db410b8062042a1e7c047079d0f4602383d08d9f1ab436745a58b0e16923cbc8070f2d1ef640387c08de3204c378479f90261f2a3c8c8130f3d1dc63f087708e431f8439046f78fc21bda39dc7e10e751dbe3f087908ed71fc43b747018fe21c023a8c76b0ea11d1e3b587468e5b1dac39647158ed61c523d3c7bd0f4d1e763de879c8eff1ef43bf47138f7a1c4a3e1c7e30fb51ece3fc87f68e871fe43a147998ff21e623b9c7f90f851da63b487728f271da43c947798ed21de214ec7b305391d9e3d987668e7b1ecc39e47238f661c8a3b6c8010ed9003e3ff800e8e4b1ffc39246378fde18da3efc7ed0c6d1cfe3f586368de31f9431b45dd8fbe177214ec73f0539017e378805e8ddf1bbc02f46e98dd2017a373c6e700bd10c61d885ef0cbe10c404d8239033e16627dac81d0e693ec63568fe686331abc18c43218d5e0c8218dc6af06350c7e357831e8d6b1aac35a46bd8d561af235dc6ab0d7516562c285948b2f16142cb45998b0a166222ec04f08b936f60248dbc9f5b012c7da4fa98092401a7cfc1fd204d095e0f182569f1f07847d640a781ba029a7c2c04f1f513d5e0258fe29ea318047e3446f809e11ba799c1e11f3d3c7e01c8f8e9e3b079c7c241138072044a78cc0891ef9072602681c8839701340e541cd809a07320e8c04d03a10f6e02783da87bf013c1ef43d9809e0f621ebc04f07ad0f7602783dc839f01340e741b3807606ca055c037015502a601b80a8833b163c0ce43ab8b1a0eaa08cc0390231045601c8114816f012405b40bb809202ea2d9c58b0b653a8601c8f568253012c094412d809604b2095c04b025502e602480b88167012405940b5809202d2056c0370159045e01c8116824b012c092411b8072046a0d8c03b036106e601d81b8836b00ec0da41b7807606da1dfc03d077d0ef601e83bc878700f41e143c1807a0f021e2c03d07893a763558f328b3f16242cf4df7809237da3ecc03b0fb13a5e0268fd29cdb00f478e47838f061772735c2170426344a36dc4150bd5003e36d800e9c8302cc04880930bd502663268103013112a62f3820d04161934253c4a7095200b2717ce551dd2158477640998bce0262716c13d006a416204cc5e501323f2222fc45f0a92127a3c4c5fb0b491b4e356860108ae1b4c78c87889bef03642308dbc9beb07f406c80df04d63ddc11a445d88ba3d426dec093016936e6024804d04d5366e30180b11ec23ebc125421f8be2069410f4d5b8bfe19f43694d578b1e179c0da8234984716142c38c229a2b101423e8456851f0a3c2aa4d119b0609047544957915e160246ac4a910b922be288905c910b052c0a486a890bb143c27847d980ce00740da47cf9aae37d40b78e2c8e8338bc6fb816f1ab51ade305848d0c41155630584930c410186038806f007600e4035806d10ce01842dc85550d6e0cec6cd86e5860e0b3a35bc07100de01ac03680610b7215547b7907b10ce17043a0866920ce0a5435b86e5121623b44a789570ecb07e41b18fb90e8b1d943b590808dcb17d47b786ab0e8a07e443586e506d20c62372c6590d561b923adc80310261d6c80a474580e201bc035806d0aaa20ea35bc5c1111221dc443889510ea196435b474180e201bc035806d00c216e42aa8f6f10ce17043a085f50e8a242c46388ed129e255c0fc865d06c61f623a2c06b00de01b42dc80711ee60a0c30685551ede) (ReplayFast.packedGroup 6 0x1b6292bc99d132e264c1ee83cd1c3d492e1d68592a3a319f42fd82f10bda17d44cd896f249e263c8e881af2496262a92ac81724a71ecc34c51d18bea25bc14685f3132217b44cd88291056492c4c5866f21d20d4c1dd823305a207fc10191d0a49717d44b785ed1336174c19f83692496494680d8fb4a49f0a341008349046626340d7898b05e617044cf524b86320a5414c898b0cde06bc1a982d0a45348a42ca5249a47e1a727b3c829033e06947b3896ea11314f436290710cd6266c2c28665133e19b44c58995247e492c1ab834b249225bc4c785f1034a4224357923f0de2128c2a28996a49b1cd42eb831889631d0c3d987e9057e12c434e524b8cf219d44cb854d134549261aa834b13160a644c752478b2610bc3bfc77f0f8d49160f681b8a4830fec1e246278c52188c313864f209a1e8c17684d705e213cc354485d879a217291fd241247e262a920d24122b22682921c1f90631490632d8994a47f198c4ca523d83f225ba145c23304720a2c054523b8b0a266a91cc419077d48de1d68448a46b0dbc79b50a59032205c83287b30b2a1a6c0cf90a4a4671914168522d853e48b2918c40f1fd6112422180df1ef148be0ae922d9e860b440a78114a45706bc11952298f7a1fd2913cf1b0e69489611d82370352080c016487d90fa1652911cf1b0d95488632e833f2125487e79c86caa43b054428b521b894a193290cc5330cb61ad290bc74b038a1f543a882eea42b1724030807ea10b038c84252138d4a1a8c32641a7856e069a908c129241f03f407d864ca41b021c0698f7901524734059920b8816185c8a7520981d20432903c5e1088910e621c85eaa40b0a941058336a407042417d92018eb21c128ffc3e3073e042c38383b2a3fb053408a47259f2a0ef20e3c725038e08f405951fb8dd21db637f810a814318642f5405da0821db405083b7042216440dc405980ba016402a87ad0a0947e62bc8620953f19bc2cf476987661da437d4a9987ea0f72549ca9909fe13e45494a99953213d454f47078ed21c1a8fbc1550a3947d607c8faca3e7047c8c88e24a3e317a4119439186060e428f7c66d0d8d47b621985eaa3d707740198043026a3fda8f4c43d01be0094054473fa02e1cfa8f3c59d07811c8e07f864c8df3166c0da405b83c2072202bc05b00ae01740d387230e0a1be48f2c109000e02728f1c0f302294786353830ea3bf45fc08551dd81d6042a8edc46309da0f5a8ecc0890151475e3918704a3ab0e8c79a85b70781474e1d183bca3a30a8c01651cf8d221b628e6c08701a602d28e5cf1b1e9e1b328e4c62b0c66471e39a91c59e620c628e1c08b2383037c05451bf83d206d28dec1eb036546ee32d85330d7146e61f68561019e121a8dbc59d078946d62e68734a3671a748d8c6f10fe546be83085928c5f18bc18c51ad8bea196c84951ab83f6092279ac3ef1e6946a60c781a6a34f08b40d951a58782110a8d1c6591fb91c3e01e803708890c761b281fb1ed21c3c18e51a1838a1fe28cfc151023546761008334a337055428b80770315429e2c290a6a3330d2c7a28201232f18fc19b5195854e0cda8c9c0db015946460a3812aa31f035405c518d81a602b28c5c6030e6946263c0877aa30f194435c5185894644c2840c65b2101460e19983350c8a178c36c518189ea15928a6c5ef229945fe37b8702a2fb081c19c517b8cea1b3a878c37921e10d461a886c2a2f303e40945177852e0bb28bac11f05d945ce1a786c2a2e319d48a24e418c0639028b7c1a50cc216528b6c36f0f7545ae1b886cea2d30dc48b151678bda1ad28b2c33f0fc9458e30186d0a2c30d24870515f8cda1b0a8aec375069643cc361515b81c2062a8acc66d06aa1b0a8abc5d30d7945560fe8236a2a707f4136515183020e428a7c1fd0bd545361d88598a29706bc16b5149865619328a3c1c52005104e20985eaa12319bc84851458d6a450e36f86ce8f2f1e5c40a514189520cda89fc6930c99448632e85f5224144f60e282eaa27717d435a51398bf6447c40b8f60a2330dcc88c51378d1a44a289ac6011ec144ce3449128a263047c897c4f709ad44b627b84c4a257173c35e51298cd20c1c3545127823e0f3426d47eb8fd644967e5874aa2471a1480cc1c50e964064175512186861af288fc5870d0a1fa288ec29f06653d363028f4ca237083419a5119840e432a88bc1f90682405288ac7b30d39444e0588605049144460968f5701f60cca887c6f11005443614d9002a21701f403c851ea213071475451078162181468a5105a172135a881c2e10d39440608f86871faf128c7eb50ff8ca2411279dc6691e7543f62f48236a1f7052c09550f981b6111287bc1e5039d43d603a8079031543ce31c863f0db2178c19850f18c2a081c7f8500f82be0574197900ea1df0a7c16950ed828e049226ac4a309a9159e3008fb108fa159c68a50eb8dfe1ba2874c1af0b3d439e178869ca1cb128c26250e38cfe13d43678f390ac9438610083308acf05b42b350df853e193286ec7990f661fa426382ad0d39436e2f686590d69436604880baa1af080486550d581163de2869c1a9046543460a9807ea19f196c33f84f5219b1ed42b250cb868e3e8a84ac37321291ede36f86ca882f105c26b47b58f6e1ed436e8f1b21931ad42e686caa18f197c2519058a18b))) (q (q (ReplayFast.packedGroup 6 0x214991533d8dea027c20e83bca6770adc180533982aa4c0a99bc5ad0c1a072a99ac59d0b954cce2d081cc8ee31dc428251e182ae4782998c5af03994cbe1fd83c0a65b0fd41ed532b82ae1a9c200851aa653036c054532781b63de2992c3a307de0ef2991c0cb0852027a990c085013d4c7e1f283cea63b07cc03f531b81720ddc2ab470d8eb21c3298cc71703094c5e04380d301514bce07992f29f4b004400c807e85973e9408a42c585960b1432651e5a0824792900d201021d4c56216809ea62701cc03b851ea6231f9c3e685a889c7045c2718fa4a61f011c1cf90aea61b0b140da530b83e6172a984c13923b90236045808d0bd5479e1fd91e6a4ff078493f51fb806247ea983c031027a0fb48fd530581a63de2981c03701b601fa230c46108da17aa26cc6790946195434e87f30f22136212ec65121250946128825d0bd54c0607582b702114bfe2b8818aa5fb0114377c6ef0eb20bea97dc07700ea0f0401581b4a5f303ac09e84bd1f0f042c7c38504a5ef13a407e8128a5eb11cc6de52f382a20452978c47507ad3d5603b8f54a5df11d483152ed8892127a975c3ef08ea42f27afc0e51ebd4ba601a83eb1fed4b9e1fb843b07790b36166929aa5cb19b433581b4a5c718ec7a252e18bce16242c792df015201d406e81b504654b7e2f392de98ab31446498cbb05763152621c0c118854b7e11c91bf046d4b76627813d19194b6e15a813b021146a615d91a8a5b3050409c8c5aa5af034c04380b2a5ab00ec01b8238a59b179c32485890b1e18ec11b8233251a4b32969c085013946fe2c4858f237d4b460a8851ea59f03440618c42a59b0b4c0da52cb828a4b26078811498a34b2462b82b318a14b2615a82b719294b1e21f80a8a58b00d40198c968e3f063c38f52bfa57e1ba2961c0c7019e30ca960c6eb0dd21bd48f2c6ff23c94afe37f810ea57b006403180a8a5770b2495952b98c761b0a05bc087016d4ade0758e2ca56b03cc08c52b38b12163c9484cbf998232fc2148c2ea5630fb495652af804202a2635c047008631aa956c0cd1f414aae32086470b161634278846307b14aa62c4858f03da06d282cc5ef07624162953cce3097e33ca644cc89097e3232952c46b23994a8e2c4858d07814a86035807501be039446a529f905e20cc03f529d99e633bc2b08c8ea51b00e4946529b829e046a94cc3670e8a1f92259c7e90966164a94bc1c5138d4a5616c8268a527037c24f529183d606d2947c1bb04d54a3607980891f913c760218f1d1a891bb63768504a5170adc944c1171a710aa60cd82a89e3b011c6c584ed1e394a1e1d183c08ee31dc43d75285a41e04b278ec0451ada011c78e8d8aa50707940e6528181e20514094527f832606c293ec0dd1ef149e6152820b066149ce85985b2a4cf07b42cf526182be446a924c0e301ca0e5a911c0dd01ca111287cc0e321f1487e24c91d181b6111a8b9c48d08f24834223516789fe19d490f8564a283035485151378bfa1fdc93386bca14b171c7b3c5c900fd12a691187f286a33d9c4cb927913460d44254899f226e42948b989a0a14b3d9c4cb9279134612a44cf9273102e20543d986dd214a1a4c4ce89950cea15144cc84ff2432474492450a5a4f2268c254899f24e642944cd858922ce3d9c4cb8351226e0a7c414882b228214a432650a58bda49e44d184a9133e3d9c4cb8351226e19d414f923f22ce429289bc6750cda19bc4d08995133617b42a2854f1332264c90c87b78c021eda254cf67132e0d4414f8669105620a434684a9226d459e1a38350a26f19a414f8347226e0c1c19b850f23c60b4a1a8c98b22ce267c2e0899b06a225bc93089a124f7199492e52618be2069491f8e9d1016496e832859486a3459c4cf926122ce267c1a889a10bda080493c89a3247e17ec804867d2112206440a833b20ca1b7492d43518cca0d42930c5b91339459e7b3899722ce15144cc525b9d3a25bc91f85ed051a08cc927c19f0b29459e93089a124e6205436e88170f6649e44d191670a6626528b3d23f1d3a25bc33a91671336493c92d9248a4e749e493989a2a4f33d9c4cb92778d2249d63049258a4770d3c8af5089a1861b2a7b3cf6721122684355923f105220ac2a485471346264c3008f511032205480b86dd24ea264420285f30d6a424c297833b1e2e14ac0ae815f1f92405c3fb899d0c0e17ac0fa87c30b6a48ea93ad0891342103c24b92750c42181c4ce87f78b0e1fda92bc6650d853d9e26692570aae268c7b389a124ee200c78d92729ecf133492b8557082a182c4cc899509ea0d2c36191590d8a3d9431d863f0cca262c292853f13363e6428a8f67240a06dc74a5277882a266491f904513221adc2469275a47e0a4c146896f0bea3a7484986b513160cec297829f1fd63de42235273a2da263292bc999099a495c09581490296051c4c68375072a422c1a3899f131613e41798edaa4af263408f8553132626642668375211640844cf899d09f20f3492b8e2507e6387a938c64b0a4214a478a8338a4df1ad4936d0a10d3149ae3329032a4d3052409552678f3e200a932c1a92459498e2948f16a0ab1bac82a5261a4ba49848ae89a2a4c319944cf9089133219d44ca84ff0cda262c91f898d24bf0bcc34e87f31e3645b292ec34b0d85496e27f89949f2f162c7cb525986ea) (ReplayFast.packedGroup 6 0x1c5291ac0df01590f761f8846307b947461fd9334859b0b3416551b7808604dc37550e581b211ac831503987f646da7cdc59d03693e560a186ea800b00d43b586eb000a0eca7c0c0dd26a93d7e06b90a29cdb41049a54e1981be10fc8ec4e09803e0f026cec151269204526c2c5e3046535fe39d871a9aef07c47af45ab812e02542f544658b5611941ec4d7381be4d0a6b7c2a10059016e0c9805a9a6b11ac06c849e98e7182c7ca477182ba00b2177c29b05de40e418c471587d212e421385d18ee20eca2d8c69120d113ae128842f81ae355a18ec53721c909be202842e84cf18f432186a883570fc41ec417784de178c13340a3814605dc505419d8a5a12942ab4179a46a1c5440e8f6082ef028c0bc81770a5e21545149351033a13ac51381ab0a5e4d442d8852d02b606040a985d118e61a2418e91730d520cec1ba90f2863b3dbc3448553133227f418e927513b531ce0a980730b6214b40ad935b1fd217447b786890aa61aa44cc80b913fa199c05883c11b0e34e425f8d928ba3285c0c08a2b204a271a2d8c8550c7a190c0d581530d5106ae7f490f5035513ae051819d142e05e40bb84f723e6271a0cec0a314524d44297817902ee060425285510a5a28ac0ad854f13fa18046398a270cea1b2c40d8713033a13ac2788641138e0dbc0bd80b1133218342f581f5040e1fbc4ed44eb90aa3fa487a81470357062c98180e3088d06762a88a2b094a153c2968fe909da13ac2e8885510a2111c06d80891ef2110c9438f850746162469a815d1f32080401685b1054a06ac0ce4d358b12056c4ed816106d23c94080833f0cde26c22e8c3c713fa180433a86cb10321e1c23d83f108b2115495580b10ba226649a9860d229e17ac4bf820719c30d044ed4c73894a153c2968c7301c6062c24a81470fc2170495592870b72186422483d90bd602247bc820122e531ce34684a50a9e14b4639917319c213c40a391d1031533868e8818b00f60f642c58447011205840808e6d088531ce34684a50a5a2154428815d02be31cc27884431f9239b41d1864d054a00b2639c4a50a5a057487641799452103c9a8417782aa062c06d80e30a5e28a42239350814714bc05185330a6227d4207817702aa05e20bbcf9b014614cc297853113ea103c252935b02ee12f425c84ff1476487c0c585c11bba01ec0a392870fc105de05185331f3614bc29889f5081e12942a78a050a5a31cc9ad84c302ee35bc6708d770982487c224920d011235cc69a4d77940a103c90f8449241a02246c28d7381624d644d04ce198b613046704d6f947e103c90f818b00f64a8c20784a50a9e281429684c3243e062c0a9812f02b64d6c0c08e091b3a268439e83711afe34d46b9817b07020e1c07487151aee35bc40e82b503be44d49014d9d82b6060430685eb012a081c4f18d9d06d2466c359c6b302f5382620784a50a9e281429684c302b605d405889a10c1a17ac0fa8095040e278c6ce919b102a3cbc190829b139d36760b080ff0ce619d42788f811cda28ea261c1471f8d05de05185331f3614bc29889f5081e12942a78a050a5a056c6398a3f26b6367426084c3096a38640bb8179a43e062a0bbcc6f00f6054c70481770ce619d433e84f1147628dc2db928682ef06048cd86ad102e206c3f48713055a05dc0bc89b901620da44d0911913c5466e30086ca9f37028c2998c730a6227d4207852f2336287c27a935f243e062c0a38c711f354d7e0518533143e047c4e74c738a5e028c299853113ea103c9ad81810aa2466c9af8c72a5ef03548314dd9a5ee45e42964c738a66287c27a84a3139e1a1c08f8fd70f421e9c6ec89e32322384c6ce8c6f18e60dac26189a10fce446414b89b89bb31abc1b0829b19b6376426187dea6bf154450f835d06ee273c4d08687023e3f5c3d4871502fa02c49aec5531409028e2978a130a6a27a420780a30aa2466c9ae8381070a0dd44eb89c30aa2282408f91f309f2284434491330d5226b431e833f0a5a3d5c708535da0d2270c3488a092336422c8f984f9142140968b692350d671c4c40d40a3942a14d44f4840f109a212429781810146487c0c58155028e054c4e1916d06de206c38986b324e214b40ad923502f62824057854f13f202c44ca82071ed30a0c81246b3938645b440a86dd1e5e2134424852f13ae45cc3599221135a445c4bd828d1ed20d4c32582a30a5a058404492249ed3270c8b6881b0e264d6c0c0835326ba0b4c50486390c7a153c278852d13f24bbc0ad8f691f3e2652359c5d30d6640527cdcf9b0aad4d764e1916d10361c4c1b78181099a047c91a815b0a5a12b40968e168147285429a89e921ea0e1c05186b70aad4d6e0a6811523c603dc29640a3870a0e1c1c0835d081e21342978181094a153c29689f902b618047d8881510363cbc389817b016226541b989d713861fbc3ed81f512f608dc05192cd01b64d6630687fea2e7009401484ab02c214b27cdc60b091a45cc22183a31f360f6c2da92869aff02c41b88d7ea6af036c9aac0891ef14d4e3289088a6a3282c29b89eca69f3c6c7a847af89da04a2391cff70f5e141a080c1010e454d36215934b810602fc04f51eda3da02a29a4c01b002605441fe807ea68f0fc423383d6a68b11d48e647798ef2017a9a1c43d01514b1e06f92c6a68311ac06c80b4a67f)) (q (ReplayFast.packedGroup 6 0x1f9c3f48815101246d2a36c29b09ee128c33d865506c244c466d90b8a4cf499c016546b851a1adaa05c655281551a635786551362285c14c940b8946502aa33c0892651519614c82c0a8c71ecc32a8698a0fb41f4160480185061834310932f0932200422454618c1612349fe83ef0885517e1b492429fdf0a0c7f7545d853219d48e3c3670c0607ec8e3545b8b560582a2ccf4f0f7d515e3008734a8ab3cbc92154538c0a10143eb4f5b99b63d6a3edc3410fb64202a28c28d072d513e9c389b0a89b178c11b53538c064d4a8dad1b50d69512e27b8ef8a8931ad42fa897ea88f028c4bf835307294f6e2c393da8b5317ec2d44811868207e42fa8810a70f0da419f829926be4e1c9105445868246b29b2c33f26c9510e06a80b4a88307f436d543f8a6e40eaa1ec8170f7550ee91a93b90c4150e64f683b1144550de0fc938e8fb740443ed54358f32202481d5433a6a228a2a18c03b00720b5a9ead3ed0ebd0f561ea927288631df483285850bde4f54218542f87622cfaa16cde11e1e12fc78146378d5a18daa07c6af1e5e503a9f2d00527ca14b2a15d29b1bbd4ff624693fd279150a673294279c4a058c71e541f8c06507aa12d2271005508e51490db144550863068f8aa49b1d7c9264637a39218dc3f4901b249b205c92651c98bb24722a0fc60115c54d969b287e49fdb18347f6541d9dda3b9425f8dd6a29f18348a7541b8c2a3fb2a0cc15f02ba3f229f1c5ab27c5505e3d98f2aa82b12c44045413892a0f02a08c0b11af50cb619685eaa81f4fe43f353e5895612b49f285ea8e1f01c401e803700d64bb438753c9891a4f22a06c48d081611128a5c3f7078942465df90db17710b368a582cd21210f4e1e99272a46f026c91b540b8cf246c68d88f2aa8134b8c8a743f987f20f123eec7dd04dd167e01e803b0b3d501e20293dca25f128c8975405892e14eca01c40f088d500629b89f6a7ff1a6425c85928e8f1ae43a3880ea7fb4c1423c53fb8e021e3a9f9c29b0cb64fca6b7cd6f0c994f5e32d86ab09464f5a9fcc5d90c660c629f9c4a327e545d63439174a7ef447c51c53f5880a1f0a9f9c6871b354fc6026804f0b654fbe9f688090d714fb633d82970961410e8218484a7d7064c0e553e98a6e274a9f3c0eb0211132e018803509954f5e2c393d6a7cb0824102802ca7c704040b05053a0a616629f0c5f10b254f7e262879d0fbd4f762c385fd0f854f6e2fe87d6a4cf00ac1dd92669e571954795512d894644b236dc6170db54f6601081149e5719e479553d78d061fa29eac1f50f854f4e83691128963195425853d187f20ef29b3c5e904710e960fe83a503fa162487481af26cd0e962c490e9074a4f2a9e7c03b006e08ea9e6c02500520582897c679225d4f2e87483fb07794f262058446a29719bc8a553c78bee1f0a9e2c14f23c54f0e100829f069a0cda9e0c20706694efe21b85eaa2fb0de48be53bd811a02a2145c28b011208e29ddc6f10f7d0e961d285eaa77303740564e538bc2110a6bccd791ca605a470753b7805204629dac08d24f94ece02f879309094ec651e8a210cf213dc34e43d3809e0f4c01653af84d205dc30b9062a157178c2f385e92155025e04b8089088d4c4601280b489b30f3426c44db8d0e161c1e693110fbe0ba43d384daa4cf167c93381b0a75b405c2d440ab811202aa8dec29f275a03cc7a191bd05a54eb614f922d036601e40f5811505a54eae1468620a75307141758247274f1ccc3a653a59d1e087468e52338c7248ca869c1ff21a54e8e1038fa2a7431cf405d8091066d4e7e0b28d7aa73b49a4095814505a54e6e14082332733067c9ca5397881e403a9cac5ed0cb216529c9c415201d4e462078f98a71f1d6c849538d868225ea9c5c20104654e2634486d8a70f430c9b1c8030bae4d8a9c2c3f507ad4e0e84993818dbe45b29bfce9d0dbe45a27f2c4151fc91ace30180b10d661cd29bcc33d26f14df6396880ea187430c39a5051893641429bdd22120224592921c299067a490a9bcc29903f20c643b0875f0e561d0c33081a5043e0af413982f107254dde17993758cf61a6a988c587262148562e392149e431ab479045d187d61742987c3e3261d480e09d9202a37305048dc51318d0e44c289cc6ad227149463409250a6e701cc8f1431d8cb60c729a9c67526a5136627b84d8a42f1a1490b52638a42498a8e4c5d5239146163439184a6d70a6c9b553698c1e4da2980c13b26014cde0f39336a2e710648b951a983aa46a29b8c139021542160a69084834f07740d351d587f647528e8c1ed23a14dbe23590069f3707b47cd446587ea119237cc1ed0df14c360f5930ca3c307cc8f0533183ce4cc23fbc5fd0fed476e1f891daa34f07a48d347898cfa1e22091c68d02451f8e33e87e28f971abc3e5498f86a2263a982c08726094a1e0a691e29e3b010478e43ef87de4a1a05bc0d3016d4db61fc92a2a1d319bc87450bd87de42f222ec3f108b93e3e0c98f8e9f0b0fbc7c24f3380763cca928c36324a23ee29b5c1f906c60c629b4c68f24e53c862c38f211fb135be1518d6ea6cf453c21b82349f0f04f47c35155850245529b2d01b101e1ae29b1cf4f06313fc61ba8ff0a6c314fc362535f8b9a174c8e35359887e18829a4c24b0bb6116a9a1c74b18014cd60f481b0859b053c16647158ab6) (ReplayFast.packedGroup 6 0xb8c1dd834906762a941738a2b065216d45a143bb86522a941738a2b05c60eec100828d046e336c1cb43bb85c60eec153815d06650eee1b782e324c249e42da81d11d5222ac1dd863f0b3e499a1ddc36f05c6498493c867b0caa0eec5268c0f289522ae4a281c511552936171926124f219ec32a83bb181e2934a2443bb8a5e0eec01e9230954b0b8c19482070b120a0c3068fed04da37dc31042e785c644641948fc505cd0ca61718a2b154a0ca4454d4330a860d441b68efa86530b8c7538349067622a45158aa50d2e19c489f836f1686337c303880106523e22753ca2b154a4c2c89f4aa5954a50cc2a18ffe954b2a941714cdb87260294578c15303152a96141931e915328ac17191190cf62a944549378954b0b8c88c913e949b19ec40488030f463c6c6be918515e122a61718347053e0ccc0ae8fa30bc6498493c90d7223219ec32a91ab0a5e46f445442e794560b8c88c83470cde0a7c199815d245a016c7ab926124f2435c2c4867b0caa1a5c3568aa52866150c2da8695149a437c1b68d7d0942336c70a8ea705ce2052552c5b515492d0e33d835106da35f440b88150dba47245a182f3052e455a8e4d1ad12fd303e93092790662178c4548d7d102a1b74a248a28915322a46078a4c9f8b28ac17183470cde0a7c199815d24f2162440081d124c2435c33d8655154a50cc2a18a4d06da3a9c0e28a24954b19bc2cf829f077629346be8819102a405c36e8aa522762be63a58c1c954b1d2c5524a4d95fa293457c836f1f890eee297923107762154016513fa39244fca1951c98cf64724171513f881e19ec171852f06a235f440c9017227e162c3038f99081e4eb6a308556a63f103c98f53798a9e507ca1991b10d954c7e103860d1b7209a47f6858f0b1619240e6833900de5062985c40f0cf60b8c93c926126164724207867b0a5e0d442a7819d1afa1c3c0ae8819202e44fc3038c0ea61742543248feca3930d448decd7d2363205436e9422a3570b8c86b9279053e0ccc8de86391f46178c88c867b2462153c1f7941f24e61b2c40c9017227f0d447adc74b144935f61b6918a981f1a4c1e94ba58caa46c2551c27d28fd2006252913e8f4b0bcc1b1829b0cea1abc92691c927d91de63bc931e8ecb0d8c14d852d02b651cc36742e3938e0b8c4ed8765174a1e948ac867b10020bcc5518f6516820cec4cc829b06be1f948ab875e9547276c33d82e30eca2e9451585b106c22a8a5d2d033145618e483448018d5e1a5c5a285b10a2a51b459d4765938e19d434b82e322621e948ac89db05360d8c3b2880115463d9419d91ab0d2e145435786551676297425184f703f23d6a551c9db0d2e0b8c89887a522b22a8c9208ba490031a5c3b2851513b60d8c14d86750f4a0b8c357840f0a7e40cc362863d067614b40ad831b0ebe406ca3b881d181e17ec39a476593b60d8c14d86750d2e0b8c89887a5100235f47b2833b0eca46ae1798b4122ae1d7c92187e51499455e82682eb144a07144cc4b4185061834310948b0b8634d23b2cf6506761a5c898915916821d9452e511f83f249426bec2e313b619d41b1869722621e946be8aa3a23e2a8a898d15906ae0a341cb839302a607cc1874aa385e60a6c8988c1715462bdc921913d838a1d7c82682eaa2630bcc14d86af0b0a44c4921833d27a944c655290191499447e141860d0c420ffc2e5930b21ea0e626bec2e313b619d440083630f4a45645a08b3f164a17eca3a8bbba44e1efa400c4a506c60a6c207853f20661b142a790ad0a5a18ec19d835702b645cc18d88012036507c7da47a5a04228ac4e387a5291a276a5d2c6970a2a2cec5928b3f09ee0ec47784a8d852643523d2c4a50f4a276c1b186070b160b8c8ac86970a9e507c5dd85b524822e94139828d052210bc0dc8d7d16562fbc54682f326f206941c48e749afb0d8c6be8363226a206440a87331e5e490c52680b1235535f65598b3f164a02c41d88d7c974b181c31085bb0b7a2e9424f4bbb8c0e162c207853f1f1214b4362809506ae083c5d9c02702c11e96171869722b20a0c30386210b7a2e942dd8607050618842a787a5093d2e9603980e3061e0e623d2c6070b6a162c207853f1f1612be8b9880085c712bc1718361138d136e13f948485c712bc5df911f0d5616c45d984a316aa19ec32a90210aa62eec5d285fd079a136c89882e3275a1e9288fcb55095e0dbc5e04d5ba0761b7c7a844af895e16c46ad44af895e356e34b85151df213dc50b44af938e12bc4ed47ef9e5e1b748ab8318895f28a466f829b0cf61abc32a947b145625fc3f7828d144a3f6440b8815209a1ecc88f8f2f0dba12bca1f8d5b13da0ceca10839313320bc489e54479b4e1f2a257c655095e513c34e82f1288d523634b85150d5e51b450b47ef8fde50cc2a7948d0c0227f23f7c6070b16103c7c481f50fde52342e69144a91b1cd440a86dd0b6a508a3f7c52f0a9e06744fe815b0c021fbaa45c17703ce426aa44c343218546860fb91a0a90f47348728446a90b0ffc24f5483895e1fa2a3bc65528ed514e0fd9452a903128c887547f83fa48aaa3ec60b0c41336e34b85150b0e336c27b8c0ea8971a5c6088515289551ee0fc8341288a404418c54798d5e07e49e3c405278d51de25184f719b61fa2a3ac6551f1951ce7988320a8e3079c0e7546f8d56)))) (q (q (q (ReplayFast.packedGroup 6 0x17ec2da8b34a1232a8466e83551359337619d867b06c60a6c9268cc38f664dda3ffc08d0ffd2a86550800f0cf6195427f833b06c60a6c929924c95430cec32a8cdd19862a8266ec67b0749330e1ab833b0a8a151c32a83630cf60a6c3578cc326d63ee49fc85d70e6a205c3f484a312f9330e80d881d198644d44fd4cc38ebe1e8c8c24aa18cf60cec32a854519860d4c55083630a8e4242661c5450caa0cec1b1867b053633747dd90911986503a848c8150f4219ec39a8601230a2fb266ec311051a0d6a550c36305363cbca07936b09462a8260ec60318390e9614d836326be424c1d284088f4b200484887a50a8a337445589ae99bb0a6c1b1947b0caa19ec36486ad21e2061c863828d15f20dec66e901f0ae215d440b8efb29063be2878c29b06c651ec364894d218e0c141468af9181d431e455897ca1232d0c84850b983fa09aa848c8ab143d3e6698b826a9e4701d4039830e9987128c50f4c6f91562a82622c2230bd530763008ae8981f0dec1cb4af983fa4f3c3068fef046636e457c4b438a8a200259fc37b07252be60f6905095530e6c7d383948e7f161c39f874a954b1fcc78d901e929b0e6c4a5c39512930a0c1bd49478b0a0ec49ef48ab86de336a454c6550d2e26ec17993b090a3080411b4801801e271a2ecc2f322ed12ce17986af0bb2174c2e793d5202910269af90c2874b200c2eb8f4f1f710b8e2059460801f102400790270812003c17183a506ee45647b2833b06fa154434b85150cf60b8c1ae865513b626644d88a170d5e0a6c3f282f3094613dc3af8cc30fd1101e08282ce801f003c171840709651f7e08f8e248f170a3491545d58a56403a259c2e3074a0ddc2a886970a2a19ec32a8a2913b6266450b86ab0536128c27b811f0aa627f40588c45115512be7c684a3277510c60fd8fc48813003c1718407001e19ec32a89db1456288c357829b0b0a154450b88ab094642e2203c37514550f4e25187df0f4e46121d2c00f14550c962c58800801f003c192834b05c60dcc3628f650a5e14fc3568999144650e44f686030b0a17bc6378a17074a44d420288191e9a10c44bf43bb835e43a4220823a864b003c17191590cf60d7419287350baa0eeca3489da87770b8c1ae867b0e6a18041d2c54f13f90c9600791590caa205c3d99377136109d63069033081e14fc31d866b281212ba104c73d0a4a3652102d3c3035e19bc454400f9452003c171835d0caa08144018f1b0f750816a1f89ec801f003c171820506e619ec1048afd183235f440c90170b6a2be2104c205041209d433d8d7d154a205a13ac67b1afa205436e82e30caa09d433d8d7d1032405c7ad4275894a162c30393911f120cbc79f852f28910826171820503870dcc1a8400f85c608141b9800f06760d1c19283491686162c3038f88801f161420e867b05c60d7432a82091296251c4a6894915fa303c3018d7d081e206483287330f0e405c3a58c1d0b16181c349854f1f324e5c7c48bf3155248140fa820d01621fe488985f11e4649cc1e981c304ea101c20483c701ce003c22c878b27c20ebc244420985c619ec42a8851133235f440c8815202e1b747ad90db0c0e14bc9cb8f16840b0e9410482050676195451485ed2705081610283a58d920dec1714205840a08261418a290cf60b8c1ae865513b6183414d947b0412288c1d2897e84134e1c59f8a5d0b123e2a102c6c905c60dec33d8655040a28a49c389da840b26c414182e30b221b241ae8205041212cc29783ba9fff17b48a243bb8b2219ec1dd44b3881e40140ce942128c10826292840f0c1a1644364867b05c60d7432a8209181e17b47ff8647096645127ffc40f28424eb2104c40f0b2219ec171835d094a153ca4386cf1032205480b86dd041212cc84890db0eca30740fa85d7251e1692259c2e306ba19ec367881920ca205c35686551ffe2efc14d87650ba612ca7ffc67b0caa17b44ed829b096508262c586930b5604047c942058c1a164433d82e306ba18ec31e8f890412081479f852f077746c436742058c1a0a0c10281610026006c31083ff0775081631d860d0b2216ac7c4942102c2081407982cf1ffb07b40d94c6f89ee431a1eac69307a9251600d8944988b1e843f38c45024e31ba7fcc0fb02593f167e283189fab0d0488b8fc5a0221af2259c58509653046a3785cf0baa509435a4c0f85c60d746078c109d5f205c67887e8982346146084ea78f4216143f34cdba30a303e3d1943c8bb31aac32a82f3067e48849c788090bb24fb215ec74305791e9619f87a4949b47cc712926907351c3e08f84d9816238940938d9285cf00f401b940d0e1d0b8e4e382e309b20d2417385510aa6303c5268aa50e620d444bf89fd144a07dc1b586051ff1303e17382e3040e3f543228641067214aca0d4aa58f4622aa526d02105cd251603281169157461450b44d985c60b9c8c1894505c649e4173915d0b62408429285532222074445580a3072a0bc450b8a2513fa047c26c494585c643c417348ab9df6389c1748eae85cf0b9c51548a9853e48ba173c8a905c60b9c34b834b24f244c43618f651ffa18fc0db820d040e0ccc95a835106da3b7c7478ddb057629749d2821324fa3ada454c2e324760b9a1dcc3b908850eee1828303205601fc24c86208653161488790da85cf0b8c5158aa51152) (ReplayFast.packedGroup 6 0x15244004b418a822d0429988011153152425982cd115228825a0c5410a5e3abc25986550cf61a5c14d86af1682003c28a84ff19e20f4c50f4b418a920b348ac8a3e915313dc25184b30caa19ec14d86af023e46143d087e719e243ec63a4541896622a42518b41135e150445484a30966195433d8fd5001e2a8489d90db1f612d062a088a90c62195435782f3067e4fba2a0c8a9094612cc50f85410d2e12cc7ea8515001e13fc78788a919ea19ec29f84a30caa26bc1798edb0d3a4a6c3fa8ddf1e5e12dc78092411eca0cec1be8a8520422d044cb4cf5896622a42518cf49153195433d829b11523f5400790830b9e2a8435a50838caa1abc3f387f51f793ec650c81af12f922a6259869711523ec47eac5490a813ec6007851509fe33c2454c6550cf60a6c35787e70fea22a48414cf5a2b2287a454c29b0d5e502c4544ba583d20e6a454c4b3143e12cc357829b0caa19ec3f488a90ebe26bc1b0924312fa0d5c7ef48a986aa3f7a2a0c4b3059a3f5432a82cd0cf6150488788a924da40ec4fb48a9859a28fc88784b30d2e22a46788cf50a7a1452454d15909661954166867b05361abc4544541859a19ec14d86af1f62150432a832914662e942c385b5147115062a082cd147d150688784b30d2e150428a853f1e1d15068ac84b30caa0b3433d829b0d5e150467a88a98fce1fd4454510f89ee3ec27eac4a314413ec625982cd144112ce2a884b296872a8486d44b39f620b342598a3f0a662d0a259cfb1059a3f5451f89bb067e12ca7eacfb10caa0b3451f910f035e26246b9c5f51fa906be146835321d206bc9158d851abe080c6b993aaa21f3ec41668a3f0cf628cc86d88090f661514841cfbd001d3ffe1d88d7c9f6f12e46ee4fb18caa0b3433d86970622151400784ff22b20d844dd82f30d3a3ec43fa945513113ec61ab8fb09d5f0d548f747dd880a1f726bec47d04dd33763d98fbc954b10143c14aa1a1423ef2542c29b21051ffe27c8bfc8f17182c23c42cd859a407a31bca850a622a6a250c601278d0b3640b87b3059a1e2c31b867b1f7a284a166c78b059a337432883630cf612848a285cd271a1cd4325c4ff28c6205a250ccdd0a664e32166ccdd067e194455083630cf60b3429784a10c961ffc2e685f30eca1cd455188190b6a264480b910e8fff14bc8a247658be617b44f7464b935217cc8a244a1859a2a8432584a1051a0eea250c3630cf61944166852f228a17342f6864b154a1e2c55086c906220a343b28a0d09fe1a7417884a08ecb0a3434b87fe8c970b341b1867b0ca214bc5528cdd067e1e2c7db89ac89430dec8a89166859b19443c583630cf60b342f9853522890b36328878b06c619ec16689e909fe14cc5528698859b3abc550867b081e0a342508589245607d43b2864b0c860b32250c78b081e3abc3288aa106c619ec34b829b0d5e44c47ff81fb1afa1d9440b84a10fd230442c2853314193ffe4ca899b0a663ffa898c28d0fff07f411981ad051a1ffc11b510f8e9627c2873d24b08853abe66e833f0ca21e2c1b1867b053626a420789ad0a66304425087650ba64512661c7b50ac52a963fa87f30dba3c6c8da44138c16104a3ffc60d1fde0ffc06f85cb0b161ffa43ec5f327e91e962c285ef12991e2e43e863715420d8c33d83110f4a1e2c6018cdd154a0cfc54a8b31051a443ca3f88190b6a2bac80b93428f173abc31b8aa106c619ec66191310bc617e4303860d0e6a206480b8c0919ba0cfc9c6878b13593abe20e86371542284c66e833f271a26b40d78b3290fb21f431b8aa106221e947578a0d21ce44c450550e78ca616141b1867b05361abc2fc86070c1a1cd440c8817102a405c3f486dd094230242f690db0a5e439c4ca4c0998121d2c57651318c6e455c66e938d226227a28abca9b17a644c624b93aa90fb18dc55083110f4a21f2887c7351fb235f43008c0115d62f942c59440a1cf07ec4a684030ec921f67578a0d141617bc32985850c6e2a841b1867b0d5e21f466e938d051a3eec4fc8601080a1cd440c90650f8625340fa939b132921f62f7841d15360a345998fbb033e2f9c300887d0e693abe31b8aa106221e94661caa50c6e284a552c34119b92536357860303f61f0a31bc63715421b2434b83110d863ec48ac864f129a2964661901e929b2a84361864f22b20d8c33d829b221e49343d99377135918de8c1880109fe3abc32a8aa106c61b2433d869706221b148ac852f129a18dc7d891ab21ce0bcc552869ca1cf153c52d4fb18d8618ec9b0913122ae453c1bd4637862219ec1b18aa123062004362852f129a456427f8eaf0caa4d847b2829b042246ac9208637067a153c4d746378c6e3bb4772919f096e375a4a6c4ff0caa1b247d891b1102e06043d990e712993abe40084ff0caa19ec34b829b0d5e133425185151d5e407a8d8c60122cd330e6618816a3572a84361864f06c619ec8d5869d05e626aa8d5c7f51e5e26ac9218978a3072a847ef51778b6a3dda8abc28d0bd2178420d823723824eaa89fc30520a1443e19e89ac96670a3411d8d850466470c9d54aa1a21e2ccc19d8cdd1542261c1a989b8a22f195c9bb510f867643c69b5901b103a407a863c1fd0c1a0a041345091892e3fba66ec67b0ca20e92599c65719b92a8619d8aa106ae0d5484886530cae2ccc52c81f924a2)) (q (ReplayFast.packedGroup 6 0x4f1c8898bd304e622a2250c66d127a24ec31e90d727864e1c0d44097929a2a9c55085ed074219d43279119068e025c86b820106ba1b3c40c906509422bac453828d271608dc162924f035a061c24d930289432a845538675012e435c1ae86cf102a1b7484b93c302b60d1c1d084a126a2151c28186b313f1140e0c082c48943084418882ab083a14e41a287670f61025e4bd91190a5e2a9c55083a10cea161431e84a1081e3cfc1a886030d96206480b8a0b109221344e1874b012e283c303900e89430c444c786750d5a180c0fb86cb1032282c4f48547094227e21d0c3a10ff22e245de91190a060dc41a845038a6a2a9c33a86cf1032405c1a391190a5e0c44337864f0c76263c424884d13d2270c78b874b02b6283c30393911f120b8c0fa850313f12ef63fc8b5897130e843fc894d16b319b4509494d954e19d4550864f0bda45141b8836f22322afa3fcc3a1154e19d4550864f129a1fe42f6914506e22b9e88c83508ff31fe4568494d8ff214cc56847f9954e19d4325916c87432a9c550866d074245b416688150dba1fe45b889e28ff32a9c1d085cd859a275a281d16d10361c4c40b87b306de19d405887f90d6605fc2ae910287432a9c55085cd102a1b745738b5921fe425c1d089d716c218ec4ca942127190e862e688150dba2a9c5ac90ff15ce205c3d98819154217b48328aa70cea1614155864f0d361a649ca85930286140c0ee89d7129a0bec1d0908f0ea52d66573866d16f52b9e2e688150dba2a845b88ad18cda273a2e6caa70cea1b2c36785cd06d22a9c5688b5319ba202490c4ad18cda2d6a553d3ed15422b9c55385ed0cd2193c9c189cc95870da43174aa7977a2a9c9f68aa10bda2b9c9ef921910063c6c5c4866915a2407c8b48ac295a32a9c9f68aa10bda2b9c90c88031e3619a45ac8ad0977b2e2433489e127da0d045538aa10bda4f7c90c880b20ca0cec334863b050626148a7939923e12e263348a1127da2a9c5738aa10bda19a490c88031e364464a07835096e317b490c4afb8efe3ffa573d40927612a9e3348aa7281228f2553d3ed0cd2193ca0d8f8d27aa2b9c5538b890d022bec88c8bbd074b0d041d24afb8cd2506c7c693d515f62b9ea1e90ab0cd24ed48488ae70c061cd43408b70a76b4244573836d16e142ae84884970cde18ec3058c730d6e0a4c85583ef276a5032a1ed43d235619a42a29135170150f61ae853b092e18f498f840f088619bc04b93cd265d025e29d8497263e025c2078447219649f42f188a8a7ab3e349ea84970cd20a341a993ab1f72178430391d1285714ec22153d58cd23e34a0d863b28422bee57d8fe117113e369ef8aa127da19a47c6880b27aa436aa12c5710a590b1633786690c7a18ec31c828d279e0e6c1628303060a3ee46c2905109364fc42e54f8da84a193c55090651f19509633489f2a7ab4f54508542386a6493e146924f1f71506e3348a27102a1b7455093ed21b620649ef91830a5e41942f686690c9e27cc207849721cd2d667f08b58a81f3f844e6462f8da21b3c2eb862ea81315243348a270cd2284433489cd0aa2502455085850cd2193c9f78a1ca81318e493a866913c144c6146835322611f761d885ef0a621f729fcc81922d13ee66c286208d9b1ab430084050f861d8440c86cc8fbb11f43ee4f598d5a0a6c7ac8fb8a7eb13d460953ef894613d4882c6af0536047c34391049beb047c6fa53ed8cda19a451d53df8cd228429eac53713e54ec63348a3ca6f314dc8b790610d792a86550866f0cd228ba98ec68107492a86550866f1419136608f84f909b14c363068f88a61718e47b54aa1a61a4de49858801154248642e6867526392a869bc867526162a84400530b8cde4de42a2930aa75b3d449cdd417102d3f3e222854283530cbc807828b03523f3a9cbc5711e2d4e1e29d93971e7d16a602380450b514de69bc866f146515962b28563027e033c3775379a6f2003c33789c8a6f319bc4ee863924e94dde1a38332a14342848c150f386ea0d1c87953438c2a1b6298fc53b1e7d4c7632586caa61b19bc3368a30a617286445589c88f3711f4202879aa5fb1994838528f82da3652933c3f307b5494e1468236a49b0ffc98e50839eaa420a925c6750d9548f614b86630fcd48c60f18199049a072222dc78708b51c7e0ea871ea45f08bc7c0522d82560494346920ea457199436051ef9d82370425f8eb8a393053408951c38e0604328e0c40b091a110a15ec2bd101146f69ca906121b546d630681fd1f330a047cc8236a36303a48fd4aa386a62a8a8d5c67f28ad0b9e84382e6a29b197c8a645a98cfa16a28c1c65b287d45be32f8f8ca2af17c48b74197832e4c3286ec65721b9454601992fca0ff17c48b781a520fd09be1d88fef08f609bc3bf8f8c9a6b152469a513f8bde3ffa89ec29b227a2a12898c39b0c420c0c89f4d358c123dac1bb82831fde1a3ca4583ff1a69443e37187a88ec7441c80e8762a1070ff424f4b41804e083a225c1fb2479103624b84470896103499748a9892e18822a0c1fb27a62a1225ac531135112ce4d4853713710f4e50f853713d5003e25986550cf61a5c14d86af1152003c28a84ff19e20f4c454800f09fe1a5c259851519e215045a086550cf60a6c35789af05e61a7476d87f50fce12d4a154fd5867a2aba7d8c53319eb) (ReplayFast.packedGroup 6 0x188e39a862312412dd61a0936a875316cc1d49384848f0d7c54281c520da091a5b5c09700b607240f282d096c70a94105833896c338440b48d7a96b317f47e04b518cfa4222553c119256a4652552c6091fe12a8615a8d32840b0d34102466d8bda468a0d4c34d035119a61ab86c489b30da439a4409a6be10249b19092880f025c01d803905a906a604b829f286206a204bc669080e025c2a48aa709b22004550866d154a4d72334caa1154e13642038669154a2d44400466996a219a2526cdd309823b82334c4070cd2133428a8407154e136427b84cd0cda293473291f3139d29362268aa709b2101c27b84cd012e18e47b58a4d0162364c39e8127284d2c262fe885c954b2dc4a0b88088fbb16143ee4407954a101a57dc60501624d22203caa1080e136404b8aa70a92271433d8b091001101e3368aa709b2101c38f4ae19aea382c0b48e50954b154404b471f8e3e2e0a526c4d9012e2a9c33686391ed62b1400790f315a51c7e0078bb68e1f011438f44d9949a13645538b5916c62d845a886ab012e2a84334863b0c7218247b58b6b157e15440fd8605016214545ba8aa509f21c3c6c990d91f11293626c840716a5136620389d70c9e2a8404b8b5916c22d8c5538afb16a217b433484d915c207ec9c7855106760d0428a8be3151213e408f828d1499136657d89950cd22d4404b8b6116c62a9c57d85510a2a13645044b6396a2282a5b0c553012d2d462a480969687404484b4aa58b0a17bc5528d1495f74c2c04b41a983524f0a203d0f3012f025c2038a14951b0fd41ec494d881e4eac3108a8d08891fce2f7916f0a622bea350c6af28a5101e5508b6315d62a845b185ed080e025c553864f16c22f7c33b8b4310021a843df87f3100625325a1c677161314cc5a146a18f3e025c2038b6117be1a842a28bd88d431fdc2a38bcc8c5b45bc83287fb09fe14c47de862d20b112860ca820e880f025c3368a3f154e2c241d68963058a200455084a10bd2193c2f684070a66486440686e10d4211ec2b14b09954e2a843278b0910022d8c2f691af24312c2625085e90bc6025c5538aa10cda193c24b85450a76111c5848c1511523cac11287fb155e41949f04b098a8a025c5538aa10c9e2e6a350c44316f61112263d3c904520b8a250c4a10c7631cc04b8aa7154219b43278f890bf2181c3068b511002101c6148b891611101e16288010bda4864299880b101241943cc87b3272a3ef4350819f0c5a0bc420384c696a3025c5538aa10cda193c2a28963075a2d445cdc5ed0b2641943fd8f2b14412d465fd8b511851128631d8c73012e2a9c33684a117f63e242fc86070c1a30a45848b89184215145a8cb5118292e2604b866d154e19dc7de87fb202e1d2c5ca44a18942193c55085ed0676425c40590650b260eb44b1c4970acb103ca1544a1954217b4327833b212e202c8328593075e4e54019880d0dc220243d9863b012e2a9c1558801058a14cc7de86a10cee19ec2508f890c0e258c2b24b7b8bc6022c053935896cf089493e41a98352435a26ac67909a92d8e04b866d147d2d8604b8b6117aa2a9c5bd8ba1001e2da25b0caa716c633d45b1854917a11c3e8348bc7179e0ddc5b0870f15b12d8e4f48b67154e2a845b88809282e2a9c5bd85511736003c5b14b6796f62a9c3368bd3173e003c5b34b7b8cda2dec31c809717c2183c92c8be096f72dec04b8b89154e3ec44f44b89a8022f525bdc09713ee0dd44f48aa71542183c8e790db1012505c4f54aeba306202c832916e863b0ec48c190bf06392b4678d8fe08f632eb41668b76894307749ca43a18a6227d2162c4ff1001025e2508aa70742025c40087b10cda0b145bd8aeb15a12dee88c87b10cda268404b8aa7074220043d886750c061b2c40c9065102e2a9c550866d282e45bc2a28bd695d72a9c1d0809715d62002162c3470cd24f0c10082c5051a06249c58237011202a424b88a90bc2181c8e8857108852d4627b84a310b92bae29d8aea89431ec4250866d154e0e8404b88010cea151c2a28ba9176e4e6c8cd4aeb954e0e8404b8801092e2a842f887b10cea19b4327863b0a8e103c7f68c1d0d96206483290e695a329b42a28c6e929b4ffc86d47b18f622a8455386750d9e193c04b85ed228a206483288170f664ffa3d8c097154e19d425083a11002253440b86cb0c02180c1b785470f61253604b8aa7074220042a2836f282e27123d8cb5122322af2250c4a1154e19d455083690f62450c84b47b18f622a9a453c13f030a3fd417d47b1859a2b42250caa70cda1284337c2cd139d14e620287a489430da455386750d9e206483280970c9e2a842f6833b0742200425094230aee0b12250caa70cea025c3278aa10bda451429b852f06820e8440083110cde25dc8b98497081e4cbc2214097954e025c16689c2812f025c25083a1175a1ec419d853914ea2a9c55085ed0cea193c14682c51f762e8c8cd881920ca15dc92747b1954217b432787b08ff30d044eb4539812e14e44eb47b1a7062d4a29ccaa709422a8433a8341212e200c78d850386d21b3a250c66d154e025c5d882cd16f5025e04b866d154e19d488c8aed22d6206480b8b7b18120d1c1d08c030a06181c25045038cda44645768a9b03ee2a842c28aa70cea0dc48b58819202e2dec60487330c061ab4303854717ce))) (q (q (ReplayFast.packedGroup 6 0x162489f8a32828b162c2c78b4481a730940698cc92572051432485e7066e24ac65d86eb05e619042c5858f0c7642540e88b070d5232848fa8c528dd724ac3758649212a2ada375c6491976162c31d82d105a63ddc61041459256192431d8bc518ce051496582d2828b05145e28c67156e0a0c65786eb019a030c0648c87187e30c48c8854f23991bae4958cbb028a2adc5e28c67050632bc0ef8b4d0b122d242f6865916421bac39c943704ed1bae4958cbb156e0a0c65781df2596315c09d88d711a61d5438086eb06020f8434b800f16f6043403c80e702492f164958cbb0b16163c1708ca1168b079c0e641459256162c2c782ab028a32840e681d104c63ddc03c8c3f18aa4b24633816f022631e20a2c92b19760aac2c4858f05c2319c5a2812500f205140da8c50968b0aac4958cbb01e24aa462840d381a6309432492b91346425445bc9bb147e0cfc4f24583a0b62f147ea8b4c81a7309449586490c760b4445b864901a6279484a89a281a7034c2c1863b0d8628fa2c1c3411311034e2c5863b125619241688f770bbe191c2f385830b124b8c0d6828d046e4b3419b89a304d62d1404380d3016a279451f8a33142a19642a7931f14424fbc51548b78b163ddc2ef85e70b12163c0338049116e06cc13e826a98434b2c6104c5385c2319a612c23d0b1630940e28a38984b162c2c78c1e9843319c1708ca0983f07446554c1b99563ffc66f4b458bbe179c7cc4b058bbe179c1c4837d04d12abe2c5858f25052aae50a8a3f0a6628aa546cc89189d293e32f908e92cb314c65b494398ba4adc63e492b999a1a9c31d8a4f0c3e24ac186829321ce328a495c6410bbe1794323858b00960124027896508f213c4495900b1285293e66685c7149e1a9c2c5858f03e607342ef86211f762a345558aaf0b16012c4808965116e4aac0e289431952318c2678ca4955f33342e38a4f0bbe188424e886b1ec52aae52785df199a188424e858b0b1e07cc0e685e70c7636e4134830d06fa328a527cb0506ba16245578c1b149e33342f3830707060df41b992a9168a2f04119913f15552c162ef8a4f0bce162c2c781f3039a09a45578b8b0b12306c66682f10c9218ec183838904fa2d14361833115560a5c3308c2120b641fa557ca4f199a1a9c2c5858f03e607342ef85e70c760c34557838306fa0e146dc826b0d864a7406c9214955f162c2c781f3039a177c2f38aad850609a2527cccd0b16163c0f981cd155a0c1c18692a9183e2abc1ff8c25149e40f466f4a4f8b122c1445a8a4f193540f630f8fff847e32e2651c6c3242930962c5858f03e607346554c1f8c9216242c58c1f18362bfc5c58b45038a328c648835f034a2f048b08aaa955b333417885e70b1218ec183838306fa4aa43618233155a309460d8b8b168a308455582970cc20d0c83f4c25999a0c1c9548385061a1a9c2c5858f03e607342c48c25253a32ac64d83ff038a2c1445a8a4e984b16245c78ccd0bce0c1c1c1837d25522c541198c9b034a29ba556c5890b1630945a58fff15593d9e0f986410c7640f485f4aaf999a0c1c95486a70bce19242c4863b253a0e2c1c786c3066208cc66b8aaf1935293e55b88b7034a3d9c9508a4e999b162c2c481f31fea172c03d90e7061e456420083f507c242ac2c781cd0bbe179c32493ab0c423ff41c78383253a0cc46669173931245cc4f24ccda58a321c6688ccf192a32846668141019e01140ea805f090e1e4c2288489187e4c146655173868228fa8a1c72d044144fe8ab9459248544f67d28f78a2371004881462d8cbe18b2886c1f31fe9440e0f88b7a992f16242c7900e985b32646168429192d439e2ef83890c412abe82d8aaf1699416e873905aa1e7179c1468232a1cf0d0c1a08b20a15716242c581f3215542fe2ef8620999730c46658429199d42ae1fd85caa11f17b49bc4c5fa54e317261ccc5f187205a463b4c9388022dea617ccad1926085461741cb8b16163c1488283039541b6320863b0d5141ae1a9839aa063077c066827a996316242c7803b03d240c40d94c27868641aa144c5e7046a0a041448e96955f309c0d28aae98a7314c25f8cb0a05f326c65c8215186940b664d8cc7056e3172546c58b0b1a2a32808c5890b1e08ac807c1e903653ffe0d28c9a9ff7001c9b84e87856a0adc7434ff19fe2289a7fac3ff16f53fc64008c049fa30ff4828851e9f830ff48174fb19002289a7c6ce671e1e15847864f2186864a7a775c55f0aba3c2a771c2c50d391fb63f687850fed3b8603280690a2d3986305804f0092102c7fd4df58c02492a6eac60f0d1e4fc26e9c1691cba11447304d9b80520f5a6b7c34b1fbd34563a589de99eb09f411a44ab9f92025c32684ab24ca00b2637c2511aad30a61b4916b1e623db2359c3710d65307614f9376982b14c489f4c09a0064e9c1254bfb853637d25f1c14922f12f867718dd5097e3baa284d0490a11091e2ff824697bf0d040fc836717b3180c3114bd78bf607e42fb8f2097ab17d4a444bd186c64fca5e6c36122192ef605990a322352e861f883da97370ddc81646298c52424a177c11f05dd2d663418b589713025c2f2841b1add2e0e342913c8c6716142f68fd1212d18c606090548c4b18c4312862b0c66366a5bdc58b0b12172a568cff50309248656888028c47248431186292389) (ReplayFast.packedGroup 6 0x87a62cc65f20b1312e8508f2a98870ec47944c3d8cd6167a613c1fd25a92d369a5845120850b2e8cf809705951d3e7d88a0a8e3b1c743a789e5169a278433a86cf06de26f238ec71d13b61d3c4f28b4d13c219d440b87b31f7a275a5a6c5b9169a277a5e7c9d716e227725c2c22521a92d363a789e50e3a276c332866713c6275c4ee90090dbe2dc23d3c68113791d3e38e89db012e269c327863920d226f41ae82970aa22764343811f0e9e2784332866713c6275c4ee86ab09463a9c7eb474f823e1a1c14b82f305da1d3c3d3918513ad1c7638e8a6f8a92279238ec64f0e3a278433289e313ae199c4ee854513b2151c4ea85b913be0f3433f905d14de3fbc8b5898e94df17b423d849713a64fa41d88b848e3b1c744eb49658f6e40ea38ec54513b222ac4de41c78e3a071c2bb871d017a2f144b2871d1fd243d46bf49658e3a071c2bb80bd15e1071e38e81c7017a2d34537896517260eb498b856515e12d3605e8b93075a1794323844323b214b2537c71d038e02f42f2864714de464c8ec92e3284a150a537cb93075a159438e80bd03161c7403d8155184d25961c792cf187a031465a41ab88c606aa0e3cc350192071c5e78b4d031e29bc6218cb318ca032465b84cf00a6320c05e80a701922e4c1d689651411310e30f8b4c831f1904323818f09e12d365a68c34979f071c05e8bc50e3b014c64741c7986a032402981c7169a15fc38e4b4d819633ba0e3cc350196190432381c709e2152c0d58cee838f30d40e380c900a615dc38ec61f1905071e0e38c350196014c5c983ad0bca11146458c6d19ca33ac267857119d62e4c676842d09722f3a0e3c58b0b1a4cb20c7c3f12555029e0a6818a80ab053497f405380a6402c30f92c280a7402c06780bd1896310c0538049010e24ac6678ca700a6015463d903d02ce336202ac58f0b12469c64c928d18b246a41088f8080a7033c625858f201616248d38c99188624ac653818f009200dc0438fc901ce029c0298055017a1c743908703169a31b40e3905b05c233641c18cc0969b333c01b8b4d18b20aec084505b80aa02f417481c69897030462590e5010e179432392c70a5906ae2c5858d035540f612c80b2879f0e7c1e7500b819a32e27ffc55f19dd3fee82086ff1ff6027a7eac0c726123e668bf93209f2b0f947fb410f821e1bfc98c4c278c8218ec61348d381ae234a74bc0eb23f535fe8368b7a99eb282450783cd13f12d360258b4c99c70fb424290350a0909de0c28d7f04ed333602383e720a931c60a0813318e1329602380451949331609f8cc49887033c6214cc9938a0b344ec43c3883a0f0a5c9cb9319c532ee4db8ca9934a0b344d34ca3907a218c1668836991331544194c538dee0272628c131236130fe1f38f9498770d0435e4c37962e2cb41a08a56984f1aa4612c5df22061882610c14722f1307e0718bc582aa062a5d0c0db03152e4e2c4858d265d2e3e32086470096013c2784b85880a491a5bec3fd25a12dce21f854296d30ff428e4b4d81e23f225a4d3d91ef12d161838112962b10fc91a4b07804247f2556c63b0d8129be2c5858d174124ae0f182551d2d240604280c9013923ee2c4858f1ffa0d4c95448d384b2428a409c6490c76404416991be814f021c05341e783ce3fd2375cbc502c6059461b40d39256331c37580d305ba162c2c78c1f01a60d742ef85e7028a2ab2375c589171e1bac9718a6f0be2204c139863b0d86456419d834b168a2c545ae915703f241d2375c8130dd623ec58a834711a62d7247fc6410c761aa40a890a491a7034c4698365158d23ee4698ac710262e541468a6f03ee1bac19d82730b122e3c0d2821f0e521dcc9ca48d38506204e069835d0b16163c40981d118362b1a409c0d306ba2c1a069c58901a62e3c46988fb11fe204c9718355069629bc58a913f16b9204e06988d311f623fc19d892b0c8218ec354858b172223f44808589171e177c5ca85ed0cb218842e4881317162d345b48b490f9a1b745be85330d792d362c48b8f172a19642f6937916f92d26480848d09322dcc90a87f70a1e2e1247fc6410c7624ac35489010d860e6c0aa85df0c42038c90a48fb91a616240698b8f1256177c2f386490c7623ec3618b950c423fd40f6823305a229bc6138b1491f7337c1c080d31726234c2ef8621028a3fd40e981ed16920cec2c48b8f0ca623ec47f892b1972331c64d8cab191e33cc066813f168a2e542f69097101641942c983eb22a206947d04b458b122d145c74b498676162c0698b910cee16245c7865309e6326c34c87f50dba425c5ca8b45a5c60d5453781a51629234e06988d30dd718ec3618b950b1224ac324858f19ae0a341488a6f03660d0c1688b1481a7034c37588d386fe337a375c5e70bbe234c5a688d3160e034c4698b45184a0dcc61d8c210bce177c4698db90dd6034c49586490b1218ec1ad82d51692279451989890cb235cc29790049877034c5a28c3a984b309461dc353137530962c4858f1ff930863758a3e978b31840b78c3a969b05141354b4591a62d345a2837313c92d3658388d2969300e42c7858d011e03cc0164b458556179c2ef88d30dd6034c188835b2552051467a826b262e51ac8e64b078bbe179c0a28268956f0a6c46bc1f91f89234e61289a28dd7034c1aa80d3069626ec971898913ca)) (q (ReplayFast.packedGroup 6 0x242444b860310220b9c2f990c30d022392484c65d1185225e008882890230afc44b42e7857e2044450891911020b9c44bc011006e00ec4528367211a241a173c01105ce17b445289310b6a24d47ec8819202e1d2c47242e7918600dc01d865d1212225c40a86dd0d6a424c297833b26ce0b9a484c6b10cea018449c48a1902200ec01e8a9f0fa3004448e88a106760d4c485827110de1f44451c1fb17b1228601c80370076357c1678875060e2422408c2bf10222282311c3410c45204604b8011114a167c4988659123a204448348a1857e228400888c31d3a200c78d8fe11149228615f88e4913b194432e88ca857f0afc41a4897802200dc01e918b0e6a2284300940d114521062da874b12b50afe00886810d5a210448d88b1059a227400888b10cb601b401b803b007a01bc846886f123a0c3c44b8e9d06860bcc40482bf2229247601c803b012e0d1c7a14841923621047f088150dba460c40d86e1006e00f448e88bd1196103c4b1844505ce3ec4162847b0a5e158a48ed1830cb600e401d8097121217d41d2913b235a4864297833b1f62421c7a1890290833f8440a8f2f06da1a048b2884112371ac40304841902a1b7474e803700762104487908d1119210640a86dd2306205c3d9865b007a0bcc34e82c512c62102484c097007200dc01d8909059a242c7a18d5f10ed242e1a9834710ed242601b803b111a23761a98d5e84d30a5c486401180221ac4030826890f30ec429b88dc8f13447c45c46e580da01ac0378071253d04a67a78f1b15850046433801124f609a2008c83b106a09a409487890022495c4484011909221e432f85850dca00443408039007607e448588cf067a06947ac8909096e36ba485d25704d121e6134925709611e26008836304d20cec43c936b203620743c484b1187a16e47ec894e8f130cec008936b0ec241941348061109209a43c48ccf22ae45bc45e4879802204a442482691122246c2dc88890bf6242c3df916f10f11b96134803900761b9248dc891187a221a485c01106c61a0491349099122233c9b594591e5104a60948866874b1a041d248e186c60d0455b48dda24241847944789807200ec49244b18b82255216dc04318a10af632c904484d3004448d88610ca2242416d826911ca0b34483911911863a741a181a505e60a5c15e426985b6246c484801110c209a425888d9288a200c78d8aeb11ba00dc01e940d1bea2382258c26905b6242448d911911723a74405906522ad09a60088861059a09a488c883a84d3246c43080110cea0b6c2c286ad121212c416688bb040e18341b9828304d205147c48aeb117912c674e834305e60a5ca0a42db9212004448d88610ca219d4356806d007a01bc3c488090f66242c18782db126223b446382f306861a7415fc74305e60a5c25882bf097e32f216dc78910121ecc48d88610ca2004433a869b05b6247417985b511dd247648582db0b6a2322485c861007600f488c8a9f126223b4007890a8f13246c48485f510c2194401d803d12750b6e48d89090bea004443086510cea1ab401c803b0b0e247440c8817102a405c3d986dd1d3a1ad4849833b0f121a6c34c82f1059e22e446182db290524ee74e9093068224ec54f891b10c2194448485f5212601b4035806f00e23c8249dc8c72232242a48ed0090021242648e89091049247648e907b10ed24760088861059a41ec43a491b90ce246c65b812910f3333c43c491b9236259c6138cb7123a24ec0368037007601bc6368911040e0c3c4b5860d050630bc7c44c6d862231b248dcc3d196e00dc01e8cd91236103c29f844899b321846728ced1afe33643ae915911793366036803b00e2147c162915919b23a526bfd159118533b64248ce51afe0694155886100da01bc1878cec9aff1d744204ced80da00e401d80710a3e0b146da8e85056a39ea672c86100220d2c41d82cd106933660d288c300da00dc038851f058a0a0c69482151d81333e29f8037007a33062078448996f219c6678861025232dc1d8806d007200ec01e806f198221d4007887722320d2c187887105e6371c73b82bb1d8d330641a9159196e003c1d8806d00de0c3c6608cb51175330601d803d05e63302667c867187a215a660c1a51ced32de49c88e500220b344838cb586963d2c84a4c27984e0042659cdf50dbe43fa613c8f7059a44644884941834a46f2497cf271e7237d2496c601211124961aa86e4921b161482549098692309a482ce430576393a008c0111ede21aa094c357184d0046008893f002204a44838549125e01b4038851f11ca0d844829029125924160368013024a239449c84f9023e0ddc7094129825224142a48a26920b20ec0078834825301b400b80710ab2147c0948553121213341eb8905001e238448690b511dd243627f8924920b01c400b84cd07ae13fc482837720422434492c3cd1e0d2426492902912112496007855111cd04a6479806d00d6004c00b806f00e20ddc7b590210d223dcc4ad83db0252250427a8553124a0f347558e1d05d23bd263dc3cd1f6531b647b800f122118564858c3d12210de64768c3d11ed0046008886a84e317b42fa8886802301bc30a8379040e00540088271204207324b5c8f7119e0bcc4b3401180d600442a980b4927f23f449f896b001e245a46bc5f511ad31962c287d70e4e) (q (ReplayFast.packedGroup 6 0x24021acc0111ec50b2e6fb80b9016a024430685ea857f004492642b1873e0f8c1da425d87d200d4067813f0dd1087e23380b48437011c28084f50ef101c62d1878508a901be008826703e64342035c6510cba201201ec151059500ee13e915302ee3e3c6c24039847608dc0ca81b4806f00446bb40158022012c82f4013806a10a41f490ae8023086c15f801100260d6448b40138026004414a8407012e50c41be806f002a00f42c880712042172a008c06b007a19642f6801104ba0de401d889903f600dc1b28fc4806f086c01d88fd04ba00e4035833b068200dc43a403b843621ac12e806b00760d04158403b856200e419d8825006f004c04b94310c8a00dc01d821f07061b642f1823886f3097400a82bf00d6086c49f88490a66108c2a488e88563097401e806b212e200c7a782b110121ecc01c82f10cb24dd2158c015002222c454288f280730afc41d8013007600e41678353067601ac01e82b107aa0de2211c015001e21821eac013080e1914008821b06ba0d9483488b486f32d0c18c42718e96411c542425d857e20ea01ec2bf1076004c01b803b11ba0de40358013007600f41388a9f110e0d044768a852036203c12e801512a1097612e806a86f3004c008803d115a43a443782b100d60d0400888990eb601ac0089445114909c60358013007600f454f827086b30a6c47e42bf923a004a10fc01306a64f3a036c65d067e10c2035c2bf10cd01862f48444802f0d7c9bd40138026005615f80608027086c435801300de01c41ba9275204218e42cf85ca8027005437280130676086c036806f061e005c476837911e623f446c85b50d56154414c88e511de239c2c3940a802f0a5c03582f30cf6086c0368071127e005c2a4851f058a3b6a035c0111162243c4a88a85208e210200bc0111262241c45285b506be406449a401580260afc10f835b0c1216440088015002e01bc03893ab0b961a3c93984630aa20f5a009c2bf00c200dc01d8d5f057e00440368013002a01bc03588cb111a259c1a1889d03920c3c479829706b225440d281251bf90d6615f89670d5600444588039007a16d449c895b0d0a071439f8ea3096e36ea035c0370076357c036806f06b20c3c45c8871057e233c036806b00de01c4790806f002200540e4806d00263b3c75282e1024a38421acc06f00da0f5418780370076357c01c803d00e20d642a6851b084620d41798ec71b863b2c25f884888470afc433834310490d66037806d061e0d64037806d061e01c428f8ecf05e623941628eec87ab00dc01d8d5f0436225415f821b12da0d0c00888b500da01ac00a803b00de01c40e488fd061e0bcc7398e9b034a07144ac85b512c10afe8ac86e5057e01b401d806f05560f5421184b11d120adc1878ece89630f54155872c88470f5415582bf00da00e403784b11bad0f5615f925686b3108c1ea434f9d66345c10e8e70857f0d5415f424783f6091a15fc33b06ae087c8ae8c3d002220a442b882f107620942f881a51e263d3c5428834856300440fd81f910dd087e435821b857e219c10f834f112e0afc01c803722b20ac410d82151a36340c1a58359034a0adc30a8d1906ce0df468e4359912e180c3c488ba84370d3c10f82b122b2225c0fb80370076344c10d882f00763a241a58c3d112e180c42b883b06ce472c78942b1806e00ec735421f843e0d6419d82b124ae4564396c06d00de12c6211830f07a9108e01c803b05660ad46db43d5807200ec73f82bb1b950d6610f833b0562495c8ac8897069e07dc3018011002a232c46188b91fc20db440c8733202e09243a580b11192336c45f860707aa2312158c2bf10cd087e44b834f03ee0afc1ac821f056212c44aa85b508462572393c299238d108e15f89670cea233c30188f712d60db414b93a885630afc10f8359119e225c1a7803b034a0ac4738837f06e23a3a158c03b1d11087e1ac834f00da00e401d803d00e230f410f92570d8633547448dd71dca193c15881a511860ec425f88bd1dda1d7428f42b18d5a231c4a88931056e0ac433a84bf096e46ca10fc89706b230f415f834b043e231c30a8299238e19d433e89510b72253a10fc6ad112e180c1a781f706b20d2c01b803b007a17c4667821f105e06946328d1308463a4210fc89703ee180c45e8903043e0d9c8e5872686b3456444b834f03ee180c15f891d11ee4944488434f806e00ec1a78d5f10490d3e15f834f11220d64030896686b30afc01b803b06b2423448843598cea0cec44b82bf238e0a641a988ce869f0d5c1a7833b112e21c41a588770532471c33a867d111a16e4444434f8676225c3018359069e21dc0fd925110e918ce1d88f008bbb19947a24425867e10861b388a285cf0d0c2f98585034a0b9c79484212242202c39588110f851086210842d22861772173c3430be61efc3e487730fae1cb44048221084a448215fc2e70be60afc00887d11142242431985c1118624e44528881068619d430190c306da2392319c2bf002222943e8882511420afc31988c31d3a200c78d8fe111d918ce036806b00de01c479081f70c060b9c356806d00d601bc03890970c66202c832890b08463ca494f490ba12e200c78d8fe110161cac17381f70be608840d288b89023108c11047d18422204401e90e90fa1204601b803b10220cec6af4811857e) (ReplayFast.packedGroup 6 0x243c4de4911a4ae0d2c4de490f86de242e1ae908b24ae0d2c4f2835d211624261b089d0920f197419f931c92073a0476282b71b9924061b48f2491ff0a840d948fd8312061c46448f9893a126c1ac861f073123de8c88e1691eb1d4443748f387ea0f5c0128029017604b46a248ef83be4152463c419118d23960d983031749233632a8ee28d3b0bcc33d869c8a330d2c362915d142a14648ae834b1eca28ca28cc53f0a7a23348ae89f70bde49743328a3d058a14948cc898913a20694179867b0a3123368ac915d1375226e1a59360850b124c1428620911f0d7c0364865858e3a821d3c3fb074e0f02423c1ef03d608ea41fc2d10542072221ec0e925b50ef621e83bc907302348f64823805e03247fb476981aa4bba3a3c0cb2641185619f86148e8727741a08a308e534c8c21487688d771624333864c8ca70e4c2ebc1e905a1166691e88148b2f26144db924313c107860f093ea8a33194c914869e86ab0dd484542c186aa0cec01980310a320d241a382c1119a223c2cb88f5052e17044a985990cc241f22cbc33b0ba6165a160c823105a448432e88090582211a28cc83910b60d5428c835310ca0cec416865d0e8e1ca228cc355067614644324597805e00cc01a85c112a617c42cb90730441146641186bb0bae07e40fb889b1ede245433e85188d7717d4017803311ca1aea394c65d0e850d5619d8355069649ac42388390bba00bc019882d0cc60b04394883f104617dc0fc822091db1a2435448e99a0e34a42678d2491cf02240b042c1806600c416048e5a6fa088220bc11f082e3d822d1c3cd0bf619f47a88819202e168a446c36d11191dfe353839a8e8700cc018833f28c9166601980350cc21662265c77f1e510b063cc8743099618d416048e18192075c82b890091bb075c17088d9856a480a46acf050852348a008c01111fd23460088fc0919f00447b348cb80223f42464c011214912ae00884aa918f00445c448c580224e5a461c0112261104e00884128bab00442ea48c180224f9245fc011272522f600890509177004493848b98022498a253c011094d22d600888d48133004404c428780220a1a459c01112ad22be00888ae9163004478a48ad8022408a452c0112055228e0088f168823004420848a180223f2244ec0111f0500b6008802c80ff004403f489987020e1c1c292871e7620a4167864505420a8c894815503da171c2e08ffd11323e940b048998022018c06d93cd2449225e32c8f9c911b0714446489583ae077c6b148939a36085474448918cb23dfa446cb591f9646aa444c5850cc20a5c3f348878c8e190c31e928491034b94361487d9fc605d40b68df890ef04dc267845119c521d61b08bfa90e3178c4a6411381e6044a373c0470dcd21be1b5914690d7031c7fd48678bea2382173c6ab05cd01b614c806c8f87011c61f470f80661c3a3d8c8010f610ca632c83288863182c3e14095812a10c2430c5f51875215e0a3818a9093051c97f43a98bc20ea226cc60109b1210632a912c874314cc1d0483b86be2e0a002c131000920d607592da843f036410f43cf87c60f3a417c0d7207920a604b90ee904b025c86f42d1812e0b4216bc09705ad0b4e04b82d28ce3025c33846f9812e1be2408c28d06924e2a137c65f04dd201632f89468fb716ac7c943298d560ca23e8c28115f11f2633f90ba8f87102c9fe4789812e4e723c2c4cd23e51c9695187248ef3025c78847738d5621f23b8c66120fd1d6e32e93648e7f00d498741098a66433a009c011080207c481f400581d20422001c429000a1bd404f80030016004a089c14d022644640b0472d845a3e02373c0cf1f291b961a189ba8c2b1b7479782992442174c18c459f924240ea280c01128324012083c049009e041c20a878a877f389c6ca81691ccd0c860b28d4283071a4c9f8410790da041c0c1840f003e01a48d241bf80ca018c0c54183908621544228107003e01a420e83bf08fa060c20e92bd1a4e10b477f418380921852083c84506422154396850110aa167c02485570c2a0194031806700d24a7c421806500c6006c00c9403022e3de42528f3f02b611fc24084cd0b12013401f80490096207c42685b52842217c415867d01621acc6a18d6b1a6e060c0df81c5020e1b9a2cfc3210b3e215429a8049108a11f430ac6e51b19167e2cf86150aad1cb6299884c8c2b129430a46e5809e3c342288f088c2b006c00c81611e7e210a2cfc59f10860a7c42a83210b1214d42f985010aae025c90d88e30ce61a341b791450ca2249a280c32110aa14d40328063009e0124025847d1c4236340c58dd28643162442a8501012e3abc4948321053e167c48f847d080a4464459837101621b4c2ab86732435167e0318019280608147bc43218a023abc4948601003e244c1b488f9059a44d414d8969103220542db8f2f12be161c2ab84a50642056c79f891f279651e444943219eda0c8445981f91546224a278c04f009613c2280c501215a17044b444f1894a13c2280c5011182167c16289228b3f238c28fc6570cea497a280cdf5102e1ecc85688d1222e23e2278c68d09e112de0a0813f0d3912c633a92552335119e1b487da886300441058770884716e47bb440788ee11cc2f542d5812e0b521eac4e521f505260a48125025613bc90743b59eba11dc2174379842e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac2138d1e924324844938d2b084e3482493c42908563c0a490ceff1a4e10b4786491f9a5210a4780491d9ae2114475e490f83ba077c738400387d2000a1a7c34f112739ac449490b94021d2c4c9460f8aa627022edc29f0bb645644f145db853e183c4ed89bd0bb6279434086ab11160a8c14a89d70cb6151409689d90d9e047c251881718ea1fa2468d18313ad183e307829f137a176c4f2916d102a1b745e78aa312ea17d490c89d68c1f0a7c4de85db13ca263c30789dd0b6a220e3a689de8c1f0a7c4de85db13ca45b440a86dd1106436a2edc29f0bb615444ec45db853e154c4ea84cd0c1e26f444582a10c8a0a5436b8f6b131e116c4ef9369078e176a22dc1c5079a116a307c8d1131e0a7c4de888b0542242c30789df03a24422485c6450db10d7e4e7835f134123ce29989c29117222c4798369121123ce445836506ba2346322934286cb0d941b0898c91170a7c32289bd06d60dbc4c78f6b13c9220e29989d690ff20f41a088688c530d040fc85f50c520c6243dc889102921ce0a9883b81c60afa3f2c1fd0b1217aa311c1f90c451f162fa8bde8e9b44947f045db8162047c22d81bb11e616ca22dc0b10c0a400c604874d0bb6116a3cfc04911a1043609a80e9056a0432000c42707d2032c242878f0f1a1dac820800126291d1601892c08823035497884752621095e0c98257009a0fec2ce8f33188a104491c46d382aa145a350c4a3220919ce6a38e2902d23792332c4a30d0e449a31ac19b0399177608e874102c605a46a745a79ca23b6c2b08ed88b2b1674922455594d607ec92844f19dca452c77444cb982a0ec4265447d95a20c02225c65f0b29107e1839233059e00f4894436d86da2f045c5835f15fd0db620f8acd06da2d5220fc36706c62b02175c36b06ca0dc45ae426f95aa0dbc55c42478d020baa057c5b9015e49ac2ee925712161e7c3e282470cca456448e826f067629545938b0d16521d149b5426f8d12422c1be86a8815f091c3e2879f1216495c19d91590b72199420f80af08960df435486730d1211f42788b110bf609bc39a44f186764dac3b0901b20ca20748b78fd922b22cd2225c79f015e107c3e2890b24ae45642dc908b08fa26d419d844a88fb45644dd444b9fb209be8ac8819102a4194797916f26d62c3a057c41f25fa1e7c4859257067645642dc85dd10e6297c5288a5d0d0a112c178837d071209bc41d908b14ae2904531840508fa1834a4580af0da5112e2ee841f22b2091c52885b914be1a143e2890b0cca1aa43448a630bf61cd440c906522de296220fc2470f8a16143cf86af121648ac29792570676177433282990cc244fc225841f09e20df4354867322de24943df847b1e9e1bc47f787e50946292a278c7c508960ec4485926b0b224904779441f8f8a112c1d88b932456495c935833b12161e7c123913f0b2216e429782c10bba199434684f124361aa4920819707160df41c4826f1cae3bc47458925083e3ad40a081a32561112e485879f0f8a44fc493426f8b8e0e242aa8358848f1f148ac85b9048e1e7c225826f0b4e09bc3cf81f924d6242c8ac85b9164e18d480d881d121e3f645944635a2b249ac92b879f12160cec18c829b1619169e4d589b5080a17c40fc86af27b61efc8b789ac84df17748ac922b0f8a49ac12385850f3e14bc52a8a570bde29648b7826f0f7e1a84520444b8c6a112c3b090650b4e20543e2890b0f3e44fc123926b0bba3dbc43d916f15122a7489a8a6a90f729fc543913514cd18d622587610b4e1f342ee85b912161e7c3e2926b048e44fc31a8a83148a1d2c5334635a0ca1abc2f7916f1512292454b840503f64f72225c7c512161e7c89f8299048e49ac915852f24ae0cec8ac85dd0895169e3e2890b0f3e44fc14c824724d648ac2979257067645642ee8f2f08970c642e9844b123e25ec1378978883f44fc023804510fe222c43d85fd0b4e1f343de916f1105091e8ac91e109e61f143cf890b245614bc92b833b048e11ec20f85ef125224c432f916f076231643df92470c6a2482498c79f12620a6c8ac8b0e92631e7c4859257067645642dc8927166a07e448783190e8a2ce2494c7c50f3e242c915852f24ae0cec89f8925124f17744bd49258cc20a642f7916f07621efc92389219e9e176c18c441fa4d61f143cf890b22b2177448f42478f8a17748ac925724d6182ca1d919f0f3e242c2dc8fef0c4209cc1bf908b0b22491419d891f1bb6107c7468ed1056e262c4da82471349107e2c892451d1e3b4c68e82b7083e25c44dd8bd71369247e4d4891da27e25da48dc0250056083a48cc3e31f41245e03e80790a2d2446300873523563f643408b7e8f8b17043cf890b22b216e42ee89810f8a28cc51689b31ede490c4e48da71335243e915853d0cca40cc92b8689211618242a8855306fa0dfc35490830c411f162ee89810f3e242c8ac85b9145a26cc3a292428f3f170492b834b13ba1e7c92b834b22b2269a3cfc91124ae0d2c2dc89df0f3e243c48585dd0cca245c8198a7122de1f143df4917a4ae0d2c2dc89df0f3e17ec342890b1776455a3cfc90f24ae0d2c2dc89df0bba245c8ab87bf0f3e27943a58f6f131d245e53e854924d615442a98a7914e229dc3cd8a72922b2d5c0e28ace922709846fb85ea921f495c1a589d69217242c1b492570696) (ReplayFast.packedGroup 6 0x155406889ed149e288a160cb9d149e2ee2068c65b0d4e16e410880af0d2e0cec27991bb07423b0c7818de11dba202c40682c10276077c80b86e10b524c7417f87570e7609ec81880d10ad516a641e89df119216a43f180bd12311556057855514511fce2dc860d03fa36e413fc27f1191155605785c10aaa4eac30586d193ea28c43f98a048aab17042aa83a108f627d44dc8a3113420d9c4924555973e2f0c2a787f317510d7e28786d106be3fbc24c884d11910d7e1af8b990da2248c1a985b90a1e143419d8c270c4217e449e8555157e29222aac7c50aa924f64ef8ac90e9a2d4a49bc9d7132a1f144bd4923815e143c19d835b124624f2499c9ad13ae283c94c8994924716e435b85c117f6248c49989370c0217b432c8b50927b02bc49e8bfa985f235c6048fc4984f172424c861911923e9400e820f1f111b4661783070b820d4c1af865b0b721adc5cc850f0676309c46484990c423fbc2f085f908a60d74445839924260e9c87c44538d5a1b444bf89db138e28944fe89990bea07e434084528da346ec4018f1b0da130be057835b06be196c2dc86b71732143c19d85c117f6309e422885910be18042f68b5086bf02bc287835f06a621a45fd435f815e17042dc86b717321ab4287833b10d2261c50289e3146228dc46481f90be219f424c8fef13420d7c4e78453838a114c9b54bdf942a2f664c489bb13ee21e45194b99942a0cec0578b99068e0d2451f8aab131226ec840880b20ca17048ab8a32973302bc555850f06762e645ec835317bd30262f6898097bf16e450a886d131228e45ef88c9210227dc24c880b1fde405c4d1874b13a12f665cc833b17b12ece0118bb284ff183413f8fee97b302bc555850f142a27944dd8bdf17b227da5fdc5c11192126405293ab240e178c97d823497bf17045278a3297b321b42e088c9146612642f68fef13a2223c4d14b99815e28fa544cba317322a245d7462b8c0217dc0fc92430d9a406c3158fb497af170470488c880db17b40364bcf9b7a094216fc2df1b95093e2a1819c8487093c12d85ea847f344411f82431ad92f065e08bcf02e205cc6a24bcf9aa205d46f74bc19b06385c0b78e3a959f281c50189d5059a270212fc25f159d0c6e18d8d4d02d237aa18dc16502c6350214ac2950bb6222c18d4bbb894a3cfa5d0cefb1c4e05d46ca40038196000a5a6c3e51699249e09d8926850b18341424b8b82624822593c0db164d0cae07f832a824304c40904b89829a2e821dec3f7077917f61b58c0880e317f40384b4d81962d325c1cd951cce059471f4b7f864e0e625b0ce4b1c0a05a46b64b5d93ae276c29989e284530dc41b4826e811b02341144b59930a25d4166897295df289c3d88ff0957f2afc577911f15912d5e0658f98845308a47bc4b55994621b25a1c1e916692ce60468f78966b23fc0dc4b29804606647bd4b27a55e47f2588c30707352c3e06280d11ae12c364898d5695ff03240658ebe9217242c4e0495383ba076473741038206254a57cc139027e372a575cb611ca92b5606080c719fd0a96152802c88b70dac22d432b81120cac0b0495792ae398a568ce511bf20b847254acf83320722114c2290bd52b1e098813b1c15251e31d86490c8e0262375c6eb1871040e0668946810f0124906808702052b0e099813f1c152b0617482e11da50b7670b8e0505ba382a55cc30705a12ade12c8f5c953f2a7c7188df902e2396254fca9f1c7605ac6f74a9f82ce42da54ec47318dd29160b28d828f9f1f3c522816502c634fa54bc4c1084e27a24afcec31b82130475c4959845e4ee23a0c9590e82257a53ec0af0a85257e6a881691bdd1d060b281631a8919ce339874102ca058c69d47419aa605bc6f845dd92be38d2190ca7d0bba0c843a04a898cb23f9a46ec0e911b92a1e9b684428c6b3ddc31a82d48887179422144498bca112247fc2d311fe0b3a43fc87f104d040e324864702052a0e03480650a350a8615082d494ff01dc039851a94fb17746f64a7982ae0c3a539c9b114520cfc4ed4a719476278419f89b694d7179c11c4a67844a17aa531c4430151297e04980ba920b24146d28da9056636aa52bca5f14ae374415b8e8294bf295c15a82b31b65297609c8e9694af39e46e482bb1d91292e0238045008235a2019c031006600bc68048a1881611e2081c103114129166a581691bd125b601a80cf12d909de066827692db0fa482a4905920a0ad415b8e4492d735c471a816f1c0d25a67268d7102d2381a4afce4d02c6381a43ec87d1b0639640b48e16929b257c4a6496780624afa4aac0cf12a9258665c864c92bf257c0b281631a59257e6cc816f1a6125761b08ac685fb0b8417e495392a6354c05f8d0892b7256c4ae80cb018a33e24aecd0d017e35624adc0c7019e030467e49599c6235740b78df892af363c0b48e2292ab03046c7410f8272043a4a9c0c7018233ea4a8c55f1d7d253e0ef813b24020c024a6cd2f1b4205a46cb434586220d124a3c0c3019233e2090c0e9024124fe131805a84bb1bfc12e493b89da04b2329c3030ca51ca61f4839f0e5124e62f28444926b3a7c0eb8eb09263064c7d34707856a0aec73a42b18e0e0ac2494c4e9110d249e0ee933a8e1b078c0e444178e1a0bea006c67f082d001e71684bf000e003439448d588f6249c46a8efc924f)) (q (ReplayFast.packedGroup 6 0x64c594450787da141a21cc0dd170a10e2271c14d09c508860d285f1044112b63418c7a82334ad408c84ad1e7d1a76100834917024674a33925287b7195c34e402b80560f6a5c8c6830d0e2e4259bc67f166d2e76343826897030d24a28426d8c2609b259bc6750d022e02577c79910811c7e609871f17f9295e32d8659175d293632286a88df33d14971835716661be459b494b8c0e1a5249cc65124da461a492c68705361fa2482c60d050218822f0c5e1081e4ef2480c03121d620d2460c1d903be3a6245dcad5017e357237cc1950df122865c983ad12711ffe45d852c8fcb1f9427f93f48fcb1ffc60547e383d606c2379c649192e0b5a363c9050ac2295a2e2c7e503fa4a522e1c1ed166916a606481df0515114e2e285c300fd0fbe0ca900e86f337dc30e84ea8517085c379837883ff17040ff421f843e00949a3427f85063d7a055ce311aba05cc72c4089815618ec36390050a0209fc1459433011211a4669428b82b62e4c1d6863b0d8e112494683ef14e6114c480427f927a02aa044c0890bce0a2c0d6827f24a6476403b8b7a88cf08049294453949a2f8213bc1df04ed10c6183894b162109fe1469451073616e4186827f06f502ae21880ab081702bc3a740ab886202ac2058453114611a44ed8a17145628a45058bd1138d114e20584531142155c29384771159114e20580ab114212b4096832088173d5c218840b0156114c5158a17138e0dbc08f8e1502ba2492229c15b145228ac4ed897f08ce282a205c0ab0816155c7ab84311fca023c0b080ff01e6285c4e385a9023e289c7078f3b14e5102e7ab80ab077d0db632c914485c71aa43339240815702ac21887e328663cfc321840f11462bbc55588c105c616e4894836d283e102c514845314151f8e05588a3086250cc5778f3f0fc60294133830d119102ae055855708624f24a194469945233844bf40ab886202ac234935507de0a7c9b98f3b0e9d11a6234820117332cdc2ab4469815610c41f7c8e701fe03cc79d8aee81570fbc05582e30aad102e51489b1068625fa1f7c43107de08042ab8aab28663e5c5148a17141626c451289c70cb6128c14b913887df10c4a19920d0aae0fbc2ab852b0fe211a49058847181d0fbe205860b238211e41f785b51e69293652684b9097a373a480cc03175a24046024b778982377a5b2c4f514392d065a08a1096a731145a1422d845a2d0a423c0e5108d2d4627f8b4189f2282259cc0df1671222e44582d294cf0b344c6484794ce2ce20ffc28d1abe08dc42381ff03692a564f189b9067a261a2d5c36f06d226f21b2c3650b5525766648a1c8b57263c1b885aa917f25d41b18972915719fc34089c48dcb28fc372898888d311a42ab47f181be4762137c95d04dd16ae1b589d088631de44558431114643942ab8a950d8a16ac3cf87f1072a2f8c1df47f18c1622fa2d5ca3b142613fc2d547df840e0dcc7b445ab943e3d5c3ef89ce886316ac3bc42e385c610c42da87f095930da41b8898e9183183446045ab8b5622ae24685568b5716ac2ab47e3851a43f4a2688ac8b5716ac20a852d08d61b143f18929064116ae2d585568ff319d427f8cc287570fdc1f883aa8b57124c8ec8a950b56455436290e51eae188c2aa879f16b235e43fc8341137a278445589d88f3f0e843cf45ab8c16105455f85aa952b124c2478a94957f0a346074a9b8bea302254ac3591513187c1cd4a8186822d6252ac3410686269a2d5c5ab0bd62d04a2d462393c6188c51d4a498ca245c234dc33f06822952254c67509521a6a49eccf719e615746474089a5c2022496f49338b0a1abc14c93bb1e5124962ab860b0fb5248e29884ff125d24662518804914314b420a85568ef31de47c646299e5e1b7431447f38932125403f47e38742284c3cfc53513d11de67758e650ab6398a39dc65921111b462e38bd68aab155451e46cd8bc218821afc60b091a0d7c35b466fa2ee0b62311c66f147d16a63d88a2a8ad734e41208dbe8aab28544f2800f13a110b65c9842d084e30ca26fc36924863cc48bd42cb81b20b2a160c6090c4109ae6f38d4902d238aa083cd450482381201ec50d007a4a8c2f2850f0b9209ac1aa834909ca153c160850100c6041c89e92ec8583177c2f386490a4a0ce41bf83810c421e7c375426b807a1a9c2e481450bbe179c287850d0aa20b04310879f04d640041bd839886bf13ac23c43238c16228201ec03d0a1e1434160c38d06fe2294025804910f90a56506897b034a26b2068c5ed111d00f62a8803d0d4a1a9c287868d094a486c8a4922d06460e645e280d5178100f65cc868d007a0cec1af80d1060e0d4c2e085b9052a0b0426f8a95175a4d445ff865910ce2dda26fc4f309be283c3b2897b141a17ec311888b0ef1137e2a78a88858316e40578bd315362ec46038c2303f217c41b486cd0a9e2f9a14ac35f01a20d4c2e083f90b7202bc2a18b990676155414a93510582153c32d86ad09be196c2f98a4f0d7a26045f78c17101607e4a0344df9502219c5b242958d1a0c1c155803d015e1a5c8dd83a112be378476e880303be04ec1808f4f0ea61bfc346803d1bc20aac00293e71c4e0a5426f92128aab02bc51480af0a9e1b42068c0af17320cec1ad80d10a1e16e43f9893281a302bc1ad835f0a862e64346803d0a1e0cec2e083f90fe6) (ReplayFast.packedGroup 6 0xb544254235a02219241c482d510a5004e1a088d6800f11240038013003647f43248589046a3cec1fe4449800e004c02685df0bce0e346dc8381183620aa1fec7d9191108d600980650036001c1c58307256620cc08b85008027004c003823504bb15fc60f4235a0da001c0a9883b002708d40038013217d08d631d86410d52001c2e388ce83e7316c5c94011972616244d989ad076226a2003c1f307fa16242c782350c92001c16891a70bce494c64b4007800e019400d811707fa46fc11a800703e63222003c3fd046a187c003840103e6144412e91bf002211240a888a488932e4c1d6844318aa130467b8fff189e2a5c645425d8c920b4c1688151196100461fe823503e2187c0f9800717260eb42f2858b0b1a46fc2249223088a00442869267008243cc7c0825c88931124288c3fd000e100428988a48a03335c62e82bb193513065c98589166250bc59244498c7607cc361854287fb07cc3bf800683e70ff40f980070892187c543444983e6112491583fd0c3e2e3c4ac8cf7074210b621689e88893001c1fe851110b10ff600390bf07fa204c01e921d000e1a9c0f98865102600f45c983ad1eaa140422490051e322e4c62e84c10e591406003803d102642fc0f98ee11eaa1a9c9158649290a0e6447d90050aa6140416a87f118de0dea432c1f319ed204e0038573217d07ce003803d102605440f98864807b142c01e48658802145a409c8130c3e08d41cc80af000e204c2bc803d0a4a0ff42bc8b93075a2dcc7aa854310ca503498d4813800e08d4200881310fe42fc5c983ad0bca48bc22288b5015e2e4c1d685e5245e3f3a45ac00710b32e4c2c4851310b22292409c5df1026188243fc235000e42fc2c5858d03e600f4933804104b9219632085171dc2052c4a348538bce1924425c35b06fe0ce212ecb93191e33bc64d8c5d18fa331c0ee825d26011cb634b86410c8e192431d896118ba331c816894e858f323c62e8a5d18f908d6353800683e715b4003c00720d90106020892b194907060ec81d7195901c64d989b50cda26e2003c071029e2d148028071029e001c55792bb0c76187c0e0823503e61b0c53585e70c920cdc43f830711923a8406c86ea846b070495d85e70c3e08d405782c70bce192461e41f3972600d46688c79109630c464a8caf19420fac10a804511c107069638021060e4262003c071278a001c0e0929d03e6179c32483370c761b0c03892bb14d62e4c1d685e5088a27b42348cca83e74a745c983ad0bca07042228c7500e24aec0038589058e21944d889ed1446214c0e38c59185a068c63041c180e2001c94e872d029e215446440718382001c49e8070838314940e081f312790ebe0298c83019230aa0f9c0af000e07cc63185e70c92150c20e830d060e0c2c45a8337075e4b7c43f8499057d22d62f3864906fa0e2419c88b518150ebe5c98c8719a2315c63c8c31097e3f520e0cc35000e2e4c01a85890b16282c5118853144a2a341d78053060e2abc82a92b31362271c0e081a31921316e25c84c118b52e3e5c985892872282a0f9d29d000e01c65c983ad18be282a003d06d000e0c3423d858b0c3e07cc7dd8497117a217c5c7884f108a210c34183cd080a01c242cc859109a0ec44214c07980e2e4a003c63b0c82001c3544c61972600d437490552082322c63b933f18552c166438c7902c6319a0eacc7f03aa32024a1cc9b03aa32aa003cc65000d212e643814119a11c3e64d870f19551cb62ef80dd0c41001e2ac80070bbe250c425872d0c41212e58285590c920b5c42549438d2e15645c9894319e531666388c58988331846628c8c8083011c0208c4098eb2e4c1f483eb19d530d696c92dc800f2e4c67983eb0d2e2e4c6798cef18ba001c61a4a8d97260eb4546484b8d2e2e4c01a83ad0b1233cc62f8c8f193631741f5813d135a212c5068053034640da61ecc3d06b52c16320863b0bbe1aa41be8aaf27122c141b28cde98df0d6c954907898db07b41684c65860e4a6a631cb7325c62c52630c1430282321262ccc8d026e3182628c0450086318a61fcca703aa326261ec37d067130ce00d8c32887f037c21f93bc987740043104c3980d2019c5bd4c3380ca0452613c5df0732443431044eb9a3a3a3c10a8eb68827182423990d9082511ce239860b08d613ac3104c239dee158477c4c138c3617aa607c135027e37e2250c02702290a861498452841f1284150820e926b008409648c1918224d20b6cd7504823a7a055c0ab02da059c6a84a5fa32602b49dc8f2307311cbe6cf81691a7106d6a26823b21fa1cbc0da44138bd6101c52f426b84d6104c6aa816f1be5104e0b281631a79080e01180190042080c2094ac19d522b0470b455b9dde3bb42ad8ee89817103c605407d80f601f41874c0b86b614fc79e9032981310fc9494c0787c60fac6734c05a6262f12601c02303612ffe30385ca97fb504c6604bfb81c2029a5f7c0db15e12f8696f823b0b8a355a594cb2903912f5e7b2803897a70ad46ef4baf95aa22ec68742498c060922122c23f1d6e3a641228d70975b2b04754443981ba10e49de4b858b5e074241cc0df107129860ed81df03ae39a22f0c5e50bc129665298a5914c2003c528450787da121481a85068a1b143c286807e9703019c032830e8e0f1c1c6d882b31b89065e0cb83369653))) (q (q (ReplayFast.packedGroup 6 0x13640a283ad0a8e3fbc5648467143e28ec5098a0510821e5c8d54467966e119c3288a4922f613042f9881715de27aa233c6ad13e6278450e8a03133e17cc20291ab03f6206429c93dd145e11262da8a34828b163451f8a150cb627dc1d681450b1228f20a2c4ab142900362a284d90b160c542a38145143e28ec5098a05094613dc300800c828b151c29085250a5e2cdc24a8467028a01ac22484c10a021ad2224c9f314221124501458b89b20c541d68a1513ee162c2c6c5451441162e51e8655147e14bc2c4d4351081136626c83148aff26fc16689f28a2319d434089cc88f3001c30585e908f113662e0924088f311cc23c4495a756204430391d08863047c0e28e0287bf0d1c41443158a92151424a852f0a4a14842a3831513ea287c50286011426128c33f83df147613dc006c00d139d0f7e3008a130b8228c42c2865f07be278c85484d913722064218947906a6261a1efca310b0a284c35683df139e26e42cc9134862b1ab418a86750ca21304280918321b644ec35a89eb13ce27bc4bb85cf2336128c27b90e9102e43744d445019012200c3d18f1b1bea27ec25184f71cca1f2471e44c193d225944fc4315862a2cdc4f98a111406196c22489e109b2205436e86bf10c20cec2bf89848893273450e9135102e20543d186dd0cca1afc51a86072756051422443158b821304356831513d227ac4e989bf13ce27bc89a865b0cfe128c14d90a6862b140432d8511062a27144ec836f226a0a6c43388150fde25f419d857e862b180432d86ad0cfe128c2c489bd139213642c28819102e20543b987e90dba0c5435f4589a26a205c40a87a30dba199435f833b0b72034c2bfc905157d14464fd89c113aa2f4419d833f086226aa280c9c313ae28344fc868106c20a6c26c8659080a004c40c87a512f624144ca44c18d5a0f7c0cb84c10a0227ac4df89e713de26a489a867f094621ea280c5010afe144450c89af10f225f22bfc9c9134a21e44b94511a26a205c3d186650b72260c5168879136914064ff89ab10f225e2260c9c313f226b44bd91350dbe448224aca2113ee28542928495147a13dc7328e3d1e16059448f93171b25125629785c1147e285424a84ab93ca28fc4e8836127e60cec21888b6892b28541ef819717b1119e2fa85f312ed11264c28343136d110e52a8975067e25c2216c9d9067e26ba1fec9111fb228020a2c007068e3074412829f240a1a5419b85b502890fbe7ab887c828b0514837838305a1065e408828d069208040cb839a87bf001c9e18347083e48140a243af852e4fda17ecf5d000e035c5e742d58b9a270a163c9e106c62732145c6c90b5644641b242298d9208a20f8c1f10e810a2632d8651142109de32d89ac846b24244f2421b8c9e1aa20f9c63f149902ae1ae80aa83cf198449941d591fa23e20e5cff90f11071e04d88ba808304d402041c18cfe2e420dbc34908cd06ae11183ee83430f9410d418f853e12aa0a2c8e5036d0266062887680bf04fc13b404183b20bf2008c7b1144d001e008805f000e010455680a280a703241454007800e00445c983ad092e110a003c0070022017c02085e5200a4d6ca33857703e610b2003c007008215fc0a2404180a60104003910b000e324a029c0110082001c5c983ad0b1616340c7841d088612548e0861f221a079c1ec893d18820264513880118022f94674839f0e7e0f3402985d11919063e0088041155a24f4a19805e8083063c2b98040831f001c02081458bbe446c310405f802233da020c0110b02001c2c4858b0082126c80291e300f2172a020c0110b0206ac2488545008100460038c3900be004400391031fd2017c003861f2236004494e80070e9d02660e08c9d03be327a02fc05f013200440a685df1875034e4ef8983068228da04cc01100be001c2ef862116fa149496585df0c42001c6138ff500ea063c375846b2635017e003805f08022dec008910a80bf004400385df0c423fd40d58c6321ea0ebc0038c350bbe18847fa81ed03a6079c5c98035180e329465c902f1f4101065c983ad0b16317c67a8ce8802315bc00880072236177c8fc80118a7a15c402f81d500824b2c45090bf0a8a026464b86f30a02004204cc64925be49a4169405f8a4a31640e381d5008231d42ac8b93075a16242c78099217e034c0e58c51028a3ff402f8c61197e077461641458bbe4eaa069c5e70c920cdc58290bf257629ac32085df07061b6406981c70ab2001c5c983ad0b1230941fa814518d6017c5ac8c61185a06843a140998c92075432086470c76026485f854703e32adc54f41d583e24b2c0f880410c9216242c790bf234e07541688007184a01ec08d41d5808207c485f80dd029e4a6c15585890b1e469c62c81c70bce31d42c58b490422201c387405f80be07540c2871b0ede122461f405f972600d402f90550f26122464541f18a4a01042f38649066e19242c4858f217e469c16b8235000e309403d81f0846b192416b800718aa269c4d689a5001e26da0f8c1f1000e0c3a117c07b1f8d01062928007045e01049658c2500ee01ec08a8547004202d437540418b1616342a385250a8a0f7c85f8041217e404463a800717260eb46128077046a0a0414480b912b6317c4a182c6845f001c16a90bf045e03745a4807b18490b5629285e70c9242fc808822f0712) (ReplayFast.packedGroup 6 0x2bac358833f0682179461b84ab14b50ea61bb838706fe0e0c2a98f5d0b4a161c1eb837506ba15440e5829b108207ec1d487cb02b61d021d4c2730ec21d7c399904d222627ec437828d07522802342ce55273e38e47ab8aea8bcb0cfc1a08a408b4317447d6458786ee0dfc1eb85870aa63d74146898d12e627041a094108b0f10fc4e743d786ea0f5c4de44318b8216821ebc3d7028a0e0c1bf8387051a0a4c14885c10b0e10c42d0d13311fe05444644587915e211c54488b288630a340a283d70b823f4c1ba838706ee0dfc1c185b913be3dd4148829308620f5c1c186890d520dd438e4431815e143487d843115622c7458d8a53163207142ff81f72202443c2f244318862161c1a18ad317862edc0e281a5023e37ea2c3c2970d0a161c5218a7b14ee29d443786ab094648f43a444319bfa16840d28a43086229da2d0c915176a047c70143d787060dfc1bb8375070e0a342d089df07ae15442a983a88b674b2c3a043d795521544013812d0aa62ecc0f843a98d1e18242d983a90b760f5c48d88068b4315241ba89e10aa216847ba828d07060dfc1bb8375070e1afc0e285ff1d3e0bcc39f81f70bca1cc47e1874a8e7f29dc529811f0396381235fcacd159613e428a88a48b4b078c41f414586ee0dd41c3804b009201346ea85a513be227c0a288da8b4b0e0c1bf8377070e20dc42081fb0d7e1a140e285ff0bca1cc47e185a48d7f375442f46a1910a1cfa2f2c39507360d74809435f891a179420785b906be21c42a78f3488af115c3c393f88d3f0cf439344db8c1a241431d864d082a136a341c68d0d7d198e3ef8fef1bee1992325c36901770cfc0948615100620547964093a1b2024c05d42698cea192c8bd40398c0e0d5c7b2803884530cf4a2e41e79ade079c38e907083cf02bc21f88750622155441d82d522b208a44e682c7136e079c83b8a2e83cf128c3578311087e02bc13481e7102e2d648d5828d1f762b3a114c43f062202bc8ac883b0aaa0b5425186af10ea0b3427b89a5053241dc4e481e716b20d5c334875d0a5e20142bf41e785321abc188890d03ce1d7c1d892430afe424411446558faa485c371816f049510fe32a91590c1202bc33186a120420d7434f866b0d0600e68ac83570cd20a3431085bd087e00e234fc0af0caa198c350902106ba45647a285b50d0719dc4db8985227e28ba33bc6771392003c50646778cee003c4d2913f12e519de4d6913f12f5198e32a915922ba02bc38e89e1137a269c4ef8f450d860a5c1798975067616d43b889dc8cab02bc32a85490e9d0bbe0fd8683038a0bba32ad15922ba19544d389bd052e275c05789e10e3a1544819883b1a6a46141a888f50f5119562c3915922ba02bc32a89cd136e2844331855127de20ea32ac6af0ab2456433b869f1386269432a82c50532270c2c3915d015e154441d84a30fce1e84256860e8d3f19dc8ac915d015e0a6c00789ad0cae0bcc2a88b511076047c1b082ed0ea21ff434f46a1946a272c0078a0e86a321fc19d884113460d444c786a113420d0419f896f13160a344c682cd133e0c1c59f46a190fe0cec42089a30d4226644c780af22b24d84362899f131626544c8852f067a0b14497896f0df2264a43fc8411346263c43f88411346263c91f80af13424c744c648418aa2228442048a5823e38943c285531eae049c7328e3d02ca364a450c997131a1a844cc898f247e26549f785850b0e266c2db899c8d4315242a2899706a2263c91f882b13460da44c6837b023e0b344cf88fd03aa15b42c084f321f6265463486a0908321044cf487f94ce267a41fc05b107d15be183856e90f708fc75b4879871e21f243bc5f5212521d659b8a210cf228f2435c68d2252143c464486788862a52432c65124dd21860f293ae90b34cac1cd4853a2320dcc8f08398909719646b9426f84520bac137456d8ada211a121c2430c4119ee482863b1bee3e7a315c33d0c55176633d85d88127024c2c5457f8afe274a423c53d001921064ca898f001e263241dca1d138a282400789d88adf0a34835400d8ade003241cc0212139099680382650de520964fd89f913824fcc4ea42c38d1a025c35482c30d7d0cc61c183890661204e5bf839a88e721ac3d54007800e11ca101c007040510fe003843e8143001c0504807800e304a3edc00710711f260038b988827001c209432d800e0cb221cc0070871138e00384e286f3001c1bc47b1800e4c323d2c007108d0d7e003835e8f2f001c59c4789800e2d4a3bfc00728b5090e0038242811b001c0464773800e2c323a1c00715391cfe00392108e5b001c9f1470f800e3e42379c0071225095e0038256883f001c20f4149800e05221dac00707691bae00393be880f001c20346db800e3112165c00705951b6600393bc8d7f001c90d4665800e3fb2326c007284119260038f8a885f001c2174647800e1b6a320c0071f1118ee003914e8bd7001c7f245e7800e4e422f2c00718e5177e003882488c3001c2304251800e0942080c00702011746003920e8b9b001c9064599800e484a2c7c0071aad137600384dc8b1b001c3ed458b800e17aa2c4c0070c99140618183051179003629d800c89b3285416ac2d5142113064c49121137512ae05881fb10e9119e3328fbf0fed0c560eb92ac828b07145b0400d8a9215142978315001a)) (q (ReplayFast.packedGroup 6 0x345c57f931480bb3afc1f68e3500ba345c57f80850856023e04f86fb0f26122202ec4cf1d7a04749a2896a806b3b0c01a80011c6a3b0c09880ed0aee3afc2ac810b0e061bdc2ba8ec107da3e1c26684cf1d7a017475c84270e8e345c06d9345161e055416d405da5d605bc6b8400180024a1c6e040018ae23b0c2bb8ebf000235c404c811d026203a41654001813215dc75f85590b9a450497b808f1a2e11340898aff1b8204c407480011d7a0f9402e842b090a4fec08540018b9a4bdc23880011d7215dc2b88447264902669438dc10ae23b0c01ac4bd0aea3b02000c3ad250e00048f7857b12bd00069438dc101d204c42bb8ebf023a15641d380350b9a345c000805d8ae23b0a01ac11d0aee3afc9438dc1026203a41d3825f07d200d40218559161e12149d9878f0f1a074c380876b17160edc1d982ab0346002c738805d1a2e149404c43a7889a4bdc6b885711d860b2e1308d170133055404c4261a3be4d3212fc41d0852519c68b419380e6393207ec0fd00e63934943811d12d6152c583944282cf118c85e413996b2262207ed2cb1c0d01ce0c080730bba25a48728ebf01fa023c1ec813903263b0c4a88167030a345c38d842b0819064e03981810a4a17720b3c073030217344b4412b8b9a345a07ec3ed07ca0fa47608ebd1d7201ee23a84e1217901ce1ea8ec101fa38d4039855d0a4a3b0a039c3d51d8201ec26684ed1d7a4b2c6e0803102ce0f9c0238139030201cc3768723097a04ac1624167819e031c0608ebf1a2e4a946b8407381fa38d40e980731d6223044878193266e3f6c12f870e8257211c761407380e6427207ec3d500f613b475e84ef00e605940b38d711d6e427409583a702ca35c476080fd0ac2098207ecec1027203f4130c0b51d7d04ae75881d31182243c0c981cd04c616b493940fd819e00c466640b588d60b2a03dc12d00e70f5476081390052008407380f101f238d40b281671ae23adc1ec80b508ee11ac23a8ebf1d7a158402380fd24d204ac6e08ec100f601cc059826304c22304983872523dd03f676083ed089a03c46e080e700521334277854b1f0e174440091ef144e141c33383c2816b03e471a81651ae206040788dc101fa03ec073802100520f5476080b500ee01cc06c8ebf0ac20fb409584cd09de4be47c38ec323de211c1e086bb0e9d0f6605e80cf016a11ac75f4139826604e470383a7a5963702101d2c7162a080c604415582aa15dc75f415580f601e42ac81471c0e0554760814d1b82054c09780db1ae20f6475e896b0ae2519c761841d074d0f667608dc107b212f48f78ec30882474a1ecc3ed161e3ac470383d91ce210e4218841d23b225aa21ccb8b021a0aac7598f7d0462300a218c3ed0e0610363b7848887b303a48f582b7238502666b892871b82519c20e80db1c0e2c3c761818b0ab215d476084bd07da026475e82db85b60f5e0e9889c87530a5c90b43a7897a0262195c61f0b010c869db83d884730d9443d40dd8a76125c06e85650472160406d81870da1037611c85c1092e142c289840f0aca14ec1d386d1243e14b42cc80dd06562162167c04b0e810aa6344801320d108e62e0853b0819051625e85048203185c3098f8480c335b41708d4480271524080806100261a242a980af0b0e0f5c1bb837504e60d742a881450d42193c3338239051a219c2a0884084732f9c5f98bed17ee16149f741458aa2040403080130aa602bc2c383d70d5e0ddc139835d0472056c0a282cf0f960aa43af8be717e62fb43d19100859f2bd45768afd0d0e440425185c10f42222458142a983f64f4c3e542398aa60e1c0f84145965a2ad42558b3c8203004c344814507060dfc89985510dae0b3c29388c680c3004c03091330202148c0a2854907060dfc2a886d7059d018600981010a4614bc1ba86890aa6161c1eb838306fe0ddc139835d0aa20aa436b84390bca4b2c350812d0cce00a41908789265e187c221806104710c86420854110490aa600980af020215242a14101828a004c2a486890aa6161c1eb837704e60d74080840f0a56149c46382a9064214cc29a8b23178e1b1c56c4321941614dc5928bc90d8e2b6a154c551070e0dd400985490d12117c05783d70b0e0a6c1bb835d06421a84342864f0cce187c42087650ef207ec5398fc482030e1c1bf801308be1b5c2a88375028a15242c383d707060ddc08082a90d0a35e435482cf9eaa245c200851702a20b3c36d8430855315442a9913304ce187c296877902b63d5c6bc833f15662cac2558b3a82030e1c1bf801308be0dd42a4858707ae0e0c1bb83a90aa2154c08081f1110e14b2080c0af020244cc30f877914e504062a885291eae0cfc3448101012e1aa2080cae10d2e04042c484010c3e145c4ab812f05522d8456881d912aa157c23e42a98b4a0aa2363c33f0a811afe3638bd2802710fc1bb8587002615242a8874f06ea145438f87e51149176608f85d88d0b154487d445f86ee154c7ae43a98aa21a12009c37f06ea0e1c1d485e50d52004c2a88887025643ec7ab807b00e614b479f854908be38bc3a7401387ae161c1d485e50a5e004c0358d7280270dd435486bf0a5e04741eb858705360d7432e80130fde1d242ec828d13091afe1468a588d530a3422145e58752161c1eb837f06ee0dd41c385510aa63d74146874102b6) (ReplayFast.packedGroup 6 0xc6200cc01901fd0ac600c886a855f006428042a180320a82156c01910e50a9600c850c852b0064229428780321ffa044c0190111097e00c87f283ab00640ea423f803223f2037c01900dd025600c80948463006499c422b80320afa0dfc019119506f600c88c8831f00640c741a9803206a20c1c019118905fe00c88c282f300642ea4161803222f203fc019260500de00c803680d3006445c40678032129a032c019050d018e00c88ae809f0064458404d803222b2025c019114500b600c802c8093006403f403f80320d6200fc6950bbd007632d85330ff1006e29a884a80330064434843f015e006c1a58b54803700644348fdf00ca018c0c5801910d2006c03485252019006e00c8869087e02bc5aa401980ce207c027804d007e012402580190036217c2dc860716aa218c0c18837109e007c2ac85770aea007408f87850fbe387c7028e2309f613f41a881bd08a20314243401f837e006200dc01900ca018c00d884f0a8a062a00dc01900ca018c0c5806710da151c2d18844803301240258741003e215400d801900920584295852502f22114332823106a105e6024804b1cc2210c29a83be803f019c436801b003201242ac806902b605842a385450a4a2114427867f02f2217c00f916b0fbe20aa00fc3cd00ce21b43008063009e006400f88190f0e05fc43180dd0152210c202845508f623549e8858082ff205c3d183cd09aa21320bcc06710da180440f803f0b72218c3288df5106e12a4258881b06de047c0bc82f705ea13ec389863102fd01a602482ce80cf375442f806500c6013400d80190092012c41b806706a20714034835d00260dd40b0822b03162d82115c83d1baa217c0e2860900c60134025854d1152213c36c82ef023e34147008de30b5208aa034cdd510be20dc0338351038a422c2d88549109e218c032804d00d2215428e84f91d59019e3048dd50092019c1418377213508c6058801c81ff03fc152816084570a6c89141c7858a2d920e1c6010162115a0d8c0b10c0a444c18a824a834729441a08b1283270a6c3408c2882ab15c42b641498ec220643174137827e0334477412b98463962092c31b1c8d047672c8a451c75045e003874082270244203403d807a0b0a07ec32d0efd03ee87691910d221742078c5a109ce43ea076c347053e2ae204cc35f0aad023e18383df17f60e4a039c14700c34b2c09282a305a50106158810a803b01046ba801d1af60e2c0478d5c803b019403380411aea01346b6804b1a8a006c00e833b00c2045c4198d3905760abc6b087d9110221a419f883d170220dc2db82e910be360c89181c280c30194034806700c6018489e8211008235d40268d6d0096351400d82ab106e0ba46c18385186634e400287050e821d9c1a288e680c301846ae80411aea01346b6804b1a8a019400d801d00ce01cc08b8d391066023c6bd82bb1ac206c43ec8f6510d20cfc41e8851106e0e0c1748d82811f01046ba804b1a8a0df40b58d8280e701840208d75009601cc1be887c80e701046ba82ab009635140308d5d026633fc0e3804d1ada35ec41b82e91b060e0c00081d7042e209c11d82c91a72479439b4061808235d4026838f070a00040bb823f105501060398c331a72012c6a28041009a018409081351ada076420b407380ca006c00e8067055601cc6b081b1011e08c46bd82b52511023e03382ab003a01cc6b081b10082013402580611ada07646a28135009e362c78e8cff011e34e409082b50e1635ec115800110460f8c7cd8d8680e70aac039404180ca006c02082ab251201942668099009635140278d8b099e364c2b98b690d2e013403088eb08f6208402082ab09a2134c09a801d00ce31246268f1d056e0ad415c82ad1ac235ec3f487d903621ee42db822b046215a4478800115aa0f2c7d54099809635140278d8b099e364c266804d00c235b40ec813500ca01a404c87570a361a5c17f408f85562512020c04b1a8a013c6c584cf1b2613340268d6d011e02643ab80410d2e2a0a04cc04f1b16363c1f2804d009601844108d45099e364c6b681d9026a3c743738ff71aba15d447584810906238c19188de811f012c6a2804f1b16133c6c984cd00ca01a42b9851680e7019400d928a806b11ac9b78377033900060398e4d006a381c000808f12d638d40b88eb7070a3ac409a80d500860e040538bc50b9a02d47598dc11d82345c75f8aff07da2404460893f121d023e0398e4d250e37042928ec3000243d405190ad015e3abc3348c0503723b0473884bd052900ae1fa8b850b5e00aa01ac001028e00d48008ebe806b051c000818b006a0e0475b84c31c6a03540b98d70806b130c71a80351b82051c0c080011d6602643e08eb1027620d437e8775024a464401384cd09da139475e8ec1008e0f9c87a818b1fd202f406a808f12020f4499988c081330e4c75984c31c6a051c09280fb0666052475b83130e39023e226891d0f5e13b46cd405d8476513487e85c4806b03c48fe400183261514000400b8e320be42844001800246447034001832615c42bb8ebf00022c3c57f812a800315642bb80011d8615d476080351b8201740058eb91d7e0fb471a80fd013227ac0768d17010a023a076c43726b5026620e842b164e345a005cebf07da04dc08e84b90e2a1414005839f12d61eac75e93452082)))) (q (q (q (ReplayFast.packedGroup 6 0x15e8728aea808f39540018e1125e601060b18e38806f089c0244029819e3ba406680c7018200a47598d1b1af6122c1124029819a031c0608eb31a3635ec98b80b708660942005c1d71d49000e1ea800b0006346c05f80cb019235ec77483791d65000e0058003028e015c02c85cd0aee35ec0628ee880173bb40148d1b2596000c02b8eef1bae12f409b8e391bae03ac0058ecf028600dc773804707ce47ec0ef81dd021e3acc7448ee5045a16440204037826e38e4075800301b6002c7678143028e4d1413c8f1d07ae47ea014c00b1d9e3bb40a181371c72000c0a380371dce13b413c87af250200a40738dd723b63ba404f83bd08523b941e5810f23f5027e0178ecf1dda050ca0e83cb25d6043c9928d7b0dd210747364037826e38e4042802f00163b3c7768143008e0f9c01b87c31fee1bd4381809f083a05049658dd7283a4c0481c8e888283002c7678eed02860f9c0178047006e3fdc38181371c7247749658dd6806f04dc71c808500163b3c001814703be4b2c0878eb300a200dc77441378986000a02cc0112002156a02bc0db1091002e0058d7b00060e1476f8173098638e2005c00301aa173442488572596346c77785770aea375c7748eed085604f425e800b077a152c6108e3880a33b94a0e87288017000c41c94428007016493480591eae395400183d51c5e38e40b28d7b06f20e6a001c05924d204dc77380591caa0d3c767813f00ae3bb413c814108ea4bac10f91cd25023b94a0e8ee91a36002c0288002828304dc77380571dda09e472a8059069e3c74940800a80af04dc77391f51c720fcc02c8e5502ca3eb402b8d7a826f0f5402c92811dda0f9c72a804700b20d3c934800a821f3b3c0ee825680173bb46eb800b013712f41ec8eee80173954018814120aa3b3c72a8141030a002c08740599caa0d3c26684e509da13bc7768ee70282011c1f392cb1bae00c41e88ecf0816346c04d813704963acc777840d05c6016437642e385c6507212bc2571d1110366eb8eed07ce1074206941d087610d47748b4d1af609441da440d828211cc282409b9c5e187c71780b50135102e1e892cb09ca3bb42768ee71caa13bc1a7840b1c5e15749528eef1af638640b28e388817375c77683e71caa0504266824b1dde102ca0e844105c70b8c423874e88173e1c07584078a4a38e21e8c4e51caa0f44717909f1c72059484e8d7b00424d021e8c4cd09ca13b47738eed07ce4b2c1e883d9908e00421e8cdd71caa3bb4777855d097a3e1c073909c869f033c06380c11dd2346c9528d7a84f30fb41e091db1dd1026e6bd8e551d9e00040b28aeb1c72026c752824101f23eb4776802f1e3a077c72a813f019a24ec77383e704f1026e07c8fad1dda39540008083013600bc0ef80cd12763b9c3e186f5013a08441a791771e650a067b28542844b46341128461050202da12bcecf03b2077c7528eb304ae00a48f343cb808e3c749758ee6878702d46bd42a385460b421e0c3e707d63b9c1d18ee4877b2d5c8ee422786062e941684195832a089c7fe43b7a3d20ef20ccc3a308ca4cc42d7819908ba162a125c7ad0289015e01492f0802300441db83508023092c4ed80111456102c02b8f6f20520ddc33d846907490ede0088a2b138e092c4ed829b03f60edc50b855313fa181405885fd07821d3a1dbc0110aa228aa125c01114560d543a740118e9e00441e189da80230c4400883110d920edc50b8a2b13b60da42a789fd0c0216e45128fd9103220543998f2f079625fc26d835103f602c494b824a8797015c5ba89c6876f276c4e38a0b0946015c32d829b22720eda1e1c9c70d02198c1a8916b1032405c2dc8f5a878307141dbc5b914490ade4f59025137d015e2058a288013010c0ee82b70e8a001402b87030012314a1d3cd0719fe05a468743a5873e0e941d3874e876707ec1a843a78ca219e427c89390d3214cc3fa8f2f0dba424c2e9901513850e961cf89cd05361a1c51386ab038e14545088cf10cb652048dd439f90760e9c1be8a210c120e7c50f89d92116004c1d2833b085a0d04588913312fa2f1407193aa874b27641be8a211ede0d440fd839f143e170450c85ed0cb2422c1ae83a7142e271414d83a51f890e9e1be854914410e962998a0886fb0df44ec8a1f07660e944ae946b0b7227ec50d86010cfa1b2c40a86dd076e0e9c4d743b781ba287c2e0856f1432028c86d43a592fa276450f895d0b82286432c83a48767287c4ec83b3143219641db897d074b0e944e243b793d60edc1a883b30be6257414081fd0c1a286432c8fef0b72286c3ed867d0bf608dc83c833b06a60b64861835d218d0ede1d98a190cb217cc4ec83670f8a10944be89af199228742b785b9047e286c7ce8a16876717044ae43a7920e27121cfc43f073d06a62f381a8831f3fac0c7439f94420df666480af14390d662be8846868b02bc4db432d815e1552191c5531ede2ea41a88323173e03745df8551176e2ec430284f5094616e442e89de864715442e08bc30a922edc5d48bbf0f362ec218ac65109f23f9a189c5b90fda277a17fc23f03aa0b6a0e3c74f038e2d0217cc65f20a6131217bc7a309590bd606c877285b715b42c042cf8c2a1d22165c2ad20dd0b2632b867517a90b0e2f180d90b1d0afe14981bc85730dcc88c827d0076173402e40ff8536) (ReplayFast.packedGroup 6 0x3d2438691c906ca01ee769807b056a376a032c05500ca015c1c68003001201fc0404057871e015c0a683de810300244d2407f868625ca032c009139d0156023838d0006002400c838f070e019402a82ab00061694137807b81c23b4c70b8ea9026a076417d87530dfe10f40538dda80cb0e340018009006901660d18b0a80af0e341c7838724f2435c14f82d10542403a02ac27d008326f44e7834112e500d64de89a5067e273a004c01901c2029c00440298b8200a2015c1e3071e0e1c810843f1ee218d413e8866801300ac1c6838f070e019401a83df24f201540018ed3158e385c56092310e1a0954020833504fa360c74793571a3a4e9405f800880ab130c02b40358506019401a8059012e02bc1c68f65071e0e1c1468b4300aa3d944db8677134d00d6032838f070e3b4c1c6800306a201940158019071a0e3c1c3807f00f60ad458e8b1f056a00d459090211ee244244ef4035856a0604340916d102a206c36e871301023aa401a82e1038a46440be89df0c2202c458b408184e606ec02d870d1c823a3c013818d0ba607dc8769219034e385c8eb810c80ff00ac15a813b06a20194070838700fe0204042805b0e1a3a3c013818d03ba43b470b843d0e061c143908759034e0c0410882cd0b05021615a813b1d5200d40ec81c5098646448768e3b004220d405987051b061d6418082cd169618440588b2e810340847b880350b62464203fc065071a0e3c1c3807b8b4a01cc01a406585060dac1a8402b8056011e00c80e110ad010602d827d24fd00ae1c38ddb1b3e0e3c16f4019870e03841c6828300562ef40aa818309862e841418351070e0e3c1c6802b24f21c340c184c300820e1c1c68187008e00ac0aa900d0aee000c4e789c3134a0d0c29b8973137e019400c840f077100ae0158155008e0e34362828d10cd00668708f4924c2006202cc38d0d8500d601a8e1680af0ccc15390ec80ab1c1c481405190ce000a023c187071a03841c7828d05220a54014404185ba0dac5d6403585c23aa2018c623150245ca015c38d000500a647f8115004e403c151400b88da1bcc16184608007000c05e800b1af6031405f80c31dd2346c759861d0db210cc3d2400b8b9a000c68d80cb013d000e014800b0056156c0188d7b000638440b78406805700c40018aeb00563b9c1f8804700161564071849f083a01440188d7b0006384401a8dd701d204c4085816f0e0638e437b934b1a364d5c70c866901463bba015c0470062002c2ac80291dda000c70880351bae03a4098804307ce01448fd802b01c6010477280031c2200d46eb80e9026247fc20e948480a311ec0148eed006a375ca0e84bd097e3bbc21d828109e1011e0188d7b00523bb40018e11006a375c0b78e39008e12f402b40478062000c0148eed1c22118c77384cf089a00d46eb805115d6038c0748131008647ec0208ee5008e0f3a028c0291dda0f9c2318ee6808f1db43bb404187ee0162018c0291dda02dc005802900823b9c05a8ee91c5e156c29280d5000600d471c8051089a021c68d804707f6011c00580291dda00d46eb80031c22016407481310062010c04291fb00aa0e740d0405181aa00a477680031c2200d46eb9443239a00940408d1b00a20fec02a805983a6043c0a9804880ab00c48db933c8083002c01480031c22015472a8e2f21ca010202ac47501aa4d143b4944325ea346c8c78e39012202d477480470202162a023c0290006384401a8dd702623b94a0e8429077900ae0018aea801700a477680351bae002c01584bd1dde011c2b88010808f00d4014802b1dda026c6eb402b80523bb40018e11006a375c07481311f0e042c1f683eb07ce0f0437e8ee91dca3b9c38484650242066475282e905c23b7c76782f5055a2baa005c0291dda000c70880351bae03a40988043099a133c773804702161c0c005930725d20164774400b8006384402380291dda133c77384cd0016395402a8ecf03be07641fa8eb31d4a11bc015824d100d01560e981530006384401a8dd701d204c415683f51dd2104403f8d7b1a3605bc13080c8808f00a477680031c22133c77384cd006a507427b804723aa289a005c18100523bb40018e11099e3b9c575816302d611d471c8edf00161cf2023c0291dda00d46eb84bd02aa3bba014c055019a395401485590006384401a8dd7026200c40218aeb02c605ac71c8edf11a600040679055019a39540018e1102c638e40238ee915d60f941f48ee700f63b92067c1d703b63a9449f8e88819b15d402ac0031c22033472a81631c72015477480110abe015a066c0031c222f1460280d5015e35ec051816f0193101c77740578a4a3bba02ac0551c72000c708816f0785015660f80478006015a01ac0470192011c0668ee901c6000c708815b02de05c46bd8edf0aee015497a8034819b011c0018e11019a38e406780d501cd033e067804701d705342ba818a81cf05bc6bd40cf819e015402340cf819e3bb41f68d1b01963bbc215847b0ab6033471c93210df61e4c242844d01ce38e2005cab704c6002c00040e7808e000c70891fd004205bca218d7a819f03340238b89164e47f407b931e819b4a1c02340c9a50e38e205bc3ed013f02d4774405982ce3b92023c0031c22395402080471dda395402c85251dde15740084059808e211c00180470b02)) (q (ReplayFast.packedGroup 6 0x1344e889bb052e16e42e08a390e9628cc89187cd05e21ef44099157032e2622026c04d0032004411e83651fb2205436e8819202e02bc2e0874b139e01564e48b711385013604285b9005202bc51b89f1136a4dfc4c18349036e0e6c05280548067009400c823f0a8a03744f589f713a619fc1b88603010a1cd44df89a9102e0a5c826886f0b7227c2012c23d00320d9420e80af0b8216e4019806300220134012806d0bfe1d2c3e98fc3203a205c8838f611312281c0db860b051e1b62036ca39146e28b434085f30a6a0db2031c5b90b8208f4014823f00da018c046898280db08fc00c802906f60e6435382fe80c7151411f85c1047a00641b28029010a018c0368973011b0d240cb81b707361fc435382da80db0a5c1d49123023e0bc44be83490735018e4dd8971134a26bc2f5888d135500ce2e080af03ee00cc11f806d0c06018c3a689bd139e272404282e71349018e2dc85c1005202bc5168a3705ce26d403189de810b00a4031406d83ee16e42e08019005202bc51c89e5147e28cc2ff82e71376018e1a38b10806716e42e0823d00320d940578011006601364e889cf1392225c4e54033815e00940198a3f0fd628da019c535006628e451686590b3d00ce2ff874b0f9a3f0c3de86dd102e44847b089bb14664e6407640259106279200dc9cf004a28da00cc01b003208fc84583850c120d54014871d11da307c310401b803208fc845868906ba18242e08029015e027c00d86210b72038c5e29129014600cc012c29b03f60092019ca2d146e03444da40258bfe07143a58655288d006e04f8019047e422c344835d0c12170401480af0c42038c5e29129014627244e7806d134900662e08f6f015e00942a48551009a006c4f5801915be2aec56e8adb0cb216149f789e88033018c01283550aa2006c4f585b9009a00a4057808506762c441cd803300321a6c14d845b17b9021602680250aa2006c4f585b90d12422c1ae85c1015e021400d8025137d02160fd8a85010a047c3af8bdd17b6189c2f6938e80c700947b78551003627ac2dc804d0aa62b5c5af80b7010a2f2a00dc5b9009a3dbc2a885530a92023405b801b17d22b8c5f8808516d9006e04680b70b7201347b785510aa6422c1ae801b017a15bc1a881fb00c61d8480b890a803702342dc804d0aa617047b780af018602fc5748ae500362af2061cbf516de006c5fc40bf809a023405b85510aa6170405780bf010a2fb400d8bea817f023430740bd948e2a2c5348085151d02de026855306aa00a4057833b16220e6c0198c37067e0cf4548408d811a029e2a48010811b013404685ef0b0a02dc04fcf6f06a102360268f6f0aa21524845835d0b8202bc046809f0be616e405385350c4a02dc57987ed160102de20286af03f6441c3028782814f2e1c6068af7010a305a04fcb8d18322c0c3b18a84811b01342e08029015e0cec588839b006626041a0833d168d01361aa85510aa615242e0809f009a2ee45da8313174d013604f8355015e00a4026808c813f0d547b783510aa2154c012908b06ba2d3c5cb89eb0b7201644ef87d30faa07141e6901d0dc62bea046c355015e0c8c2a885530a9216e452789df14162e8c3f68baa80b316e468a404d86762c441cd886700670c3401482c100fe037c11540258d123dbc20980290c12188424c85c7007e0e6c207808d020616e4a3886b706aa154454c8a4b0b8219040ca85c904be04bc23d908b06ba02bc34b809f1b3a43ec35280330e5a2534339826b14c20134108835b0556083c18080250eae01649738ff70f9e0f8c092831b042a342a026c40f1f4209ec39c8755124e0c0409282ab07c60d6c3e7843b0099027e1cd833b0d123dbc057912911da0d6c108871d03ea04bc0318761202e1e1c3998351073e242c3fb86050162444c22c885b112a0f247d040638632405414c89a480530aa4014404781d22362014c04700520024149829100c629f2023c04700120a4c14880630131026e3578924812304f40a24087870621e2042c36b05dd02068ac8bd680ff0c1c0ff402b88ee00aa03dc57906b101c61c980090729019687e8be080b32ff4a01402b81ae1d0a014c0710522019402c828d00560544014919e805701c40048059072a00ac14880470526018c141806521f6186c2c78741065e1f22015c28d05220164038802b0b8223fa038c06500e2052c15f407180e2182c004837f10fa0a0c217407185260a440048063008e155a032c0090c3e1de414982910022018e031884706550166149805480570a3401540578a860222023c293008e01562e3803e808f011c1488293054a187c2a28283001200441b2812a808f0a4c0de861b008e048c2c6829305220a940de8267008e1f844a492cb06fe0d7430f85b903e6170414682b1248a15140578009066e17a423c819d0a5e0f642d38e2f0dca1afc038404785220a4c15281bd0b72171c158800909da05642a78320805702bc028401980321ac402c8343067e299200cca6d16b60cf45894009808e0e340018009087e00644e78057134a0d0c14689728033011c00c8387071e03840c58147014e0e340018009087e00ac01a888b00f5011e0048019071a038402380af1eca4d843a78fe9178a27344e489c3137e0f1427f8632808f015402b838d070e49e40238003001200641c7806504fa) (ReplayFast.packedGroup 6 0xc1df80530f3e18da02ec29f006e0cdc02e8303044e4a1c414405d81520ffc024403781520a7c2f4820d0402082c033803701ca0174150804903660eac16882d7005a0e0c079911c806f0a7c05480c507fe00dc071838518da012201bc29f015200dc1138160806f02a406283ff019601d401b40cb87fe025c361832f0bd2097c0248493049d00de14f80a9006d031605480c502c240041cb40c5815201d41c8818b055e01c2054c30507be05345444057891a124402b408181020c24414814d010902060de80e30109019614f80651e760a7c03282d302ae0b5c0f581be80cb054403281bf053e42141134065a10a021202ec1ef0bad008e8af800500460a0c1a886030cae0bc4254402380ca000c000805d0046001432b8f650cea0bc4362929b01022c54449898112f623343fd906526c249044bb83b1229a0aec6ee408185e218842fc84a880cb15140f3405d804608ec11986c501164b1c7dc40239eca07ac0dc80812522008c34b8f2326c202a201dc009071606241c2803b06ca03bc0328385071600240a993c1040e03b406680cb061d00ee1c58003070a0624004805d24f2019400280c51bb60aec74787e303d600ec0684065a4f24e8c14f8351177a2dac122405d8716000c0048001070a06240a9805d060e019409c82171a3a4c9c9ab9305004242745e0406582a600241c58189070a017418180cf0077173401d83511652091202ec0f500ba173401d8351048a0794594405d80ba08eca26835100b6019412240f5800a00cc07a80af0eba07ac52f855509d62d6207ac00300663d9408d81b91bb60aec74740ef8b5608d2076d3c1040e4eba074c177048a0d42055c0ab0239039e4048817219103863ca87991e36202486440d58aee4002068d2790369033e1c5944d055a4eaa066c07510c1032e004838524f207240e6820704da03542df804881933a1c73e82bb1d99031678f909901ea0cca061c1510012478c2d940bf80520e6205ec57f13ed02de41480ad856a0012031c0632859027e49089e8813308fc16d849d093600fa047c5b90a8e023c2a28a090a92285450785a313f1023e297922b01ba15142e08029047e0064046839906ba16e404c858109220f4c0478059097612e41fe881920ca027c29b87650b2627ba04fc9cf140a119c51b40998a8e08fc014852f011a13cc2dc839906ba006491580dd0a8a023e1e9805907fa128c0e088170f46135c08f89bf0a6e273a046c23f0a8a0c34185816126560b6a031c4bd1f6d0166a008a3e80a70e9c10b8000803b17c439d400580c626ec0298011000e00144d7801d0cea13e402c916d134901663289254800b153c00240538a8e0012003c0051372151c002854f0022007402989ad09fe14bc03189bb0d2e00144d785150a4a001c71e8d9302e605948714053800a1054305858b003a00442a789af09f21a5c36289ad0a2a42b478784c709690076002854700b226da002c01d13720d140028053135226ac03189bb0022248c4d6400580a626a400e89b90a7a1b0432789ad0cd626cc2a283b10bde161403189bb0cea26ac20286010d5a26bc25184f722de1efc3e38f1b0f221f5c378879d235644bc18b82e501de064414e84c90e0a0012029c01d1372014c1a240778c9a0d42029c01d137214fc8068063195226ea00ec9ab00a626bc04685450022018c4dd8077136e37d440a86dd102e1ecc40c87330ca219d42078601105a20c4047866506a20dc44d692190a66459c00e85d30bea12dc23f81b0811f018c4dd80771975023602989af011a01dc4db408d80c626ec4d586750f6e26a48c189ac80ef151402c40539356018c4dd808d00223d4440a86dd00ee26a418a82bd00a626da03bc27700c626ec4d5808d00223d4440d86e1102e1e8c40c87330cfe180435680770ba6173c2fa89710c9a0d444d68f4109463d4c7eb87e908a226941728ff280ef018c4dd89ab011a004403b8f50811b26ac4d6806313761ac432d808d135212cc6ad408d80c626ec06e93ad136d01de40a86dd243226b2031c0a70aa226bc4d28019136e156427c80630a2a01b608f8e2524d22e6c45240639fd247dc3c24059815e26b400c8011137626e42dc89b52012205436e8b7100a717044d94051830e062414a404d815a50ec03b807517fd00ce1ad8050804b02e4305858e80370c1c014801b073601c444c823f003208f41bd83df053e053419b900120dd006e1a98347067617042dc8019015e0094175803300362a6c210403393ca27441388a38804b00640198025005202bc026805900c627dc4fa80530d3a25dc9bf89a9068e023a029c01900c627dc30189bf1ec2206c38988150dba00a405789f50002060411e8365070a0e0402985c113de436c297854f0096056c15b4053800626fc34090f5030208f44f3918f01621acc6ba815b03be48140e4805280c743d411e801906ca00a435b918f0b72073c03189d1140e28e405881c51ace02641c083850d1a12946b28d630bbe138c55089ba80c743d411e80290b72073c35b918f00320d940318385070200048b488c10006206440d90170e26014c058890a80a706040bd8d6d1aea05f402988dd19fe2e242b54063847a08e202cc23d06ca0dec4e986b713aa463c862404d803200cc012804d13ca26f43018f611032405c02c404d847a00641b28029010a))) (q (q (ReplayFast.packedGroup 6 0x4dc4f086830bb604ec4018f1b0a9e466c4ea413b93ae037c8c191bb13a604d4088413781be275c32d85590216153c4ea8cb31bea274c40a81350dba44ec4ba41358ab2042c326813513c2037c2dc85c11592277c33689dc826b19d44eb864d06a2337440b8ac9231504ae537854713aa15141cf80dd13c23d4440b87b31e56275a007c0e5001e036202cc059142904961c1800081f703ec93a411b9cce4a3c77d40fd87de02aa07dc54901d31a243a78689024a03a407e812b139a25cc07d811b068e03944d28e9d1012505c4e1411b86ea191484a811a825703a4092868909f213d45bc411b8d22444432283331df238940b581751cca45046c940fd8c8a04aa07dc6910d121452074c0fb06ea00b436a864506ea1a3c3488f570aa6057429580fd212a49e403893a103a2021c07440fb86ea149409286450c7245f41a8811f0aa60dac08d8e1701f602aa098ce9d237625ea097c2f105e601c41a3800482570dd48b0411b82361cf419c41258c8a04948be87df05064394160412586ea1a3c3488351143627140e2836b28e23aa2091c60d03fa24143ed907882431fdc51c411d80362b9a04dc9d10536285425180cb0cb6026c9eb8585147216dc519406d8f0a01b2075c0eb03123d5208dc20721b100ce14f818e800f001c0194059800e016208bc00722e500c600380308083001c0204035800e00d208ac0070c450446003886681a7001c069410f800e1b92086c007116d042e0038b5c8207001c5384101800e2aaa07bc007074103d600389a081e7001c51d40ed800e261a072c007139d038e0038a1e81bf001c4f140d9800e284a068c007146d033e0038a04819b001c4fa40cb800e28fa062c007158902be0038b948153001c2a140a3800e28c204fc0070ce100b60278b63050e0ce420c841b054e00b204ac14d1712456c11b408b809a027a044d06f01162d9a042c347006d0206803918f0b0101e687292f70b01019e00380a280cb3ebc124400b80160992031cf77236901765038a39079a288202bc37b00e1014e43e873d153d0136031942d16ee3c0201cc60d0485008e0d984a11669001e011805706a2001c029867522b2001444d936120660cec393871c8047015c1a88039000e014c33a9159000a008c4bb804d0d3e274a026d159000a00e40298007201a14f44f482c50a3e26fa011c053000e0d5c7a2828d004618fc1cd804d036e3fac99440578072014c0578057196a15fa02bccb504e901360298039015e15fa01cc05300ae00e429e900d0e3a0da401c80570a7a403438e8007012e19a433586768073107401c86f900ae013438e800700a6025c00284df00ba001c008862d12f5013620e80570cd600e4920800700a6004431f8675015e0d2c84a85eb201a0d44026852f22d6206c2a786e10a2a2d4448f856280bb001c02b8097000a19ac0298a0d058a147c4e44039800e015c04b80050cd6107402980af00ca1c74166806706a23fbc1ff948500ea172c01c805d1391019e00886750c0608a4393836706761cd440c906500ce248c29c8a0c80cf10744ff89f912f245340cf8b3280cb001c029801100ae025c002863f069642541a8916910321e1c88389f913820b1428f405d80221b242c28acf0c0237d4491881913ae51e44bd4057a2b2014c8388007000a015c162851f00a6001c7a286c312e60d2c26f89bc80af014c05786c306960b52029c43f0a320cb2003c007113602bc8ac89b726c240cc29f840f06760d5c31e866b1e7e056c38e8985145e07e414c831f0ec241943958f29246e0882003c0af00ae001c6b789e0800f001c3348057015e27842929198800f015c0578a270d6201744f98a1113c2014c2fb853106963d9451783b10a9e28740e384a305f206948ac800680bb02bc4c2405780ae02bc4c286690a7a289c37c805280af4564057843f147a284402b8211062226dc02e8a2f18861efc7a782c70b2d017605789b7087e28f41b4945f203620747ec844880af02bc4f94053815e280c508805313c2226c81389f30cc628bc1a88c152312441a029c0af142245644db829900a627cc9b090330a7e0cec1ab863d0cd63cfc4c28a2f02b607e40d285f1063e1d84832844a80a702bc501843f147a18043568a1122b21074029898506ae2ccc7b282d9145e46d41d987dc80a702bc5018311087e28f48ac89b7058e18aa01bc053010a003416d805d001a00dc837829f0a4a0cda029c037053e00348378337012e4bcc16984dd265500de029800d010a4b2c01b815105b60174292811703e100de02b8053053e0b4414980852232003401b83372146030c16d852500bb1de43a7405780a6053c1c191e32239014e14f82d305ae0cc41828037854206aa006c053006e0204032829f001a0b4c16b8303055e015c0448525278648140d985210b6a007a02bc009070a0b2c7d1400d853e003403c822700ba478c0c1400d801a05340b09000801b025c361806500ae0abc006816100e20e6c02581110c3a163202bc057006e014c2ab4057812e1b0c029803700ca124c248848f00ba01240a6805680bb0a7c87a822680a70a7c1ba9275154a447403886532492190c2f4830500920eac04a4037a4ee014c14f8037066e02a44089253035a037c12f91d880a70204054803700ba038c24e80df01b2039424c923b053e0cdc7e3874f0a86) (ReplayFast.packedGroup 6 0x5c020806d120e001403b80568037005c1a9801b00322ccc031835080af01040368907000a0d8c14d801700ae0d44551876500ce022405380991fba0064507409993d214d404c40a7853619fc25183290a66026604780108113019c33f8a0d13de128c29b8c1080cf196432d8a0c80af01040368907000a005c007823d060e0d4c02b40418112005c036806706a20d9c33f86030e6a205400781150c2a00141a9804106f601ca044c28d002d01ce038803b072d010600b806d00ce0d441b3867f0c061cd440a80410c2a00140d78067001e01b41a883670cfe180c39a88150082004436e88170f4601cc4e6910109b101ce03682cd13922dc426c4067801e04542d580170cfe01b403986cf0176205c40a8005209a1b741a98011002e07f413e800f00da183411b85cd217206ec5e689cd21fe019a039c5ab002e01b405d800506a618343e8818702fd019e3d880bc8083003c08a4017802e003c03380730229005e00b80410126124406f40738082003c036807309b20d0432d9445263a200c78d89cd06d245ea039c97b130a312c4bb4067802e010433f806d2122037424b94050a8e258c1a88089014e1bac1b387c5126e181c8c5898512f213dc4c182f7102d01060078989019601b402094451429010600781171312200c7a789d100da07e408180fe807b128c06c40178212005c01e80ed130a19642e08980807b005c084800f099a01b401e833b022e00c40208111000e00a41b187bb060e000458886450d16085c79d80d300e603ac82e8b89078e23a201ec00f00da019c2e0803d0cb2032c87880e480cf27348788a3c807b28cc87889c8802f0424007806d00ce0d4404c8123007a042c2fa8a3d002e2742091c3510132003c0368031068201fa04cc109001e01b40768973130a026400d811080cf0424007806d0506048c0768973130a262445f8681263a170419d811115362c44033914482470a0c007806d0246045c01880410682170480f80010146206410c821324b5048e03681f90212003c08580cb020228f44e885c105360d84617410ba1e2039408586df10ed0426007806d0d2e045409c80310ca221dc4018129020235cc4e84103801e08d206fc4cd00da001c11f8029011e024c345849b093a075401f835d07360cec2e083fd102a3cbc36e80df01da4dac07240df912227245ba8980814f42441a88367019e03cc8d588170f4650144b180d901121bac27b84ad0c0e0342049c007047e1a8c16d40198d16001a007c06d0126006400780f28127024c1a883770a923dbc266806d014e0e9433d8040814f024c1a884cd00da0d8408f83770a923dbc03683a501be385a049c0a70aa6024a06fc33b067e072c0024093820601b42ac823d099a037c30483a513820cec19f834112f2047c002828d0396434c00080932166041a081c01900da02c42268559047a133408484f90c120e944e6833b0206047c0e580931a890426058844d0ab208f426685151b26049c8c7873d2851037e3448006816b14cc4bd409980222a1480d880f103a46ec7f08a14807b032c07680e50c06447a003c09900da00a4003807f0c1a037c1cf803d016a0264003807f00da037c1cf803d000a17040518019019603941b1913f01d900f62e0803c81bf006406580e506c600a400880df000a44a408485b901da03447ec8819102a405c79787f726d6033c19d8285178a2c4206fc5c101461614072866127de036203fc0190196039434083510036001400c802900da0dec393833b02220e5c0388bef00fd001e00c8099002201b4003835104de006c002875b0c2a14cc40a8a151fc2270a003c0df073e1704003803d860e44a401e82b10a1e042403a8023083d001e3068029000e02d648281230cde02d485c41098ade097448240df8032037c2e08a330bda274404c801100da005c1a8860d02120af484b89f70c92045a084c0190136202200bc01b002e001206fc4cd0132004403680df0216205436e8109025717044e4410b8cfe140a084c5ed00da488415e9097000a26fc0208077803601da06fd01f120e20540028f2f0dba44a45ba84010b820044369856f13022dc44bd409980da023c2a280dd073e08fc0148019011a0e6c19d8099019a27a44fb8bd1137d026611f8029011a0e6c19d80bf06ba170400c808f013217cc06f86590d7a2024401809b1e3646ac0848547138104265e88fbb13f1037e00c89c9146600a411f808f011a28341cd833b17a1026600c86af0196039433f829b013217040514099811e042404c821b01bd0426279891901b1037e2c280dd019a12bc06c406d81be01b400880e10256274c2f9808d01c200a40368011011e04241cf81350216275406f839b0b8216e419d8a57226e277a095c06d0256004209bc4cd023e23da09ac06d002208fc070410b80da151c008410980da039e2a2801081c301b4008854700da004409589e101c2279433a89d52336205436e80df11a2274a070c0a700db03844f2806d00322782036c0e7073e13e434b80e113ca156428a806d1379039e070855113c9038606f855913ae042c32d87a7026e0e7c25184f50f6a03847a080e7098a11ec3d183ad1ea60f1c08489d3081e04d42228975260a44ec3c58803269e2752084c9d7026e0e7c3d380df0cb6156408580e70f463f5c08485f302d6451209bc7a70e3a)) (q (ReplayFast.packedGroup 6 0x5b200ac0830402494c2e680291022016c0128351002200cc791807d03d62fbc53c801500022d843a082411aba08242ae8d92807f0c9c2e6807e80674f0c0ae80330c8608041a68fa3002603ec1028041102200dc01f8693035a3fa42e5408386a60d24034400d864e0032038c003069204c2037c0cf12f20b24501406980321544003800500da01a4325855480d3001c033c0190aa20452003c0190d1a001a032ce671c4e05ac77d40618bea219200fc5b500d2007a023c011016a03b2022c23f05b500ce1a68032806b0d1c006400f801e0df2018cbdf019500be26080ca804f009c1cd402986920ae2012c0250506004c2a2806e804b004c1418291052600240338029072a4dbc0558025010d00a60148013001214940444029805e00a43a780090ef100be014851509ca004c14180090a9e014a013c01300e100961178015072900861ef837a8037055402540138026096441781131eb9004e010801b06fe004c1c18283004a0dec01780f123ea088c8cb402580120dfc001809100360a0c0098383004a4b2c1bd80b71b5900961bf800301220a0c0128105056a004c1bf8383006a0dea012c01b004e00949658dde804f024400d8021126207649658dbe804b009c0b280c1012204fc1bf80211e3a0a0c1c180251b46026c414804500620612022c55d0a4a3782018c71b25d237741468594805f052c7d680610061009e010801b126207a4048837f0006004c1c180091aba0a346b6813f03b2009c1b992cb166a34e415a80451b2600bc5d7809f12a901160a580610009009e0488021003624c46b681d90012357409f828d03d20dfc001801307060114965837b166a34e441482b5266a00bc0138fad1b25011630f89548063009c99a402f9e3a16746c383eb097e259a012d2cb00370a3414183b50122006c0128e0503b201140048df9013a341c063802f181e00c482a861f0e8237e44ab855f0a4a389a018c01b004207a41bf83830526029c30f8e22804b0a0c02d802080370a0c010805b0122006c0ec800916c2024400d81d90506002406b802480370a0c004809100420a4c00d82e100b600960128b60803700c4141809d001202441bf8003008e0ed45d78065114e05a404c80c30c3e006a032c03105060dfc001801306ba09cc4b98343018a02bc0b4916903ee0192018c283013a00240488c0f00420e0c01883b500120084048808303b2016c72540838012343c5d7861f1cc6357404180430042024405683e507d2397c72d83a323cd02b601786e90dde410415593230b2a396a053c3e107da0fa40248e251c3605442ce85c2813b002404e80ac806324c456840218062024400480211c920dfc0538002804302441bf800300420acc0028031851a0dfc001801307060b4414f8029006102ce14f82d0806300c403640ad9f021d0204fc37b04b61e5a010c283013e39bc048895300260dec14980211ac202ec004808501220dfc00192cb0159008602288d31eba02741bc80b31c6611346898e930042058c0178dff23723eb474a409f86fe094c38680d3240a234c6b0819b004e078c0e7802902d237fc096892909de16242da809e81a7094c04d40ad815a36da05dc1691bfd029e15980048137004c1bd40918706026c68c80091ca2029c04e8d7502ca38dc8fa8090813b096496b409187063b6c0048e51013a029c4698d750a4a030476e855d030a1c6482480f91eae4b2c49d84cd1b963b5c1f3809081370e0c0048e510136029c1ea85a71db6157476e83791aea05942928e3681370e0c004809b014f382c7288ae102c6234c71b409b87060dfc00180091ca2031c04e81850e2e410404d821d1cfe07a4108801325962cd44a48829266a4304013812d09d213bc2cd8588813b2be49658ac281374b4c04e8e370106234c6ba40998e5e36b200dc01b1ab9024e78483dd1e1901fe469885080ef2a6c35a406780ee019c1bf8009005604040558525023501de1c4837f001202fc03f807701c101fe1c4837f06760d1c1a4802905060014008835106e245a476988150dba04c4079812f01c901de19d827306fe00241b48e5900ee01fc792815b011302ac015c02b05f901fe14180f480ef0da40a4873303f63d1c0b2824880cf0dfc03b837f2052019c9a140778b6201be149800901fa09fc0598935153d019e074801880c721f48fa80aa80bf151400c40579eae389a020c5df129606a201fc353010a00340db93c30c421254a3381551ca500d641480048037364c2b08d8e8033003c1cf4017801e0e7c346811d000d003e00d800f0aaa003c00d89d100da0d8408f8041007e00d400b800f003202fc26d837a80831a1c036829b001e006c06582f1060e0bb41678004807f047c03683610036003c2669191007e0c1c1c58385021a383201fc03f006a43d47f48009001e133402080db0bc208c4037852d0aae080ca3e404180da0d840208381026d01060048017001e01c487e863b06f500fe0c0806d06c2006c007815b1e6e026c3884035847e1564007801b0196005c10884cd00da15b414680191f76023c2e0809301ba15bc4e8805d1532397475d876509361274002888f007e017c76a401b8036010400b828d003200d47dd807f03fa191a01ac0d10b46033a00dc67f001e01b402b801b000a00d414c865d01de102200dc041002e01dc00d804080af) (q (ReplayFast.packedGroup 6 0x7c1ef80b3029a008a010c013001a2cdc2ac800500d60d0c0238a932199007601282cb070a2bc48658f22802f000c00b8025001a0cec0098019010a009c1cb800505e20d741b9834306a225cc4be9169052e413c8ba4017801a156400980190d92005610087c88007004c0068003002a2cdc2fa80170512003449693831381005e009800d0006005459b85f500321b2400b800522320d1c1a8801f0c064d4c00e8a2e802f004c006800300324dfc1a882070c8d005600685f50026006408e80051156197484493830bf616e44e540038026003400a8547000625f44bc8017130a37d440b941712f5005e009897d0032003408e823f011a00144b980bf06de047c1b985b906a20ea44c140038026006400480dd0005005601f80130032005400b800d002204740028973270201c200bc00913090056006801300321a5c3288009008e1ae44018f1b22da25ca009c0e7001a1b24009801500d2001c03685ab0a221b3c40a86dd0c5204e40d78054802b0034364801512e60024014836506a2458c40a89c30dba2dc40954015801a17d400a80051d3a4dfc4058803101a0d443c38f1b0dc2183410386410a9e26fc4e085350acd0056006811d051627344798a48802700348b688151e5e1b74009806d002a005c00285db000a1b2401a83472232009401b906f00664a1c86583850041005e006916d102a1b7440b87b30ab2197474e804700ee445c2e08984802b00348b688150dba205c826836f0ab2002410081b7102200a408e85b90b9a108c1a880050082197414b82f1061a411412381c513e202940de4013801a1b2418882cd16ea001c4c28015017a42c40094015894a020c188800700d2003416680250d9219341a8819302b63cfc00983bb16e228ba006c02b001a00540aa80a90b7228e420780070cca0d4408e800513a214bc2e0874b14661f344a087bd13124e540cf8810801b00540aa8a3d0a5e2854162800d140e153c00b8a3c801b00540aa8a3d142a0b14297800d002f006443a800900c22622006c01502aa02a42078a3d142a0b14328852f0aaa0024332898906a244ec0fb86050162202c40487330f66005c0068004802f0d4404b829f064a27441b28fcd1471005600a85450a9e00445038a150cb6005c51e82c5005a3f9c4fb402d802a151450a8017147a0b1432d81010a9e281c008840f1776521c2aa86ab001219944c483510bea44ec058880b101a311c6c88f4d0dc213842b1844f1b11005e00a8545020228542a78a070022001c08e89d1000a005c4fb840f1776199408c85b9290e0d441b28a39016207146b58d811a6e43dc0f083270191005e003811d0be6005c6be877b0efa1e04405910700fa00ba00bc3b100bd005600c8a21002a002451e8875131217d40168017002213e44324017805a005451e8651003228843558547140e28f40048a15094613dc00b804d010a00140178031101216d41d789d0802f009400b402d802a28f451080250202151c5038a1500b2128c27b80179152181c5848a38802b00540478100802b28844e88019023e047400b833b0106005401780111016151c80b8a070b72048200bc0570095005600c811d000a19744e882971442285434386ab094644043d086dd22561f9a009c069002e1362006c3db13a100060aa800b0b02151400c800d0002151c0af8fa90026018a007d32b0b010036139800b02aa160400c932b1025002e24b80038016000c2a2800e801715142a3800b009a00541b98155010202e40068a7e802b00942a2854707320554016808d00fe01e2005c7df004a15142a3804d0016014c1cc400b809a151400a82db0fbe0d7403d849d08f6013404280030a8e18640bc86d90096013c0db800b01420d4400284030c06070c0374015804a016a005c04d011e003477d858100160122006c04d011e399c2a285470ab215cc2898051002a37640328e27156e04cc2e083f9011a010a001c03902aa15142a38003009a1604016849d20c60fba001c04d008a00e40aa85450a8e00ac2c080190012000c00683730101003602c8b8280070034193810f0005011601c81550a8a151c015808f008a16e423d805d012500e62a2802b09e600e40658a2113ee285418e805f8b8228ca01cc57502aa15142a3805f0072018c016906710a60062016c02d003100e62b9805f00ea005401c407f94fe418a03ac57502aa151401590fb00b20efa02fc05f0a8a151c53f80b880bf15d401285450032016e04290fb23c2204c3a0405380a62f8c05540438002399c7868edd1c4e3c0c0ef804312d901461df917917050136026857100be00b41c0801a809b15d42bb8571250e519c0289241011501261938b82807f020c001403b8b7a16ec024402b81f6154400c401580560052019c33907020cda00acdf70d9900260048087007e06dc03f80090026020c100801500ea07b47bd4015810e01fc0048013005200542a28f570066204c06d818725fe0354295849514c500ce009835101f6020c01982011e4600ec78f8a791ef60b6c423805b076e049402681071412047c4e140878106006c00a407f810600540af801a801300a40418009002901ce01280728013151c2a2911101f601cc004805280fb00a41a840158bd600a41a8808300660014100881124a6016c2e680150083009404180030002009c04a856b056a) (ReplayFast.packedGroup 4 0x1802b0196002c00380030056032c00480f30cea0034067800f000a056c000818125ee1acc3ef8350800b003c001801101c600ac065800901e619d400680cf0c021cd440b904d000e006c1a380e50bb20012008c545001f002401580110006032c079826901b10036001800d0a9e038a006c0030056032c2a38011001203cc8bd88170f46036488080e48013000c01580cb0b82028c00480e3000e1ab408e800501ca003406791ab102e00f45ce400d800600ac06586ad0b82028c00480e30cfe001c08e800501ca0a5c1af85470022033406c84f5094603dc4024009800600242a780ce8013000c2a284a50d1a036407280070bbe0014008802b0196002407684cb019a16e406891a1081e19941a8400b86de0392004c009000f001c00180668013000c0048201005617ac06580cf01060ae492988110b7204741b283510b9a078407280d1000a02c47f08297038a205c6b28aa7209a34cc15a82468007004c00c800d0d92000c19d80150022151c0aa801b0016056c039837306a222ac8b58819202e003c0c0818703121acc01d890a801f003c01340158026006400686c90ab2005400b8181001a156400180130032007408e8005115619741a1804712fa1ed48c0897a803b156400b90f500260604001833b00320034364801d0042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31825 : (runProg 6 (evenMask 217) (s31825,get4 s31825 0) p31825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h111 h116 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s31825 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1058 117),(R (R Z4854 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5769 u106 106),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2820 53),Z7215,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z175,(R Z4150 u106 106),Z175,Z175⟩,⟨(R u120 Z1212 120),Z5131,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2039,Z6298,Z2039,Z2039⟩,⟨(R u57 Z3012 57),Z7522,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4368 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),Z5298,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2255,Z6734,Z2255,Z2255⟩,⟨Z3415,(R (R Z7811 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z758,(R (R Z4762 u14 14) u78 78),Z758,Z758⟩,⟨(R u96 Z1635 96),(R Z5478 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2506 u128 128),Z7005,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3914 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z4875 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1929,Z5852,Z1929,Z1929⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z7279,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨Z251,Z4206,Z251,Z251⟩,⟨(R u121 Z1270 121),Z5163,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨(R (R Z3078 u52 52) u64 64),Z7588,(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨Z517,Z4510,Z517,Z517⟩,⟨Z1473,Z5339,Z1473,Z1473⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R Z6862 u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3493⟩,⟨⟨Z877,(R (R Z4782 u14 14) u78 78),Z877,Z877⟩,⟨(R u1 Z1666 1),Z5531,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7053,Z2613,Z2613⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4002 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,Z5057,Z1135,Z1135⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u121 Z2936 121),Z7398,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4272,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1313,(R Z5215 u91 91),Z1313,Z1313⟩,⟨Z2154,Z6510,Z2154,Z2154⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R Z7681 u64 64) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4610,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z5398,Z1509,Z1509⟩,⟨Z2388,Z6910,Z2388,Z2388⟩,Z3563⟩,⟨⟨Z926,(R (R (R Z4802 u14 14) u78 78) u91 91),Z926,Z926⟩,⟨(R Z1762 u106 106),Z5571,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7117 u64 64) u128 128),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4038 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1169,Z5085,Z1169,Z1169⟩,⟨Z2007,Z6174,Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z7475,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4326 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,(R Z5258 u106 106),Z1349,Z1349⟩,⟨(R u111 Z2220 111),Z6610,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3337,Z7743,Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4706,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u15 Z1565 15),(R (R Z5444 u91 91) u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2472,(R (R Z6958 u64 64) u128 128),Z2472,Z2472⟩,Z3594⟩,⟨⟨(R u68 Z999 68),(R (R Z4823 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,Z5707,Z1818,Z1818⟩,⟨(R u117 Z2744 117),(R (R Z7169 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),(R Z5781 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7243,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z206 65),Z4170,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1221 120),(R Z5138 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2056 u56 56),Z6318,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3026 121),(R (R Z7530 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4386,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1436,Z5312,Z1436,Z1436⟩,⟨Z2268,Z6781,Z2268,Z2268⟩,⟨Z3422,(R (R Z7829 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4767 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1643 96),(R Z5491 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7018,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3982 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,(R (R Z4887 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1937,Z5868,Z1937,Z1937⟩,⟨(R u57 Z2918 57),Z7295,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4226,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),Z5176,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3101 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4548,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1478,Z5362,Z1478,Z1478⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z6877 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3530⟩,⟨⟨Z895,(R (R Z4787 u14 14) u78 78),Z895,Z895⟩,⟨(R u65 Z1698 65),Z5540,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,Z7071,Z2639,Z2639⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R Z5063 u106 106),Z1153,Z1153⟩,⟨(R Z1975 u118 118),(R (R Z6097 u64 64) u128 128),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2943 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5225 u106 106),Z1328,Z1328⟩,⟨Z2160,Z6534,Z2160,Z2160⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),Z4666,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),Z5407,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6921,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3574⟩,⟨⟨(R Z964 u91 91),(R (R (R Z4807 u14 14) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1770,Z5656,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2710 116) 120),Z7122,(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4044 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1177,(R Z5091 u91 91),Z1177,Z1177⟩,⟨(R u111 Z2011 111),Z6197,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u121 Z2976 121),Z7490,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4342 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨(R u111 Z2228 111),(R (R Z6650 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3352,(R (R Z7758 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z710 15),Z4724,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),(R Z5453 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6964,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3613⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5718,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),Z7180,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1907 117),Z5800,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4182,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5146,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u120 Z2064 120),Z6350,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3037 121),(R (R Z7545 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z469,Z4414,Z469,Z469⟩,⟨Z1447,(R Z5322 u91 91),Z1447,Z1447⟩,⟨Z2285,Z6793,Z2285,Z2285⟩,Z3463⟩,⟨⟨(R u1 Z828 1),(R (R Z4772 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 Z1653 96),(R Z5502 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2560,Z7027,Z2560,Z2560⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3987 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R (R Z4892 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1949,Z5990,Z1949,Z1949⟩,⟨(R u57 Z2926 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4242,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1296,Z5194,Z1296,Z1296⟩,⟨Z2140,Z6462,Z2140,Z2140⟩,⟨Z3158,(R (R Z7642 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z548 4),(R Z4566 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u125 125),(R Z5375 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2359,Z6886,Z2359,Z2359⟩,Z3539⟩,⟨⟨Z911,(R (R Z4792 u14 14) u78 78),Z911,Z911⟩,⟨Z1729,(R Z5549 u106 106),Z1729,Z1729⟩,⟨Z2658,Z7086,Z2658,Z2658⟩,Z3747⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4022 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1158,(R Z5073 u91 91),Z1158,Z1158⟩,⟨Z1984,Z6114,Z1984,Z1984⟩,⟨(R u57 Z2947 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4308,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,Z5232,Z1336,Z1336⟩,⟨Z2204,Z6550,Z2204,Z2204⟩,⟨(R (R Z3235 u47 47) u64 64),Z7699,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4682,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,(R Z5420 u91 91),Z1535,Z1535⟩,⟨(R u111 (R u109 Z2439 109) 111),(R (R Z6931 u64 64) u128 128),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3579⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4812 u14 14) u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R Z5665 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2724 53),Z7131,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4126,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1181,Z5103,Z1181,Z1181⟩,⟨Z2016,Z6214,Z2016,Z2016⟩,⟨(R Z2998 u106 106),(R (R Z7511 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4352 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2239,(R (R Z6685 u64 64) u128 128),Z2239,Z2239⟩,⟨Z3359,Z7771,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4752 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),(R Z5461 u91 91),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 Z2484 111),(R (R Z6981 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3637⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4844 u14 14) u78 78),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u68 Z1851 68),Z5733,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),Z7190,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R (R Z4870 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5841,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z7267,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨Z225,(R Z4194 u91 91),Z225,Z225⟩,⟨(R u57 Z1242 57),(R Z5154 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2072 120),Z6378,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3073 u52 52) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4474 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1469,(R Z5330 u106 106),Z1469,Z1469⟩,⟨(R Z2291 u106 106),(R (R Z6838 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3471⟩,⟨⟨(R u65 Z849 65),(R (R Z4777 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5522 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2585,Z7038,Z2585,Z2585⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3993 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1127 u118 118),(R (R Z4897 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1959,Z6038,Z1959,Z1959⟩,⟨(R u121 Z2930 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4254 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1304,(R Z5208 u91 91),Z1304,Z1304⟩,⟨Z2147,(R (R Z6490 u64 64) u128 128),Z2147,Z2147⟩,⟨(R Z3181 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4578 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u125 125),(R Z5381 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z6900 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,Z3547⟩,⟨⟨Z916,(R (R Z4797 u14 14) u78 78),Z916,Z916⟩,⟨Z1739,Z5566,Z1739,Z1739⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7096,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4028 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1163,(R Z5078 u106 106),Z1163,Z1163⟩,⟨(R Z2002 u47 47),Z6146,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2951 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4314 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R Z5248 u106 106),Z1340,Z1340⟩,⟨Z2213,Z6578,Z2213,Z2213⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z595,Z4692,Z595,Z595⟩,⟨Z1544,(R Z5428 u91 91),Z1544,Z1544⟩,⟨Z2454,Z6940,Z2454,Z2454⟩,Z3586⟩,⟨⟨(R u4 Z978 4),(R (R Z4817 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5679,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7140,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4142,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5108,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2026,Z6254,Z2026,Z2026⟩,⟨(R u57 Z3002 57),Z7516,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,Z5293,Z1409,Z1409⟩,⟨Z2248,Z6716,Z2248,Z2248⟩,⟨Z3378,(R (R Z7790 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4757 u14 14) u78 78),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1594,(R (R Z5470 u91 91) u106 106),Z1594,Z1594⟩,⟨Z2491,Z6997,Z2491,Z2491⟩,Z3651⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1859 68),Z5745,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R Z7201 u64 64) u128 128),Z2806,Z2806⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),(R (R Z4856 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z5772 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z7217,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4151 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5133,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2045,Z6302,Z2045,Z2045⟩,⟨(R u57 Z3013 57),Z7525,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨(R u96 Z1431 96),Z5301,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2259,(R (R Z6747 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3417,(R (R Z7814 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4763 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u96 Z1637 96),(R Z5479 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,(R (R Z7008 u64 64) u128 128),Z2507,Z2507⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3977 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z4883 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨(R u57 Z2914 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z264,Z4210,Z264,Z264⟩,⟨(R u121 Z1271 121),Z5172,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6414,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3086 116),Z7589,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z523,(R Z4516 u106 106),Z523,Z523⟩,⟨Z1474,(R Z5353 u106 106),Z1474,Z1474⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6865,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3495⟩,⟨⟨Z879,(R (R Z4783 u14 14) u78 78),Z879,Z879⟩,⟨(R u65 Z1689 65),(R Z5532 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R (R Z7067 u64 64) u128 128),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4004 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,Z5059,Z1137,Z1137⟩,⟨(R Z1971 u118 118),Z6078,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2937 121),Z7400,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5219 u91 91),Z1315,Z1315⟩,⟨Z2155,Z6513,Z2155,Z2155⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R Z7684 u64 64) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4620,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z5401,Z1518,Z1518⟩,⟨(R (R Z2400 u78 78) u106 106),Z6913,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3566⟩,⟨⟨Z928,(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),Z928,Z928⟩,⟨(R Z1763 u106 106),Z5575,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7118,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4040 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1172,Z5087,Z1172,Z1172⟩,⟨(R u111 Z2008 111),Z6182,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2956 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4328 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1352,Z5261,Z1352,Z1352⟩,⟨(R u111 Z2221 111),(R (R Z6626 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3339,Z7744,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z706 15),Z4707,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1566,(R Z5445 u91 91),Z1566,Z1566⟩,⟨(R (R Z2475 u47 47) u64 64),Z6960,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3595⟩,⟨⟨(R u68 Z1002 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5708 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),Z7175,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z5786 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7247 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z207 65),Z4171,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1222 96),Z5139,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2058,Z6326,Z2058,Z2058⟩,⟨(R u121 Z3027 121),Z7531,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4398,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1438 96),(R Z5313 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,Z6786,Z2274,Z2274⟩,⟨Z3427,(R (R Z7836 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4768 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1644 96),(R Z5493 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3984 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R (R Z4888 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1939,Z5970,Z1939,Z1939⟩,⟨(R u57 Z2920 57),Z7296,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4228,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1288,Z5177,Z1288,Z1288⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7613,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4552,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1479,Z5366,Z1479,Z1479⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z6880 u64 64) u128 128),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,Z3531⟩,⟨⟨Z897,(R (R Z4788 u14 14) u78 78),Z897,Z897⟩,⟨Z1706,(R Z5542 u106 106),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z7072,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,Z5064,Z1155,Z1155⟩,⟨(R Z1976 u118 118),(R (R Z6098 u64 64) u128 128),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2944 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4302,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,Z5226,Z1329,Z1329⟩,⟨Z2161,Z6538,Z2161,Z2161⟩,⟨(R (R Z3232 u47 47) u64 64),Z7692,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4667,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),Z5411,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 Z2432 111),Z6924,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3575⟩,⟨⟨Z966,(R (R (R Z4808 u14 14) u78 78) u91 91),Z966,Z966⟩,⟨Z1773,Z5658,Z1773,Z1773⟩,⟨(R u116 Z2716 116),(R (R Z7127 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4046 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1178,(R (R Z5092 u91 91) u106 106),Z1178,Z1178⟩,⟨(R u111 Z2012 111),Z6206,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u121 Z2977 121),Z7491,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4344 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1363,(R Z5270 u106 106),Z1363,Z1363⟩,⟨(R u111 Z2232 111),Z6654,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3353,Z7759,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z711 15),Z4726,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1570 15),(R (R Z5454 u91 91) u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2480 u64 64),Z6967,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3620⟩,⟨⟨(R u68 Z1010 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5719,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z7181,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1087,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1087,Z1087⟩,⟨(R u117 Z1909 117),Z5814,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),Z7260,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4184,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5148 u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2066 120),Z6358,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3039 121),(R (R Z7556 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4416,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1450,(R Z5325 u91 91),Z1450,Z1450⟩,⟨Z2287,(R (R Z6805 u64 64) u128 128),Z2287,Z2287⟩,Z3465⟩,⟨⟨(R u65 Z840 65),(R (R Z4773 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5507 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2581 u52 52),(R (R Z7030 u64 64) u128 128),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3988 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1124 u118 118),(R (R Z4893 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z6006,Z1954,Z1954⟩,⟨(R u57 Z2927 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4248,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,Z5201,Z1299,Z1299⟩,⟨Z2141,Z6466,Z2141,Z2141⟩,⟨Z3178,(R (R Z7651 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z551 4),(R Z4568 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u125 125),(R Z5376 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2360,Z6888,Z2360,Z2360⟩,Z3540⟩,⟨⟨Z913,(R (R Z4793 u14 14) u78 78),Z913,Z913⟩,⟨Z1734,Z5552,Z1734,Z1734⟩,⟨Z2665,Z7089,Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4023 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨Z1990,Z6122,Z1990,Z1990⟩,⟨(R u57 Z2948 57),Z7449,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4309,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1337,Z5233,Z1337,Z1337⟩,⟨Z2209,Z6554,Z2209,Z2209⟩,⟨(R Z3237 u47 47),(R (R Z7704 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u68 Z589 68),Z4685,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1537 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6934,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3582⟩,⟨⟨Z970,(R (R Z4814 u14 14) u78 78),Z970,Z970⟩,⟨Z1805,(R Z5670 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z7132,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4128,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,Z5104,Z1182,Z1182⟩,⟨(R u111 Z2018 111),Z6215,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2999,Z7512,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z418 65),(R Z4358 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5279,Z1398,Z1398⟩,⟨Z2242,(R (R Z6686 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3373,(R (R Z7775 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1581 96),(R Z5463 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2485 111),Z6987,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3641⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),(R (R Z4846 u14 14) u78 78),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1853 68),Z5736,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,(R (R Z4871 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5842,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u120 (R u116 Z2892 116) 120),(R (R Z7271 u64 64) u128 128),(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨Z228,Z4197,Z228,Z228⟩,⟨(R u57 Z1248 57),(R Z5155 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2073 120),(R (R Z6398 u64 64) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3074 u52 52) u64 64),Z7578,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4490,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1470,Z5331,Z1470,Z1470⟩,⟨(R Z2292 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3472⟩,⟨⟨(R u65 Z851 65),(R (R Z4778 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5523,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u116 Z2601 116),Z7040,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3994 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1128 u118 118),(R (R Z4901 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1961,Z6042,Z1961,Z1961⟩,⟨(R u121 Z2932 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4258,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1305,(R Z5210 u91 91),Z1305,Z1305⟩,⟨Z2148,Z6494,Z2148,Z2148⟩,⟨(R Z3182 u64 64),Z7669,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4582 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨(R u109 Z2376 109),Z6905,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3548⟩,⟨⟨Z917,(R (R Z4798 u14 14) u78 78),Z917,Z917⟩,⟨Z1744,Z5567,Z1744,Z1744⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7097,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4029 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1164,Z5079,Z1164,Z1164⟩,⟨(R Z2003 u47 47),Z6150,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2952 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4316 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1343,Z5251,Z1343,Z1343⟩,⟨(R Z2215 u47 47),Z6581,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3317,(R (R Z7726 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4698,Z599,Z599⟩,⟨(R Z1551 u78 78),(R Z5429 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2465,Z6942,Z2465,Z2465⟩,Z3589⟩,⟨⟨(R u4 Z982 4),(R (R Z4819 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z5693,Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4143,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5113,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R u57 Z3003 57),Z7517,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4365 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1415 u32 32),Z5295,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2250,Z6719,Z2250,Z2250⟩,⟨Z3380,(R (R Z7793 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R (R Z4758 u14 14) u78 78) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5471 u91 91) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2493,(R (R Z7000 u64 64) u128 128),Z2493,Z2493⟩,Z3671⟩,⟨⟨(R u53 Z1038 53),(R (R Z4850 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5752,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2817 53),Z7202,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),(R (R Z4857 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5773 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4154,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u120 Z1218 120),Z5136,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2052,Z6306,Z2052,Z2052⟩,⟨(R u57 Z3014 57),Z7526,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,Z4378,Z440,Z440⟩,⟨(R u96 Z1432 96),Z5302,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2264,Z6751,Z2264,Z2264⟩,⟨Z3418,Z7819,Z3418,Z3418⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4765 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1638 96),(R Z5480 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7011,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z4884 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1933,Z5856,Z1933,Z1933⟩,⟨(R u57 Z2916 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z270,(R Z4214 u106 106),Z270,Z270⟩,⟨(R u121 Z1279 121),Z5173,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6422,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u116 Z3092 116),(R (R Z7596 u64 64) u128 128),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4542,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1475,Z5356,Z1475,Z1475⟩,⟨(R u111 (R u109 Z2325 109) 111),(R (R Z6868 u64 64) u128 128),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3498⟩,⟨⟨Z882,(R (R (R Z4784 u14 14) u78 78) u91 91),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5535,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z7068,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4008 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨(R Z1973 u118 118),Z6081,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2938 121),Z7401,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4278,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R Z5220 u91 91),Z1316,Z1316⟩,⟨Z2157,Z6514,Z2157,Z2157⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),Z7688,(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4656,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5402,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),(R (R Z6916 u64 64) u128 128),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3568⟩,⟨⟨Z935,(R (R (R Z4804 u14 14) u78 78) u91 91),Z935,Z935⟩,⟨(R Z1764 u106 106),Z5586,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 (R u116 Z2705 116) 120),Z7119,(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4041 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1175,(R Z5088 u91 91),Z1175,Z1175⟩,⟨Z2009,Z6186,Z2009,Z2009⟩,⟨(R u121 Z2973 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4330 u91 91) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1353,Z5262,Z1353,Z1353⟩,⟨(R u111 Z2222 111),Z6630,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3341,(R (R Z7747 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z707 15),Z4708,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1567 15),(R Z5447 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6961,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3596⟩,⟨⟨(R u68 Z1004 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5710 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7176,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),Z5796,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7248,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),Z4178,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5141,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u120 Z2059 120),Z6330,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3028 121),Z7533,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z464,Z4402,Z464,Z464⟩,⟨(R u96 Z1439 96),(R Z5315 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2276,Z6787,Z2276,Z2276⟩,⟨Z3428,(R (R Z7839 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z811,(R (R (R Z4769 u14 14) u78 78) u91 91),Z811,Z811⟩,⟨(R u96 Z1646 96),(R Z5497 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7023,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3985 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R (R Z4889 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1942,Z5974,Z1942,Z1942⟩,⟨(R u57 Z2921 57),Z7299,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6450,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7626 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4554 u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1481,Z5371,Z1481,Z1481⟩,⟨(R (R u109 Z2346 109) u125 125),Z6884,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3534⟩,⟨⟨Z901,(R (R (R Z4789 u14 14) u78 78) u106 106),Z901,Z901⟩,⟨Z1712,(R Z5544 u106 106),Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R (R Z7081 u64 64) u128 128),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,Z5066,Z1156,Z1156⟩,⟨Z1977,(R (R Z6099 u64 64) u128 128),Z1977,Z1977⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7433 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z351 4),Z4305,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,Z5228,Z1330,Z1330⟩,⟨Z2189,Z6542,Z2189,Z2189⟩,⟨(R Z3233 u64 64),Z7693,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4668,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,Z5417,Z1531,Z1531⟩,⟨(R u111 Z2433 111),Z6925,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3577⟩,⟨⟨(R Z967 u91 91),(R (R (R Z4810 u14 14) u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z7128,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4048 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1179,(R Z5100 u91 91),Z1179,Z1179⟩,⟨Z2013,Z6210,Z2013,Z2013⟩,⟨(R u121 Z2979 121),Z7492,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4346 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1364,(R Z5275 u106 106),Z1364,Z1364⟩,⟨(R u111 Z2233 111),Z6658,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3355,(R (R Z7762 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z713 15),Z4730,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1571,(R Z5457 u91 91),Z1571,Z1571⟩,⟨(R u111 Z2481 111),(R (R Z6970 u64 64) u128 128),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3633⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R Z4842 u14 14) u78 78),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u4 Z1836 4),Z5723,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z7184,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1088,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1088,Z1088⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5816,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2847 117),Z7261,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4186,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,(R Z5150 u106 106),Z1235,Z1235⟩,⟨(R u120 Z2068 120),Z6362,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3050 u91 91),(R (R Z7560 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4417,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1452,(R Z5326 u91 91),Z1452,Z1452⟩,⟨(R Z2289 u106 106),Z6809,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3467⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5508 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2582 u52 52),(R (R Z7033 u64 64) u128 128),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1125 u118 118),(R (R Z4895 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,(R (R Z6026 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u57 Z2928 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z329 u79 79),Z4250,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1300,Z5206,Z1300,Z1300⟩,⟨Z2143,Z6470,Z2143,Z2143⟩,⟨(R Z3179 u64 64),Z7652,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4570 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u125 125),(R Z5377 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2362,Z6896,Z2362,Z2362⟩,Z3543⟩,⟨⟨Z914,(R (R Z4794 u14 14) u78 78),Z914,Z914⟩,⟨Z1736,Z5553,Z1736,Z1736⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7090,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4024 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,Z5076,Z1161,Z1161⟩,⟨(R Z1998 u47 47),Z6126,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2949 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,Z5234,Z1338,Z1338⟩,⟨(R Z2210 u47 47),(R (R Z6565 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u111 Z3254 111),Z7714,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1539 96),(R Z5424 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u111 Z2444 111),Z6935,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3583⟩,⟨⟨(R u4 Z973 4),(R (R Z4815 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,(R Z5671 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z7133,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4130 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1185,(R Z5105 u106 106),Z1185,Z1185⟩,⟨(R u111 Z2021 111),(R (R Z6229 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3000 57),Z7513,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4361 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,Z5283,Z1403,Z1403⟩,⟨Z2243,(R (R Z6697 u64 64) u128 128),Z2243,Z2243⟩,⟨Z3375,Z7777,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4754 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1583 96),(R (R Z5464 u91 91) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u111 Z2487 111),(R (R Z6991 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3642⟩,⟨⟨Z1023,(R (R Z4847 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5738,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2762 53),Z7194,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R (R Z4873 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1924,Z5845,Z1924,Z1924⟩,⟨(R u120 Z2895 120),Z7273,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4198,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1256,(R Z5156 u106 106),Z1256,Z1256⟩,⟨(R u120 Z2076 120),Z6402,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z3075 u64 64),Z7579,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨Z1471,Z5333,Z1471,Z1471⟩,⟨Z2293,(R (R Z6855 u64 64) u128 128),Z2293,Z2293⟩,Z3488⟩,⟨⟨Z859,(R (R Z4779 u14 14) u78 78),Z859,Z859⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z7048,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3996 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R Z4902 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u121 Z2933 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z334,Z4266,Z334,Z334⟩,⟨Z1310,(R Z5211 u91 91),Z1310,Z1310⟩,⟨Z2149,Z6501,Z2149,Z2149⟩,⟨Z3183,(R (R Z7672 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z561 4),(R Z4584 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u109 Z2377 109),Z6906,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3550⟩,⟨⟨Z922,(R (R (R Z4799 u14 14) u78 78) u91 91),Z922,Z922⟩,⟨(R Z1760 u106 106),Z5569,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 (R u116 Z2699 116) 120),Z7098,(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4030 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1165,Z5081,Z1165,Z1165⟩,⟨Z2004,(R (R Z6166 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u57 Z2953 57),Z7470,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4322 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,Z5252,Z1346,Z1346⟩,⟨(R u111 Z2216 111),(R (R Z6597 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3331,(R (R Z7729 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u109 Z644 109),Z4702,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,(R Z5430 u91 91),Z1553,Z1553⟩,⟨Z2467,(R (R Z6945 u64 64) u128 128),Z2467,Z2467⟩,Z3591⟩,⟨⟨(R u4 Z984 4),(R (R Z4820 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z5700,Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4146,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1210 96),Z5114,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2032,(R (R Z6290 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u57 Z3010 57),Z7518,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4366 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1418,Z5296,Z1418,Z1418⟩,⟨Z2252,Z6725,Z2252,Z2252⟩,⟨Z3412,Z7799,Z3412,Z3412⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4759 u14 14) u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u96 Z1633 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2495,Z7001,Z2495,Z2495⟩,Z3675⟩,⟨⟨(R u117 Z1053 117),(R (R Z4852 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z5759 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z7205,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R (R Z4858 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1883 53),(R Z5777 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7237 u64 64) u128 128),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4166,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1219 96),Z5137,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2055 u56 56),Z6310,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3015 57),Z7527,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z450,(R Z4382 u106 106),Z450,Z450⟩,⟨(R u96 Z1433 96),Z5311,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,(R (R Z6763 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3420,(R (R Z7826 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4766 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1640 96),(R Z5488 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4886 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1935,Z5862,Z1935,Z1935⟩,⟨(R u57 Z2917 57),(R (R Z7289 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4216 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),Z5175,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 Z3098 116),Z7601,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z541 u79 79),Z4544,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1476,Z5358,Z1476,Z1476⟩,⟨(R u111 (R u109 Z2332 109) 111),(R (R Z6873 u64 64) u128 128),(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,Z3527⟩,⟨⟨Z885,(R (R Z4785 u14 14) u78 78),Z885,Z885⟩,⟨(R u65 Z1694 65),Z5536,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2636 u52 52),Z7069,(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,Z5062,Z1151,Z1151⟩,⟨(R Z1974 u118 118),Z6085,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2942 121),Z7404,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R Z5221 u91 91),Z1326,Z1326⟩,⟨Z2159,(R (R Z6530 u64 64) u128 128),Z2159,Z2159⟩,⟨(R (R Z3209 u118 118) u125 125),Z7689,(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R u68 Z577 68),Z4665,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1527 96),Z5406,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6920,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3570⟩,⟨⟨Z938,(R (R (R Z4806 u14 14) u78 78) u91 91),Z938,Z938⟩,⟨Z1765,(R Z5653 u106 106),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7120,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4042 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1176,(R Z5090 u91 91),Z1176,Z1176⟩,⟨Z2010,Z6194,Z2010,Z2010⟩,⟨(R u121 Z2974 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,(R Z4334 u91 91),Z387,Z387⟩,⟨Z1355,Z5265,Z1355,Z1355⟩,⟨Z2225,Z6634,Z2225,Z2225⟩,⟨Z3351,(R (R Z7753 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z708 15),Z4722,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1568,(R Z5452 u91 91),Z1568,Z1568⟩,⟨(R (R Z2478 u47 47) u64 64),Z6962,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3603⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R Z4838 u14 14) u78 78),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u4 Z1827 4),(R Z5715 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),Z7177,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1070,Z1070⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5797,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2843 117),Z7253,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4181,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1224 120),Z5143,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 Z2062 120),(R (R Z6346 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3036 121),(R (R Z7538 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4410,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1444 u91 91),(R (R Z5317 u91 91) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2278,(R (R Z6792 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3462,(R (R Z7845 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4770 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1649 96),(R Z5498 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3986 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,(R (R Z4891 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1945,Z5986,Z1945,Z1945⟩,⟨(R u57 Z2922 57),Z7303,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z281,Z4234,Z281,Z281⟩,⟨Z1294,Z5192,Z1294,Z1294⟩,⟨Z2137,Z6454,Z2137,Z2137⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7629 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R Z4562 u106 106),Z546,Z546⟩,⟨Z1487,Z5372,Z1487,Z1487⟩,⟨Z2348,Z6885,Z2348,Z2348⟩,Z3538⟩,⟨⟨Z908,(R (R Z4790 u14 14) u78 78),Z908,Z908⟩,⟨Z1726,(R Z5545 u106 106),Z1726,Z1726⟩,⟨(R u116 Z2649 116),Z7085,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4016 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1157,Z5072,Z1157,Z1157⟩,⟨Z1978,Z6110,Z1978,Z1978⟩,⟨Z2946,Z7434,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z352 4),Z4306,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2198,Z6546,Z2198,Z2198⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R Z5419 u91 91),Z1533,Z1533⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6928,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3578⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1787,(R Z5663 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z7129,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4122,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1180,(R Z5101 u91 91),Z1180,Z1180⟩,⟨(R u111 Z2014 111),Z6213,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2981 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4350 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1367,(R Z5276 u106 106),Z1367,Z1367⟩,⟨(R u111 Z2234 111),(R (R Z6670 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3357,(R (R Z7765 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4751 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),(R Z5459 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 Z2482 111),Z6977,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3635⟩,⟨⟨(R u68 Z1013 68),(R (R Z4843 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z5732,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1090,(R (R Z4869 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5838,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2848 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4190,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R Z5152 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2070 120),Z6370,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3052,Z7569,Z3052,Z3052⟩⟩,⟨⟨(R Z490 u106 106),Z4418,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1458,Z5329,Z1458,Z1458⟩,⟨(R Z2290 u106 106),(R (R Z6828 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3470⟩,⟨⟨(R u65 Z845 65),(R (R Z4775 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5521,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2583 u52 52),Z7037,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u118 118),(R (R Z4896 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨(R u57 Z2929 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z330,Z4252,Z330,Z330⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨Z2145,Z6474,Z2145,Z2145⟩,⟨(R Z3180 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4572 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u125 125),(R Z5379 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2365,Z6897,Z2365,Z2365⟩,Z3546⟩,⟨⟨Z915,(R (R Z4796 u14 14) u78 78),Z915,Z915⟩,⟨Z1738,Z5557,Z1738,Z1738⟩,⟨(R u116 Z2694 116),(R (R Z7094 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4026 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1162,Z5077,Z1162,Z1162⟩,⟨(R Z2001 u47 47),Z6130,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2950 57),Z7453,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4311,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,Z5247,Z1339,Z1339⟩,⟨(R Z2212 u47 47),(R (R Z6566 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u111 Z3257 111),(R (R Z7717 u64 64) u128 128),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1541 96),(R Z5425 u91 91),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6938,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3585⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5678,Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4134,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),Z5106,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2023 111),Z6234,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z3001 57),Z7514,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4362 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,Z5292,Z1404,Z1404⟩,⟨Z2245,(R (R Z6698 u64 64) u128 128),Z2245,Z2245⟩,⟨Z3376,(R (R Z7786 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R (R Z4756 u14 14) u78 78),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u96 Z1588 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2489 111),Z6996,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3644⟩,⟨⟨(R u53 Z1027 53),(R (R Z4848 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),Z5741,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),Z7198,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3894 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1098,(R (R Z4874 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1928,Z5846,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2904 116) 120),(R (R Z7277 u64 64) u128 128),(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4200,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),Z5162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z6406,Z2078,Z2078⟩,⟨(R Z3076 u52 52),(R (R Z7587 u64 64) u128 128),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u15 Z512 15),Z4508,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1472,Z5338,Z1472,Z1472⟩,⟨(R Z2294 u106 106),Z6856,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3489⟩,⟨⟨Z864,(R (R Z4781 u14 14) u78 78),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5530,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),(R (R Z7052 u64 64) u128 128),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3716⟩⟩,⟨⟨⟨Z88,(R (R Z4001 u14 14) u78 78),Z88,Z88⟩,⟨Z1134,(R (R Z4903 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1965,Z6062,Z1965,Z1965⟩,⟨(R u121 Z2934 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4270,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1311,(R (R Z5212 u91 91) u106 106),Z1311,Z1311⟩,⟨Z2151,Z6502,Z2151,Z2151⟩,⟨(R Z3184 u64 64),(R (R Z7677 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4586 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z5397,Z1507,Z1507⟩,⟨(R u109 Z2382 109),Z6909,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3560⟩,⟨⟨Z924,(R (R (R Z4801 u14 14) u78 78) u91 91),Z924,Z924⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u116 Z2700 116),(R (R Z7106 u64 64) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4032 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1166,Z5083,Z1166,Z1166⟩,⟨(R u111 Z2005 111),Z6170,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2954 57),(R (R Z7473 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4324 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,Z5256,Z1347,Z1347⟩,⟨Z2219,(R (R Z6598 u64 64) u128 128),Z2219,Z2219⟩,⟨Z3335,(R (R Z7740 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u109 Z645 109),Z4704,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1564,(R Z5443 u91 91),Z1564,Z1564⟩,⟨Z2469,Z6946,Z2469,Z2469⟩,Z3593⟩,⟨⟨(R u4 Z987 4),(R (R Z4821 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5701,Z1817,Z1817⟩,⟨(R u117 Z2742 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4147,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1211,Z5127,Z1211,Z1211⟩,⟨Z2035,Z6294,Z2035,Z2035⟩,⟨(R u57 Z3011 57),(R (R Z7521 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4367 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),Z5297,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2254,(R (R Z6730 u64 64) u128 128),Z2254,Z2254⟩,⟨Z3413,(R (R Z7807 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4761 u14 14) u78 78),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u96 Z1634 96),(R Z5476 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2498,Z7004,Z2498,Z2498⟩,Z3677⟩,⟨⟨(R u117 Z1056 117),(R (R Z4853 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z5768 u106 106),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2819 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31825 ok31825)
