import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32868 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3473751) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 1022431474152505358) (lf 13893198019) (lf 13893198019)) (node (lf 1071983720075411622) (lf 999902481436082198) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403029131) (lf 131950455947269) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 1144046255204073516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 15235219512) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 12751994912) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9298194941127789690934) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110882003) (lf 114358605185036) (lf 122610110882003) (lf 122610110882003)) (node (lf 1040507) (lf 999902483717783608) (lf 1040507) (lf 1040507))) (node (node (lf 12684894349) (lf 1008919575154917454) (lf 12684894349) (lf 12684894349)) (node (lf 4765294659) (lf 8412724217184495861838) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 8117540248023215046670) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162407) (lf 14899970140) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1008906378532012076) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 124807321665558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241449) (lf 999913476552523798) (lf 15638241449) (lf 15638241449))) (node (node (lf 13758505101) (lf 117656804573228) (lf 13758505101) (lf 13758505101)) (node (lf 132503030849681) (lf 9298077843139431333934) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573325) (lf 15235334214) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 14899478560) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 819738705199775878) (lf 1144014369970962486) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1515673) (lf 8486430117691059191866) (lf 1515673) (lf 1515673)) (node (lf 6510288969) (lf 8117243010447808053262) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884832141422) (lf 107764756545596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1812127759) (lf 1080981565829988357) (lf 1812127759) (lf 1812127759)) (node (lf 1026930679425286276) (lf 9371954913417183887446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025179345) (lf 7305631310497920057364) (lf 123710025179345) (lf 123710025179345)) (lf 3309873))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 963882476215304236) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 124807321747488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 87971265249306) (lf 1941707) (lf 1941707))) (node (node (lf 927837190347636870) (lf 139647037456428) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12282388643) (lf 9372080992216517935150) (lf 12282388643) (lf 12282388643)) (node (lf 8855378520966094717072) (lf 855762003921321996) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 8560081975002093977638) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805780631) (lf 1035930177937129530) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844155546) (lf 9298185936127558189114) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967005339) (lf 999887087736193038) (lf 14967005339) (lf 14967005339)) (node (lf 3178761) (lf 14497071192) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 1135030260460388448) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 9298194966416557129828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811043) (lf 120956211920916) (lf 811043) (lf 811043)) (lf 3408193))) (node (node (node (lf 1384581) (lf 3416479) (lf 1384581) (lf 1384581)) (node (lf 11142328842871013457958) (lf 1080981565829988396) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 131405666967751) (lf 1022425978204897318) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 91270202834976) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 1080959575597105157) (lf 10805715085) (lf 10805715085)) (node (lf 103366039732372) (lf 8412643139197063512118) (lf 103366039732372) (lf 103366039732372)) (node (lf 7852499033) (lf 87970325725196) (lf 7852499033) (lf 7852499033)) (node (lf 8389566565) (lf 7969840213335401267248) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269899) (lf 1008918475777507404) (lf 1269899) (lf 1269899)) (node (lf 105015844192430) (lf 8855401037858544992332) (lf 105015844192430) (lf 105015844192430)) (node (lf 16980353229) (lf 891817189354029070) (lf 16980353229) (lf 16980353229)) (node (lf 3227925) (lf 114362497499206) (lf 3227925) (lf 3227925))) (node (node (lf 88858040197222780681601030) (lf 1080990363466727526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1022431474018287628) (lf 14564270279) (lf 14564270279)) (node (lf 1062977070778040484) (lf 7305631311597431685142) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 927837185984806956) (lf 3825541157) (lf 3825541157)) (node (lf 1663115) (lf 15234875406) (lf 1663115) (lf 1663115)) (node (lf 13282128667113555558440) (lf 936853186164686870) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 95666571690028) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7527109347266800336942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 15235252284) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 999906880153747488) (lf 8523735087) (lf 8523735087))) (node (node (lf 1243006692703223812) (lf 1035927978913873974) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 828762948696850582) (lf 9372080996614564446262) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311441649815) (lf 5534689832924518449166) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675347516) (lf 12752191544) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14832279693) (lf 1035941173053407310) (lf 14832279693) (lf 14832279693)) (node (lf 13624729795) (lf 9371954909019137376334) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 120955809267726) (lf 53332555800609) (lf 53332555800609)) (lf 3391789))) (node (node (node (lf 106501) (lf 3457383) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 1135007169977434156) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 124809469149206) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 118757322850326) (lf 909421) (lf 909421))) (node (node (lf 5301739535) (lf 125353251864620) (lf 5301739535) (lf 5301739535)) (node (lf 131953275027600) (lf 8265105211006091182126) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353743) (lf 15235416144) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 855780697229885476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963870385950048390) (lf 927843783054671877) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446215706) (lf 8265105217603160948794) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101272279) (lf 6936669404126758780942) (lf 15101272279) (lf 15101272279)) (node (lf 140203773386943) (lf 118759872987196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1318945) (lf 1135024762163740679) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 9298239994716249522262) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709890961569) (lf 101165002326036) (lf 123709890961569) (lf 123709890961569)) (lf 3178809))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 1080976068271767596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1022435873407041568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 101165404979226) (lf 1958059) (lf 1958059))) (node (node (lf 3288473615) (lf 837765197262700590) (lf 3288473615) (lf 3288473615)) (node (lf 12685090995) (lf 8412553067204515938358) (lf 12685090995) (lf 12685090995)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 882809991709884454) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 1135009369000722437) (lf 12416393365) (lf 12416393365)) (node (lf 4094124077) (lf 9298239979323086733370) (lf 4094124077) (lf 4094124077)) (node (lf 122060556288154) (lf 855775198195269646) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 1035953267681312868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9372081021903331885156) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 855768601662275606) (lf 1859747) (lf 1859747)) (lf 3547567))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 1035951066443415596) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 1022418282294476848) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 999895885037305888) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027071633) (lf 1135002772535476270) (lf 14027071633) (lf 14027071633)) (node (lf 30239992635415) (lf 8412679167994082541622) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852498965) (lf 7231916387398939181068) (lf 7852498965) (lf 7852498965)) (node (lf 8523800663) (lf 882809992380973104) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797005) (lf 1026932874287022156) (lf 10805797005) (lf 10805797005)) (node (lf 139650796011694) (lf 8486511192379956658252) (lf 139650796011694) (lf 139650796011694)) (node (lf 15101305037) (lf 122058542530574) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 120959567364166) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 1144040758115811430) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 15234859020) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 999887088273063958) (lf 1892455) (lf 1892455)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 1035923578652311596) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 1022431474555158548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 12751912982) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 102263507337260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 8412553062806469427246) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395921) (lf 124808529952848) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 108862389141536) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 1080963975187660854) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 8412634134196832010298) (lf 3825655833) (lf 3825655833)) (node (lf 122609976533143) (lf 81373390077966) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088509751603462204) (lf 120958627840056) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 990879889287708812) (lf 1135020364117164037) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 6778593349) (lf 9371981930616901648462) (lf 6778593349) (lf 6778593349)) (node (lf 12986944727638820388896) (lf 5903633724897170210836) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359023))) (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 963872580610506796) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323589) (lf 1022431474957811738) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 127553416003606) (lf 892971) (lf 892971))) (node (node (lf 81605370723237347941498886) (lf 131950321729580) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 8855446057362144362542) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1044959922616074328) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 7969840206738331500580) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972893719) (lf 963872583764852794) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 9298122885732774887482) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272217) (lf 8117261024846317568014) (lf 15101272217) (lf 15101272217)) (node (lf 140203706269886) (lf 990899682912469060) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15100813465) (lf 1026943869269082208) (lf 15100813465) (lf 15100813465)) (node (lf 56630687948871) (lf 9298185957018279116896) (lf 56630687948871) (lf 56630687948871)) (node (lf 8302034753247350751392) (lf 103364025614356) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359035))) (node (node (node (lf 79791760605869320014184452) (lf 3506547) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651596) (lf 1008919572671741996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 15235022880) (lf 43435743043599) (lf 43435743043599)) (node (lf 1071986468854513834) (lf 999907979262738458) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 5435957261) (lf 963865983540641797) (lf 5435957261) (lf 5435957261)) (node (lf 12685041813) (lf 9371783759039157452854) (lf 12685041813) (lf 12685041813)) (node (lf 14430134419) (lf 7231799293808627335180) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 12752044070) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 1144016568389681157) (lf 14564139161) (lf 14564139161)) (node (lf 1548475) (lf 8265069198701746569292) (lf 1548475) (lf 1548475)) (node (lf 6510321741) (lf 8117360104038119899150) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 999913479639531588) (lf 3244301) (lf 3244301))) (node (node (lf 15369314469) (lf 1135032458745249797) (lf 15369314469) (lf 15369314469)) (node (lf 7047028807) (lf 9372081028500401651824) (lf 7047028807) (lf 7047028807)) (node (lf 107598678076773038304280644) (lf 999883789738131478) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1035953265466703916) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 1022431476434206768) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 999902482107170848) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 837769595174993974) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 8855446061760190873654) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308438262308438036) (lf 7969840193544191967244) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7986667575) (lf 108863462883376) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845205) (lf 1135019264605519877) (lf 12684845205) (lf 12684845205)) (node (lf 4094042145) (lf 8855464088253328293964) (lf 4094042145) (lf 4094042145)) (node (lf 15101321423) (lf 107761669537806) (lf 15101321423) (lf 15101321423)) (node (lf 3359007) (lf 118761215164496) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 1135039055815114759) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1022407284896333838) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118798886) (lf 855775198732140566) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 837769590141796396) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 1022405086409916438) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145189) (lf 8117459187627968741398) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797121270128132100) (lf 112159246352428) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703081) (lf 9371783754641110941742) (lf 7583703081) (lf 7583703081)) (node (lf 101553310987325458780586000) (lf 15235317828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 999917875270189088) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 1135007170716205110) (lf 5838921751) (lf 5838921751)) (node (lf 1515703) (lf 9371864826031473524794) (lf 1515703) (lf 1515703)) (node (lf 999917878962077846) (lf 855766402102116366) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139104060407996) (lf 1044939579771912252) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 990895282853150860) (lf 1008923973201428566) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125907840311491) (lf 8412724221582542372950) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 82473304375316) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506479))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 1080966172666970156) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 1022408385615937568) (lf 130306155323533) (lf 130306155323533)) (node (lf 614443) (lf 7231844337501482516506) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 138546786959367) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1532083) (lf 9371972905825460846638) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1859806) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 108862657576996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825475609) (lf 1026922976333217797) (lf 3825475609) (lf 3825475609)) (node (lf 105015911276699) (lf 8855446063959214129210) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967087259) (lf 855771899660337166) (lf 14967087259) (lf 14967087259)) (node (lf 3482023) (lf 13289111622) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1080987064931844192) (lf 2886000675) (lf 2886000675)) (node (lf 118211393151171) (lf 9371981940512506298464) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013430876934635680) (lf 107762072190996) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506491))) (node (node (node (lf 1384583) (lf 3187075) (lf 1384583) (lf 1384583)) (node (lf 26941189349415) (lf 1144027563506122796) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920480632667160590) (lf 1044959919126413348) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194637) (lf 120956614574106) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 1026916381478387758) (lf 9731956877) (lf 9731956877)) (node (lf 12416491669) (lf 8855355989767643299894) (lf 12416491669) (lf 12416491669)) (node (lf 6241804357) (lf 855771899526119436) (lf 6241804357) (lf 6241804357)) (node (lf 1859795) (lf 114360350015526) (lf 1859795) (lf 1859795))) (node (node (lf 3959644171) (lf 963882476215304197) (lf 3959644171) (lf 3959644171)) (node (lf 105015911309487) (lf 9371873843126332932172) (lf 105015911309487) (lf 105015911309487)) (node (lf 1567320846489067596) (lf 855787292823355406) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3162383) (lf 120959433146436) (lf 3162383) (lf 3162383))) (node (node (lf 56628540153895) (lf 1144039658134208517) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132933) (lf 6789122477532624715798) (lf 130307766132933) (lf 130307766132933)) (lf 3375437))) (node (node (node (lf 2885787659) (lf 9060057093) (lf 2885787659) (lf 2885787659)) (node (lf 105015105904807) (lf 1080990361923141676) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 11811971120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 936853186835775520) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 927841587856785462) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8855464076158700388406) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788998) (lf 999906878811570188) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1769656) (lf 999920075367219248) (lf 1769656) (lf 1769656))) (node (node (lf 14832607387) (lf 1144026464464650316) (lf 14832607387) (lf 14832607387)) (node (lf 175925887434784) (lf 9372081008709192351820) (lf 175925887434784) (lf 175925887434784)) (node (lf 140202833862863) (lf 108861181181966) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195173) (lf 127557308317776) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707362447494) (lf 1144046255808168048) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893214411) (lf 104463134908430) (lf 13893214411) (lf 13893214411)) (node (lf 1071984270166999238) (lf 8117360108436166410262) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3490133))))) (node (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 819750793317302316) (lf 3825541159) (lf 3825541159)) (node (lf 1695947) (lf 1022435872199081998) (lf 1695947) (lf 1695947)) (node (lf 1908841) (lf 103364159832086) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 138547525812229) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1144052852273938476) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 124807321976892) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 7305793446681575456800) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 1026920777309929477) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 9371981917422762115126) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 999920072951300108) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007675) (lf 8560136028093227171896) (lf 1007675) (lf 1007675))) (node (node (lf 14832377997) (lf 1008919575289135182) (lf 14832377997) (lf 14832377997)) (node (lf 13356277955) (lf 8486511193479468286030) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621446862) (lf 999917874062229518) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3309863) (lf 127558113624156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 1026920777309929516) (lf 15637815465) (lf 15637815465)) (node (lf 100344827885064449117683724) (lf 1022425977131155478) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 114359276273686) (lf 16175145161) (lf 16175145161))) (node (node (lf 918813498284261508) (lf 123154228576300) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 8265069182209072152622) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595533) (lf 1022435876628267088) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 127554087092256) (lf 1974385) (lf 1974385))) (node (node (lf 963853893275631750) (lf 918836583665713157) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 8855364999165921312826) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 999881590177972238) (lf 6510288921) (lf 6510288921)) (node (lf 210015244730486) (lf 108864268189756) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 157232310468622) (lf 1080981567373705302) (lf 157232310468622) (lf 157232310468622)) (node (lf 1026932878448541828) (lf 8486529212276024311894) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179297) (lf 7674566191972782178324) (lf 123710025179297) (lf 123710025179297)) (lf 3408183))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 1008918473160097836) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1022424878290599968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 90170288537626) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 819750798618968110) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 7527109351664846848054) (lf 12282388627) (lf 12282388627)) (node (lf 8855446076609906966672) (lf 7231763265011608305676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 96768163708966) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12416393367) (lf 1080966172666970117) (lf 12416393367) (lf 12416393367)) (node (lf 846779546229620890) (lf 8855473085556978401338) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14966939803) (lf 87970459942926) (lf 14966939803) (lf 14966939803)) (node (lf 3211529) (lf 14765506652) (lf 3211529) (lf 3211529))) (node (node (lf 8338730055520019054755) (lf 1144037459580928096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 9371981942711529554020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 14899380244) (lf 1876195) (lf 1876195)) (lf 3440961))) (node (node (node (lf 1646725) (lf 3441021) (lf 1646725) (lf 1646725)) (node (lf 11142328842871013457934) (lf 1135024762163740716) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858267791) (lf 1022435873809694758) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 7231916398394055458848) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 1080959577006932014) (lf 11879456909) (lf 11879456909)) (node (lf 103366442385556) (lf 8855364996966898057270) (lf 103366442385556) (lf 103366442385556)) (node (lf 6241853461) (lf 7969732107153134878732) (lf 6241853461) (lf 6241853461)) (node (lf 1024117) (lf 999902483180912688) (lf 1024117) (lf 1024117))) (node (node (lf 1532059) (lf 1026932871938015237) (lf 1532059) (lf 1532059)) (node (lf 1144019321196298414) (lf 9298122895628379537484) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1810637) (lf 936853185627815950) (lf 1810637) (lf 1810637)) (node (lf 3277077) (lf 999917877820325958) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120682653817520134) (lf 1135033558256893957) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1022435872064864268) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 7674566193072293806102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 963865983540641836) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1022405086275698708) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 972881983183716374) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624270987) (lf 100064484048940) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 7600896323561772761134) (lf 1450033) (lf 1450033)) (node (lf 53331750412305) (lf 12617474108) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 107762877497376) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220755) (lf 1080963973643681797) (lf 1220755) (lf 1220755)) (node (lf 855784546461073558) (lf 7600977394952135344186) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631495) (lf 5682263785514463297550) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020088513050675216444) (lf 999906881764360248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14832607381) (lf 1080977167783411717) (lf 14832607381) (lf 14832607381)) (node (lf 14161600707) (lf 9298185947122674466894) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 14899331086) (lf 53332555735073) (lf 53332555735073)) (lf 3440941))) (node (node (node (lf 172037) (lf 3506535) (lf 172037) (lf 172037)) (node (lf 3020251171) (lf 1144014369366392876) (lf 3020251171) (lf 3020251171)) (node (lf 112713566560397) (lf 15234940950) (lf 112713566560397) (lf 112713566560397)) (node (lf 893027) (lf 999920073622388758) (lf 893027) (lf 893027))) (node (node (lf 3154239499) (lf 125353386082348) (lf 3154239499) (lf 3154239499)) (node (lf 1080961229026295952) (lf 8855401021365870575662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 990910671921840216) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 7969786163542802956324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 927843786745823290) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 8412679170193105797178) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384969) (lf 855768601125404686) (lf 14564384969) (lf 14564384969)) (node (lf 17114710238) (lf 120958896275516) (lf 17114710238) (lf 17114710238))) (node (node (lf 270361) (lf 1135024762902249558) (lf 270361) (lf 270361)) (node (lf 56630687899719) (lf 9372026971011221946454) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709890896033) (lf 7231970434992514236436) (lf 123709890896033) (lf 123709890896033)) (lf 3211577))) (node (node (node (lf 204817) (lf 3391859) (lf 204817) (lf 204817)) (node (lf 90671650296583557193433100) (lf 1135019264605519916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 1022438072430329888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 103364428267546) (lf 1859787) (lf 1859787))) (node (node (lf 5435957263) (lf 918829990421299246) (lf 5435957263) (lf 5435957263)) (node (lf 12416606373) (lf 8486340043499488362550) (lf 12416606373) (lf 12416606373)) (node (lf 712787) (lf 7231790286609372577804) (lf 712787) (lf 712787)) (node (lf 958515) (lf 891817190964641830) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 14563877013) (lf 14563877013)) (node (lf 8389107771) (lf 9372026955618059157562) (lf 8389107771) (lf 8389107771)) (node (lf 120960373571738) (lf 7674593210272011567118) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326217) (lf 8117459212916736180292) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 1080989262411497477) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 9298240003512342544486) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 7231817313704694988822) (lf 1876069) (lf 1876069)) (lf 3195205))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 1080987063388209196) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 1022420481317765168) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517101) (lf 96767761055776) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 1135002772669693998) (lf 14027202705) (lf 14027202705)) (node (lf 11437512781245968695334) (lf 8855401025763917086774) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12544308438262711205956) (lf 7674638245168773726220) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8523800631) (lf 936853187909517360) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894363) (lf 1035940073541779532) (lf 12684894363) (lf 12684894363)) (node (lf 1144019321196298414) (lf 8855446073854818779212) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16980386013) (lf 12751847438) (lf 16980386013) (lf 16980386013)) (node (lf 3227927) (lf 14899789894) (lf 3227927) (lf 3227927))) (node (node (lf 100617059360931) (lf 1144040758250029158) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 65427989127239) (lf 8560009908611962896406) (lf 65427989127239) (lf 65427989127239)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1080959575597105196) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 1022435872601735188) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404873) (lf 7674728322658879438870) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 102263641554988) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 8486340039101441851438) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418129) (lf 124809066823768) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 8117504229121800667168) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838675991) (lf 1135007169977434117) (lf 5838675991) (lf 5838675991)) (node (lf 1405154423445192728) (lf 8486421110491804434490) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 999917878962176198) (lf 5903633721598635327502) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980476124) (lf 14899675192) (lf 16980476124) (lf 16980476124))) (node (node (lf 990895282853200020) (lf 1135020364721520718) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 6778626117) (lf 9298239990318203011150) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401323098144) (lf 6789077440436839301140) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3408175))) (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 1008908577555300396) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 1022435873004388378) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 6493974574551758274586) (lf 909411) (lf 909411))) (node (node (lf 96216999387275) (lf 131950455947308) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959840803) (lf 9298167915131978907694) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353741) (lf 15235481688) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 103365099356196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214797333) (lf 963872583899070522) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 9371909862027747311674) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905540248) (lf 84671925010446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162371) (lf 122058945577028) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 9371972933313251541088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013431976714764448) (lf 12751896596) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391803))) (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 1026933971449659436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 1022408385884373028) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 108861986488346) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 963865986829303854) (lf 3288604689) (lf 3288604689)) (node (lf 12013838485) (lf 7896125297933001785398) (lf 12013838485) (lf 12013838485)) (node (lf 1728707) (lf 82472767504396) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 107763280150566) (lf 811059) (lf 811059))) (node (node (lf 7969822190145161576596) (lf 1144016568860000314) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 8412643151291691417676) (lf 16980091067) (lf 16980091067)) (node (lf 8389402717) (lf 999895883829346318) (lf 8389402717) (lf 8389402717)) (node (lf 3260685) (lf 114362363281476) (lf 3260685) (lf 3260685))) (node (node (lf 1026913085091496068) (lf 1135032459349426276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1022395190134030348) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280612) (lf 84672461881366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975))) (node (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 1080989262411497516) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297862) (lf 1022435874480783408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 103364830920736) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 837769595309211702) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 9298167919530025418806) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711091220) (lf 103363488743436) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 15638143161) (lf 114361021104176) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832328853) (lf 1135019265209892940) (lf 14832328853) (lf 14832328853)) (node (lf 3825606689) (lf 9298194953222417596492) (lf 3825606689) (lf 3825606689)) (node (lf 17114603743) (lf 7674737325460087685134) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 999920077514702928) (lf 3473695) (lf 3473695))) (node (node (lf 6715398561535624495238) (lf 1135039056553410672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5302231115) (lf 1022408384407977998) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563297027211302) (lf 7305658333195195957270) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 918834384642424876) (lf 11879653541) (lf 11879653541)) (node (lf 59929625468997) (lf 1022408384944848918) (lf 59929625468997) (lf 59929625468997)) (node (lf 132506789388489) (lf 999907978994302998) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887797121270329483268) (lf 113258623778860) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 7600977388355065577518) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 1022435875957178438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 118757993938976) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 1144014369366392837) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 7231799294908138962958) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104060407996) (lf 12752224316) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 2214813719) (lf 1008923973335646294) (lf 2214813719) (lf 2214813719)) (node (lf 125907840344261) (lf 8486511197877514797142) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 5903651739295679725588) (lf 123710025212121) (lf 123710025212121)) (lf 3522863))) (node (node (node (lf 122887) (lf 3375473) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1135009369000722476) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 1022413883174158368) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 7674566195271317061658) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 138547525812268) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466531) (lf 8855473078959908634670) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 1818747) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 120957285662756) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972959257) (lf 1026922978548154426) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 9298167921729048674362) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832787659) (lf 7231844330904412749838) (lf 14832787659) (lf 14832787659)) (node (lf 3514795) (lf 972891881472720976) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1135030259721961477) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 9298240000213807661152) (lf 127007486173379) (lf 127007486173379)) (node (lf 827491) (lf 999913476418306068) (lf 827491) (lf 827491)) (lf 3522875))) (node (node (node (lf 1646727) (lf 3219847) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 1008923970718318636) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 15235055652) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 14899429402) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 1035923578652311557) (lf 10805715087) (lf 10805715087)) (node (lf 103366442500260) (lf 9298077847537477845046) (lf 103366442500260) (lf 103366442500260)) (node (lf 6241804309) (lf 7231844329804901122060) (lf 6241804309) (lf 6241804309)) (node (lf 1859763) (lf 14899527718) (lf 1859763) (lf 1859763))) (node (node (lf 12550627475) (lf 963882476215304199) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 8265105227498765598796) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 999902480899211278) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 14899773508) (lf 3244303) (lf 3244303))) (node (node (lf 56628003266595) (lf 1144039658604183652) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047094345) (lf 1022420478901846028) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132901) (lf 6936696430122569564182) (lf 130307766132901) (lf 130307766132901)) (lf 3440973))) (node (node (node (lf 5033271307) (lf 95666571689989) (lf 5033271307) (lf 5033271307)) (node (lf 105015105904783) (lf 1135033558256893996) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 15235153968) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523751535) (lf 972881983854805024) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 963870384741597238) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9298185933928534933558) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 107761535320076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 15571026104) (lf 120958090969136) (lf 15571026104) (lf 15571026104))) (node (node (lf 10805747853) (lf 1144026464598868044) (lf 10805747853) (lf 10805747853)) (node (lf 175925887369248) (lf 8265105228598277226574) (lf 175925887369248) (lf 175925887369248)) (node (lf 14967038159) (lf 8117504219226196017166) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 999920078051573848) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 1144052852273938437) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 1022425976594284558) (lf 13758980291) (lf 13758980291)) (node (lf 1071984270166999206) (lf 999895884366217238) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3359063))))) (node (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 837765192095219756) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 124809469083662) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243941) (lf 882809990636142614) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 139647037456389) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 8412535048407959912494) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 1022435875286089788) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 7674728328156437577760) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 1026920779524898870) (lf 14161240211) (lf 14161240211)) (node (lf 855785096552530086) (lf 9298239977124063477814) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110881991) (lf 120955675049996) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 103366441533496) (lf 2072701) (lf 2072701))) (node (node (lf 14832607393) (lf 1026933973664432206) (lf 14832607393) (lf 14832607393)) (node (lf 13624713411) (lf 8855446074954330406990) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 118756785979406) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 15571075176) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1035927976698888236) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022435872735952918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145129) (lf 8117540252421261557782) (lf 16175145129) (lf 16175145129))) (node (node (lf 1171471) (lf 123154362794028) (lf 1171471) (lf 1171471)) (node (lf 131953275027624) (lf 8855364992568851546158) (lf 131953275027624) (lf 131953275027624)) (node (lf 123709085573321) (lf 1022438075651555408) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 855775199671664676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026202252887867526) (lf 918836587491065914) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104750433446281258) (lf 9298086856935755857978) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12691792317210438467608) (lf 82472901722126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244730478) (lf 114361826410556) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 157232310435854) (lf 1135024762163740677) (lf 157232310435854) (lf 157232310435854)) (node (lf 1026932878649892996) (lf 9298185951520720978006) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 87970862596116) (lf 123710025113761) (lf 123710025113761)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3506545) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 1026932871938015276) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 1022425977802244128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 91269800181786) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 819750798753185838) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 7600896327959819272246) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906933904) (lf 7674485122781442850828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 101166210285606) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 1080966174076698682) (lf 14563877015) (lf 14563877015)) (node (lf 855786745484361882) (lf 9298194943326812946490) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060556353738) (lf 6125057700878335901710) (lf 122060556353738) (lf 122060556353738)) (node (lf 3227913) (lf 1818814) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 1144037459715145824) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 9298240002412830916708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892579) (lf 6493947550754970746902) (lf 1892579) (lf 1892579)) (lf 3473729))) (node (node (node (lf 1253521) (lf 3473789) (lf 1253521) (lf 1253521)) (node (lf 11142328842871013425166) (lf 1144031961552699436) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131406606508239) (lf 1044959919260631078) (lf 131406606508239) (lf 131406606508239)) (node (lf 8389500973) (lf 7674638256163890004000) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 1080959577141149742) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 9298086854736732602422) (lf 1499191) (lf 1499191)) (node (lf 5973254165) (lf 90169349013516) (lf 5973254165) (lf 5973254165)) (node (lf 958565) (lf 8560136023695180660784) (lf 958565) (lf 958565))) (node (node (lf 12550627467) (lf 1026932874152804428) (lf 12550627467) (lf 12550627467)) (node (lf 139650796044470) (lf 9371909871923351961676) (lf 139650796044470) (lf 139650796044470)) (node (lf 2072797) (lf 972881982646845454) (lf 2072797) (lf 2072797)) (node (lf 3293461) (lf 118760544075846) (lf 3293461) (lf 3293461))) (node (node (lf 88859811120685952352403462) (lf 1135033558861054054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399365) (lf 1022438071088152588) (lf 14027399365) (lf 14027399365)) (node (lf 1044961022799544484) (lf 7969714098252183502870) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1008901980485435436) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 1022413882368851988) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 990896381693231126) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11476885643) (lf 100064618266668) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 7896044228741662457902) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434513) (lf 124807858864198) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 8117459193125526880288) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253525) (lf 1080963975053443126) (lf 1253525) (lf 1253525)) (node (lf 1515577) (lf 7896125300132025040954) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 5903624714399380570126) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050138345532) (lf 114361557975096) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832607373) (lf 1080977169192976462) (lf 14832607373) (lf 14832607373)) (node (lf 8338874188302428700867) (lf 8855473096552094679118) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 127552879132686) (lf 53332287299617) (lf 53332287299617)) (lf 3457325))) (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 918836583665713196) (lf 3959791659) (lf 3959791659)) (node (lf 121509793849485) (lf 1022405086678351898) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007725) (lf 120956346138646) (lf 1007725) (lf 1007725))) (node (node (lf 5301723147) (lf 126450682658821) (lf 5301723147) (lf 5301723147)) (node (lf 131953274978448) (lf 9298122879135705120814) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178595473) (lf 1022438076188426328) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 96768029491236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797335) (lf 927843786880041018) (lf 2214797335) (lf 2214797335)) (node (lf 11585104749883086422042) (lf 8486466146488078221370) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564384921) (lf 7231817309306648477710) (lf 14564384921) (lf 14564384921)) (node (lf 17114710206) (lf 14899707964) (lf 17114710206) (lf 17114710206))) (node (node (lf 6509830169) (lf 1144031961552699397) (lf 6509830169) (lf 6509830169)) (node (lf 56630151012419) (lf 9372081014206750490710) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709622460577) (lf 7969840197942238478356) (lf 123709622460577) (lf 123709622460577)) (lf 3277113))) (node (node (node (lf 335889) (lf 3424627) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 1144026463994478636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 124809469231136) (lf 1695823) (lf 1695823)) (node (lf 1859755) (lf 122058542628890) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 927837185984806917) (lf 2214731789) (lf 2214731789)) (node (lf 12416606357) (lf 8855274924974350483510) (lf 12416606357) (lf 12416606357)) (node (lf 1761491) (lf 5903633720499123699724) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 936853187238428710) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 1135009369000722439) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 122059885199514) (lf 91268994875406) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 11342749859) (lf 1080989263820882020) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 9372026979807314968678) (lf 5436416071) (lf 5436416071)) (node (lf 57731139018789) (lf 7674539171474529533974) (lf 57731139018789) (lf 57731139018789)) (lf 3227973))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 1135030259721961516) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 124807321878576) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177933) (lf 999900283083882528) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252850316) (lf 1144009971790233646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512781245968695318) (lf 9298122883533751631926) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12544200349672228290580) (lf 7969786150348663422988) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7986798679) (lf 12752126000) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832378011) (lf 1080976068271767557) (lf 14832378011) (lf 14832378011)) (node (lf 4094107697) (lf 9298167931624653324364) (lf 4094107697) (lf 4094107697)) (node (lf 16980353229) (lf 7674728318260832927758) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 127556637229126) (lf 3277079) (lf 3277079))) (node (node (lf 127005338427555) (lf 1135039055815114757) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 1022401787338113038) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 87970996813846) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1135002771930857516) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 15234924564) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257865) (lf 8117450180428713984022) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 112155286667269) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 8855274920576303972398) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192777) (lf 15235530942) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 999913477223612448) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691175955) (lf 1135007170581987382) (lf 3691175955) (lf 3691175955)) (node (lf 12416639145) (lf 8855355991966666555450) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 6493929531958414721038) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16980476092) (lf 882809993186279484) (lf 16980476092) (lf 16980476092))) (node (node (lf 990895282853200012) (lf 1135020364855738446) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 97926681079912863791333380) (lf 9372026966613175435342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323032608) (lf 855766402504769556) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440943))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 1026922976333217836) (lf 12550791339) (lf 12550791339)) (node (lf 130306960662733) (lf 15234973722) (lf 130306960662733) (lf 130306960662733)) (node (lf 909355) (lf 6936696432321592819738) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 138546786959365) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959840787) (lf 9371954891426951331886) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 124809469722716) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 12752027684) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 1008908580038639674) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 8412724206189379584058) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967087315) (lf 6493974567954688507918) (lf 14967087315) (lf 14967087315)) (node (lf 3293443) (lf 13154893892) (lf 3293443) (lf 3293443))) (node (node (lf 123156108083344) (lf 1035951068523839584) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217785703672605851654) (lf 8855473106447699329120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 7674728321559367811092) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440955))) (node (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307602444) (lf 1080977167783411756) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920481182758551566) (lf 1022413883442593828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 114359544709146) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 1008901983103090734) (lf 5436088337) (lf 5436088337)) (node (lf 12685090981) (lf 8265060179407863906358) (lf 12685090981) (lf 12685090981)) (node (lf 1728659) (lf 6051252709085342334988) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 108862791794726) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 1144016568994218042) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8855365009061525962828) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 96766553096206) (lf 68725987057741) (lf 68725987057741)) (node (lf 3293453) (lf 118760409858116) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 1135032458745249799) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1022398488668962828) (lf 5973286981) (lf 5973286981)) (node (lf 107598678058756990325784612) (lf 6051252714582900473878) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3293511))) (node (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 131404458762415) (lf 1135032458745249836) (lf 131404458762415) (lf 131404458762415)) (node (lf 8191291231262545068174) (lf 1022438073504071728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366860) (lf 882809991307231264) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1812127763) (lf 918834388602028086) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9371954895824997842998) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 12751831052) (lf 1761367) (lf 1761367)) (node (lf 1900760) (lf 999917876343930928) (lf 1900760) (lf 1900760))) (node (node (lf 12684845197) (lf 1135019264605519879) (lf 12684845197) (lf 12684845197)) (node (lf 1441184869865881632) (lf 9298239989218691383372) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123710025162959) (lf 8117459183229922230286) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490079) (lf 120960238452816) (lf 3490079) (lf 3490079))) (node (node (lf 8486285992611741450374) (lf 1144046255204073477) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214723) (lf 1022413881966198798) (lf 5302214723) (lf 5302214723)) (node (lf 128108608413863) (lf 91269531746326) (lf 128108608413863) (lf 128108608413863)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 927841584031383596) (lf 12416524453) (lf 12416524453)) (node (lf 51132458639373) (lf 1022420479572934678) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388457) (lf 108861718052886) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940491) (lf 113258757996588) (lf 9731940491) (lf 9731940491)) (node (lf 91882494582086001678942224) (lf 7896125293534955274286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 1022438074980466758) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 999920074293477408) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 1144014369836744758) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 8265069188806141919290) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 7305586271203111387150) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 7969876248729490063420) (lf 2089087) (lf 2089087))) (node (node (lf 2214813711) (lf 1026938371845161046) (lf 2214813711) (lf 2214813711)) (node (lf 918844288368394372) (lf 8855446079352376918102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212113) (lf 6789122476433113088020) (lf 123710025212113) (lf 123710025212113)) (lf 3211569))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 1144016568389681196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 1022418281220735008) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958125) (lf 8117288053041151606810) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 139646432804869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 9298239972726016966702) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 15571116136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 14899511332) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5973155865) (lf 1026922978682372154) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844221098) (lf 9371954898024021098554) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832787611) (lf 7674566188674247294990) (lf 14832787611) (lf 14832787611)) (node (lf 3547567) (lf 13960200272) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1135030260326170720) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9372026976508780085344) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 114359142055956) (lf 843875) (lf 843875)) (lf 3350935))) (node (node (node (lf 1187973) (lf 3375485) (lf 1187973) (lf 1187973)) (node (lf 25841409253391) (lf 1026938369496236076) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 1022420480646676518) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 127553684439066) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 1035923580733145134) (lf 11879456911) (lf 11879456911)) (node (lf 103366442500244) (lf 9371864823832450269238) (lf 103366442500244) (lf 103366442500244)) (node (lf 5570600981) (lf 7674566187574735667212) (lf 5570600981) (lf 5570600981)) (node (lf 1728691) (lf 999900284157624368) (lf 1728691) (lf 1728691))) (node (node (lf 1269907) (lf 963882479503720524) (lf 1269907) (lf 1269907)) (node (lf 140200551866543) (lf 8412679180088710447180) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980386013) (lf 103363622961166) (lf 16980386013) (lf 16980386013)) (node (lf 3178773) (lf 127556503011396) (lf 3178773) (lf 3178773))) (node (node (lf 56628540137507) (lf 1144039658738401380) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 124807321583628) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 855771900197208086) (lf 128108474179749) (lf 128108474179749)) (lf 3457357))) (node (node (node (lf 1812062219) (lf 100064618266629) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 1144040757645852716) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092016033906830) (lf 1022420481854636088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 990896382364319776) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 9371972910223507357750) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 108861046964236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 15571026104) (lf 14899609648) (lf 15571026104) (lf 15571026104))) (node (node (lf 12684894357) (lf 963883575726948357) (lf 12684894357) (lf 12684894357)) (node (lf 175925618933792) (lf 8855401038958056620110) (lf 175925618933792) (lf 175925618933792)) (node (lf 17114587351) (lf 999913476015652878) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 120960775323736) (lf 3260709) (lf 3260709))) (node (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 1679563) (lf 891790799799894030) (lf 1679563) (lf 1679563)) (node (lf 8781695141208057757862) (lf 96767089967126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408215))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 918829986595848236) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 1044959917650018318) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 891817189890899990) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 95666437472300) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 8855256906177794457646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843434569) (lf 12617277500) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 8117450185926272122912) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 1035927978779656246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855785096552530070) (lf 9372026953419035902006) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610110881943) (lf 14899314700) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347548) (lf 882809992917844024) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12684796045) (lf 1026933973798649934) (lf 12684796045) (lf 12684796045)) (node (lf 14161584323) (lf 9298167932724164952142) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 999920073085517838) (lf 53332555800657) (lf 53332555800657)) (lf 3375405))) (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1080963973643681836) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1022438071759241238) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 999917874599100438) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3154255887) (lf 125351036813317) (lf 3154255887) (lf 3154255887)) (node (lf 1080961229026295952) (lf 9298086850338686091310) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595529) (lf 124809469624400) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 7305658340891777351716) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386017198214) (lf 918836587625283642) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104750433446281242) (lf 9371873833230728282170) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709622509769) (lf 6493947546356924235790) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884832141422) (lf 8117540273311982485564) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 157231907782670) (lf 1135024762768031830) (lf 157231907782670) (lf 157231907782670)) (node (lf 1630279) (lf 8855473100950141190230) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 96766955749396) (lf 123709890961617) (lf 123709890961617)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 1035940071326973996) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 1022431475360464928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 96767358402586) (lf 1958091) (lf 1958091))) (node (node (lf 2214731791) (lf 837765197128482862) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 8264979114614571089974) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609772716176) (lf 78074720927756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958563) (lf 103365233573926) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 1080966174210916410) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 9371981919621785370682) (lf 1548349) (lf 1548349)) (node (lf 122060556353690) (lf 90169483231246) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260681) (lf 15570813032) (lf 3260681) (lf 3260681))) (node (node (lf 10773096719422698307588) (lf 1035953267547095140) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489704943750) (lf 9372026978707803340900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859779) (lf 6936669408524805292054) (lf 1859779) (lf 1859779)) (lf 3522881))) (node (node (node (lf 1384593) (lf 3506557) (lf 1384593) (lf 1384593)) (node (lf 11142328842320922066958) (lf 1026943867054456876) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609573945487) (lf 15235072038) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 7969786161343779700768) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 1135002771930857477) (lf 11879587985) (lf 11879587985)) (node (lf 31339772698647) (lf 8265105215404137693238) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241689621) (lf 6936723446222775697420) (lf 6241689621) (lf 6241689621)) (node (lf 8523800679) (lf 103365904662576) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 1026932871938015239) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044462) (lf 8412724216084984234060) (lf 139650796044462) (lf 139650796044462)) (node (lf 139103322218701) (lf 990896381156360206) (lf 139103322218701) (lf 139103322218701)) (node (lf 3162391) (lf 999920076843614278) (lf 3162391) (lf 3162391))) (node (node (lf 100617059377319) (lf 1135033558995271782) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 124809469067276) (lf 14564270277) (lf 14564270277)) (node (lf 1062975421309026468) (lf 8117288050842128351254) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 1026916379263352876) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688581) (lf 124807321649172) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257893) (lf 122058542596118) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624369291) (lf 102258474057733) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 8264979110216524578862) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 114361960783952) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 999907979665391648) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1080963973643681799) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 8265060181606887161914) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 855765302590472206) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 118759604551736) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 846764701211852940) (lf 1080977169327194190) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1613893) (lf 9298194954321929224270) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 5682272796012252938260) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522861))) (node (node (node (lf 565253) (lf 3260777) (lf 565253) (lf 565253)) (node (lf 3020251147) (lf 927843783054671916) (lf 3020251147) (lf 3020251147)) (node (lf 121510062301381) (lf 1022420479841370138) (lf 121510062301381) (lf 121510062301381)) (node (lf 893003) (lf 14899396630) (lf 893003) (lf 893003))) (node (node (lf 5301985295) (lf 126452763508780) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 8486511175887282241582) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 124809469689944) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 855787294299750436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 963872580610506757) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 8855401027962940342330) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272265) (lf 7674539167076483022862) (lf 15101272265) (lf 15101272265)) (node (lf 17114579134) (lf 127555966140476) (lf 17114579134) (lf 17114579134))) (node (node (lf 794657) (lf 1144031962157006934) (lf 794657) (lf 794657)) (node (lf 56630687883331) (lf 8855464099248444571744) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714764496) (lf 8117414150532183326740) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309881))) (node (node (node (lf 598033) (lf 3473779) (lf 598033) (lf 598033)) (node (lf 90673421184014633310388236) (lf 963883575726948396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 1044959918857977888) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 12751945754) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 927837189810274350) (lf 3288473613) (lf 3288473613)) (node (lf 12685041829) (lf 9297996782744185028662) (lf 12685041829) (lf 12685041829)) (node (lf 14430134467) (lf 855766401967898636) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 122058542727206) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 1135009369739460666) (lf 14563942553) (lf 14563942553)) (node (lf 8389107757) (lf 7896134317226884448332) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 7305703364793423233038) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8117504248913009967172) (lf 3195149) (lf 3195149))) (node (node (lf 15369281699) (lf 1080989263955099748) (lf 15369281699) (lf 15369281699)) (node (lf 5973286983) (lf 9372081023002843512934) (lf 5973286983) (lf 5973286983)) (node (lf 64328208785445) (lf 8117261029244364079126) (lf 64328208785445) (lf 64328208785445)) (lf 3342661))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 1144037459110920236) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 1022424879364341808) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 101165807632416) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 1144009971924451374) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8412724203990356328502) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063285182484) (lf 96766418878476) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7986798647) (lf 107763951239216) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094669) (lf 1080976069815566412) (lf 10403094669) (lf 10403094669)) (node (lf 4094107681) (lf 9371954907919625748556) (lf 4094107681) (lf 4094107681)) (node (lf 15101321431) (lf 8117450176030667472910) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 999917878491414608) (lf 3326231) (lf 3326231))) (node (node (lf 127005875298467) (lf 1135039056419192944) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798918) (lf 6789149499130388987926) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 1144009971319816236) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 1022401787874983958) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 107762206408726) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887797105876965343236) (lf 112159112134700) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 9297996778346138517550) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192721) (lf 1859774) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 114359947362336) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838659603) (lf 1135007169977434119) (lf 5838659603) (lf 5838659603)) (node (lf 12416639129) (lf 9298077849736501100602) (lf 12416639129) (lf 12416639129)) (node (lf 972895731106496662) (lf 6936651389728249266190) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980345020) (lf 122058542907452) (lf 16980345020) (lf 16980345020))) (node (node (lf 990895282450497676) (lf 1144027564110495822) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125907571876035) (lf 9372081009808703979598) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401054597152) (lf 7674521155976508391444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3457327))) (node (node (node (lf 1613957) (lf 3457387) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 1035930175722176556) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 1022407286104293408) (lf 121510062301325) (lf 121510062301325)) (node (lf 811051) (lf 855771900465643546) (lf 811051) (lf 811051))) (node (node (lf 113811198697611) (lf 138547391594540) (lf 113811198697611) (lf 113811198697611)) (node (lf 1499315) (lf 9298185929530488422446) (lf 1499315) (lf 1499315)) (node (lf 132505178579089) (lf 15235514460) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 107763145932836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893717) (lf 1008908580172857402) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 8486511182484352008250) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967087307) (lf 6936696425724523053070) (lf 14967087307) (lf 14967087307)) (node (lf 3416479) (lf 122059079794758) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 9298194964217533874272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976446263456) (lf 8117450179329202356244) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473723))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1135020364117164076) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758518798) (lf 1022420480512458788) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389533805) (lf 8117540254620284813338) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 1026916379263352837) (lf 5436219409) (lf 5436219409)) (node (lf 12685090965) (lf 8412634131997808754742) (lf 12685090965) (lf 12685090965)) (node (lf 5973368901) (lf 6493974566855176880140) (lf 5973368901) (lf 5973368901)) (node (lf 111830139851395718072385586) (lf 8117504232420335550502) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3959644179) (lf 927853682484691020) (lf 3959644179) (lf 3959644179)) (node (lf 2072765) (lf 9298086866831360507980) (lf 2072765) (lf 2072765)) (node (lf 8389369933) (lf 101164599672846) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 999920076709396548) (lf 3326221) (lf 3326221))) (node (node (lf 56628003282983) (lf 1135032459483644004) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047028805) (lf 1022405085738827788) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 6493974572352735019030) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342663))) (node (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 1144039658134208556) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 124809469362224) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 891817190561988640) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 927841587722567734) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8486529194683838267446) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 8117450174931155845132) (lf 48934106488855) (lf 48934106488855)) (node (lf 1900728) (lf 118759067680816) (lf 1900728) (lf 1900728))) (node (node (lf 14832328845) (lf 1135019265344110668) (lf 14832328845) (lf 14832328845)) (node (lf 175925887434800) (lf 9372026965513663807564) (lf 175925887434800) (lf 175925887434800)) (node (lf 140202833862871) (lf 999907978457432078) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178789) (lf 14899871824) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 1144046255673950320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 1022418280012775438) (lf 5302214667) (lf 5302214667)) (node (lf 131407143297191) (lf 7969786155846221561878) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)))) (node (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 963870381587218476) (lf 15637749925) (lf 15637749925)) (node (lf 59929625468941) (lf 104463671779350) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638241481) (lf 8117504223624242528278) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758472331) (lf 117656670355500) (lf 13758472331) (lf 13758472331)) (node (lf 132503030849705) (lf 8265060175009817395246) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461164236816) (lf 124809469542470) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040714415) (lf 120957017227296) (lf 16040714415) (lf 16040714415))) (node (node (lf 118209782145171) (lf 1144014369366392839) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515689) (lf 8412643141396086767674) (lf 1515689) (lf 1515689)) (node (lf 6510288983) (lf 7674521152677973508110) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884832141422) (lf 8117450201319434911804) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214780943) (lf 1035945571099918422) (lf 2214780943) (lf 2214780943)) (node (lf 8412634141899923931268) (lf 9298167937122211463254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212065) (lf 855771900062990356) (lf 123710025212065) (lf 123710025212065)) (lf 3244337))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 927853678659469356) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629901) (lf 1022420480244023328) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941731) (lf 999887088541499418) (lf 1941731) (lf 1941731))) (node (node (lf 927837190414786694) (lf 139646903238700) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550856883) (lf 9372026949020989390894) (lf 12550856883) (lf 12550856883)) (node (lf 8265082710607389065360) (lf 5903597691702104670220) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 6936768496512700645414) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893333) (lf 1035930177802911802) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221082) (lf 8486529196882861523002) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967005387) (lf 8117288046444081840142) (lf 14967005387) (lf 14967005387)) (node (lf 3383707) (lf 122060287754328) (lf 3383707) (lf 3383707))) (node (node (lf 11476983971) (lf 1135030259721961479) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811075) (lf 118757188632596) (lf 811075) (lf 811075)) (lf 3375425))) (node (node (node (lf 1253509) (lf 3391869) (lf 1253509) (lf 1253509)) (node (lf 11142049619144025096206) (lf 1035945568885194796) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 122609573945543) (lf 124807321796646) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693645) (lf 90170691190816) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 1035923580867362862) (lf 14026940559) (lf 14026940559)) (node (lf 101167016476820) (lf 8265069186607118663734) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241853509) (lf 999887087601975308) (lf 6241853509) (lf 6241853509)) (node (lf 15168323762) (lf 101166881374256) (lf 15168323762) (lf 15168323762))) (node (node (lf 12550627467) (lf 1008918473160097799) (lf 12550627467) (lf 12550627467)) (node (lf 140200551833775) (lf 8486466156383682871372) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843421) (lf 882809990099271694) (lf 1843421) (lf 1843421)) (node (lf 3195157) (lf 8117504250012521594950) (lf 3195157) (lf 3195157))) (node (node (lf 56628540203047) (lf 1080990363332509798) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 1022424876948422668) (lf 14027399367) (lf 14027399367)) (node (lf 1062977070778040516) (lf 7231844335302459260950) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490125))) (node (node (node (lf 9597722763) (lf 112159246352389) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135039055815114796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 124807321944120) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 122058542678048) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 1008906381015384118) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8855473083357955145782) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104419007622332438) (lf 999913475881435148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1024123) (lf 127555160834096) (lf 1024123) (lf 1024123))) (node (node (lf 14832378005) (lf 963883579015348302) (lf 14832378005) (lf 14832378005)) (node (lf 1597507) (lf 9298122896727891165262) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 114358739402766) (lf 17114587343) (lf 17114587343)) (node (lf 3309861) (lf 14899937368) (lf 3309861) (lf 3309861))) (node (node (lf 2751782949) (lf 1144052852273938439) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 936826794463068174) (lf 13758980235) (lf 13758980235)) (node (lf 1044962122311188646) (lf 101165136543766) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fb43a7c85b0e9d440e1b38304a203053c87fc0e700e143f61a7834b112543ee1f586f4a1f30ec44c349b1936226cc03850f78ef21d0a87acfb50f4543ce3a288550fdd1dee42a877aa1e3276c4ee8070a1df037c03850ed9f3e0dda875c15100e143a6116834d0651439e097813d09f54396266838b077d438e185830501fa050c09150e18806409a86fc69b0e61437607481b500da1312832c69d20c9436e34a872ca1671bc485950d981ce06d286bc8570ffd20d633e84830c7620d422950d5902e1fa2869c151044203ac03850d18f921eea867c19d1ca943364218828a197147c7bf50c9851a098a863c3bd0bf1431643587b121871c0439086d10649430642e886d10d61c7a85fcfd710b940be381902ea17b0ec465050bb90c2203a39bc85f0e6e203c84547e190da1f8281ac5bd206942e6340871ea16f037405d50b58c961b642a550b382320bba858c3b10bdd42be1aa81630aca3e4a856c28d06f542ae1fc8440a1530fa4038505d9f220d0c7c982c5058e41723a3c74700a13e46327823904763e4241ac83510c21f8a3d7c80b0f5d429e33686b8a14b20dc31d50a38d1e1caa850c55d0e2d427e08c8e2ea13b0ec46bb509b87623daa84cc6ff0dd21c8a82dc6dd058a0b1c82d854ca12f151c36e8344a12b1cdc42f509389061aaa848c6e10e7f1cfc42e8708a11f08d43285075a0ea1ffa846c7bf06f51c96380872482cb08ec0b28342a11706bc2ca5089877a3e32843c6870e49421637f8665069e0a34386908386f6420642f88610f81205608c8e0e8e771cec40a507f814a068a83ec0fd025141ee33d8fe6a0f3147c27d42a9a04a1e42152c2a900ce0a926f8c11903be37c283bc6891fcd41d642b8870880310142008024a0e71c0438390719f4a41be38086e720db1a04390506b8b7a17ca834c5c50d2e0ef430050678cc61c463718710a0cb0d74396506386be1cb2830c219042617822f1c64b00de086410985e2a0bf17142e481f490671cfc419863aa0bb102482dc407004941661ff83fb0049415e32d886b0e7e20ec82ac2970d51414e81d8870a0a3171c2e48024a09f122479e504d8dd21c7a825c8650fbb210c3ee504988fe11e2823c85f10c220f2822cf9d1075410e33d871e8bc719041fc84010bc5410614b86aa9f4b4094435479b8b7a3e9239ec73d0f351ce63808738a07f17c481ec7952077215c41350398462098281bc229051e09827d1cfa30c7540d61d885f2a06720a442188008e7308a439c50318e4e407c13047398e4e21cc39c8797051a0982817c2b1064940b631c84548bc70e742f1502b828a0482814c4cb09f1409e26685448e3f1c0438f502590da2172811c8430f2d4086380823104ce1c9c80fc797108621ca80ec0c1017e00640328122a03701443d6874790721d1a80cc2c30dbe0404183501787060f0280ac047042a09bc0f95013899a151a808c2b7060d11861ef84610981403e36e8512a01b140436f500b8066052403845f78b8a17dc32850098376074a803c04907120fe41df5005869a3eca801c6710cda189a235c46b07120efa13cc279067606fc11e4f8b9f16400c1e283c308be0e0c220500387ba0f7c2204f8b88d63e2a800c047042e01c27ffc3610d3a0d927fec3fd0ca1142e28586de9ff701241f180709ff33a8c3528e969fef171436f4ff582f60604170477990b61de27f7c0471fdd3fc61098ff09fe705340da4ff1808e06ec0fb4fef83ee003403847d190b21f427f6c4af00e13fae05781a29fd319bc38a4fe78e021bac3934fe587da01c27f1c62b0e1e212642e873f0f62212419286370dad18ae31586310dae0c947f0c84d10ae1ed27dfc5711f7d3f7e03285329fbb132c28f84f89fb714742c94fd9880e0f027ebc86d0f61130e7cc858e897b12f403484c29f1f3e3c2a64fd5890216527e9c7010d1208c43928fb706513f4615c82e09f9f147c2c74fcd8b86177a7e5c3fd0a952e361a78f2c8f672f343d98b8d1f8e2f2a7e4c87706f61f1e39e87c69f8f159438b4fbb87ce1bd27cccf9d10192e363808f9916862e3439f885d0dc63eea7e2c70d0c620c927e1c39900493eee1a58fba9f8313342bd8fbf880615125c6c7010f6221ac39187250da21ba431a8687174e0cb45c681551f7b13342bd8fa9880615327ccc7011f323ea442e873f10d61c8c39286eb0d122bfc1ac8aba9f531c0453c85531f353e6615c8163067d1ece5e687010f662d0c7cc873f10ba0d545e58553068e3ea43864f9990d62f343d98b430e021c8c3928f990dd61a2457f8abb046a0d640b183448f670d1c380835717961ecc42e873f0f6221ac39187250da218d419247b3868e1c047dc886f0e6e1ecc7dd86cb064a08b453c4fbb8aa61c2a7dcc7011f713ece3808fb30e7e21747d587b30e6e21bc7dcc7230e4a1b1431487089f570c9c3658faa9f6f21bc7dac8610f653ece38087b110d60c9c36887229f631334201857b0aca15127d7c5511f5b12042c74fab865218c4384434182c60d027d4c66514f13e9e380868904523e96390863b10de3e8e43088349f430a3434483770e423e7e3df8f9d90da21aa7cdc665069e1c327ccc2bf15fe3e5e37587229f2b1cec43a4f938a961b741a14f918a963e3e26984d500493e362e2869903e218027c5c389078d3e261f983b108a53e1e032806b0559) (ReplayFast.packedGroup 6 0x442446c88dd0cba1b8489f834709ad442637f8033006a442448382b9227e1bac16f8347061a3e844575109a27e0d1c884513f806600d47e851099d92077c1a88ec69d932414370913e9d4b41b40298061001a44ec0f99031006e44b4897805300c200340f98035006e247447689db13d20d8c4a985bb0d0a1bbc0ef8ec91d4a0d2c11885cd205e44242f851438d2212a423d513f920a241c32e84d6a25f0d8489450c5846240ba385c6ff0e1541c60c885370ca140c63088deaa04b1a4425486be9e33184434686ba9e2b0d6c8944ed38e124094862497392e63c62731cf470b9a3cd23f3c8430fcd25ce2e68f14909b06bc1bc479b806600c439fc1990a72063a26ec73f0f61136643487c706ed135e37f90710e110dd676985ed1e9908fe11f86db0f3618444f28603006e44b44e98033006a22dc89d89150dde0b8416f86f305d20d444a542e98dca19842dd8703221a0ac43d887b510da215c40c884d0ba21b5c26e84d7182508fe4b988b70d2608fc3cd861113ca44ec48a82e906ea252c88687bb0f9221dc7314375846a0ae41ba834085d31e6c30889e5227624543778037225a274c4b988b70cc21a4c11f81a90c0616ec836894b0e060ac488687b10f6a1eec43688570f922064406884d10ee40c437c82e90d7e1b9426c5031916e44ec48a906d129644343da8857109a1ec4436881906920ac4381879b0c2227943778037225a274c330860300661bcc81850b985720d1c157894b1fdf1c0c118832486eb05ac1a2423f806a08fc75a8037225a274c3cd860312e622dc11f913b122a0174030805f0c22018c7f786610d2616ec85c86bf06ea252c88687b110da206437285d2a17300dc89689d30f3625cc45b913b0cc218444f285bb05d241b601980350b9f0ae41a882e0847f25cc45b86930f3618444f28603006e44b44e9805f00ba00cc01a806100c644ec48a8fef047e1afc83682df055e0ae437c894b0e0644343d887b50f7621b442b87c91032203442688772172173a731c72d225d173e89d89150dde1984018803709b2173c731824319b5136628e847f0b76174436b906f13fa428c2d089bd09b2166285cd0b9225f41bc4fe50b9a1461684897506da276245430186f30dde22dc330803306ea252c3818349056244343d887b510da215c40c884d206316ec37285d10dae132426e84d70dbe0b246d6437580ba002402982350506194422e80ba847f1e6c30889e5006e44b44e98973116e44ec48a86ef0cc21a4c2dd8033006a1adc11f82df0572252c381910d0f761f2443b82e90e5a41b44fe42e9916e24544a5910d0f6e210c41b822d0e061a4c135865107e218ec3418403132508fe89d89e50c060c3437986e5122a19842dd90b920623a04145891500be002c029826b0ca204841f8823f129608b41a4902f1d4e0dd211fc6ef006600c401a82b920ca0b8436f89fd068e1324380868106ea1f143e1884310ae20a441b884d0be218ec36b823f05d2333285cc6ef0cc216ec2e8881910da1ec4435910d1296419485c89fc92e7452c4b99142a27b192435f497391d200dc89689d300620e4c4b9913d227e11128a5c8e90f3618444f28603006e44b44e985bb2276245481f9149851a22da8a3d0230f6d40c60d789bd0b7215a4818513d87f244f28a2c3d922393f867f086d6a2870184029879b0c2200340fa88e913ca00dc76981df228344ec48a45b78aea16da89fc4a3227b02bc4c9513b806600d489cc2b7227140fe34286ef03be40fc132479190da1e4289cc31905bd1e6e3cd803518b61e6c01b912d13a632642e68cbc98cb07fc632511da23a014289bc23506b20d1289ac051223a026a899c69109521ae2898c05d00c20a8a897c1af137944a6347872ca0630e4c4b94deb8d1a17ea3cdc037225a274c02f805d0016014c3cd89fd21461a3c37a86f70d7216844de81b5035e0c6448a81211bd604642be89a69d4f3f5c3df4deb806a00dc6f58ddf0b9a37523cdc037225a274c3cd89930d221ae425484a30dea3a9c02f80630a653a9e4b98393006e15ec7ad4d458a521bd23cdc79b137a1a1c3808ea70d1a2794373872710e2215c3ff86f50a5235148184ea78f3626f434386b908fe12cc4b983f31d4e114c3f288570ffe1bd4818c51d0a52269c37490289d4f0e9c37a85f90a5227946a2c3b1134d1e6e22685850f361a4c35c805d00c644a425f479b806e44b44e9805d00c222dc3cd89e50d1a0a8c35d479b8cc20024226805300ba02f4474800d00c217a40fa8d450f362454673c3190ded1e6e031800f089a014c2f483c10dce08a43438701006200d40ef879b206209041218ce69a8b1b9c47483470e021bdc1868fa08f371b9c343870103be351475384510f3544b62e1912c904f209c42b87e4a2530ff4894512d8c32177a895c1af1d4144a601880370ac6112240fc843103d449e34085ee8e8b21543a28050893b1274879d0f300a143de02890f7038d449640e885710c5448e0a18070a24309bc0fa476790b21d9a88fc53100e143fe0a690fe9097218442586d68ebf216c3af511d8e9e1d0a88dc3c308f944662989117897601c288ac8570f49444e42b884d0dad201642a88048eb321643ac511186ca0a02887c6e70d0211dc1d3872720a617ba886c22d069240ba885d0b1221343343db51078dda13e481985eea20b)) (q (ReplayFast.packedGroup 6 0x170c2f3445d8086117231dc66922590966023905e81172c1404582590be7180c37b425984b218f45438aeb15fe3db4395857f078a2b8c8bc80af0762019c7788d790c4e03642ed8cfd144e090c75c440f835e421212cc63d15fe2bac37f8a87024e2c1c85d825922d621cc42188290f2e190431e86ed0d0a16f42f983a707622b8c23b80a504ce08a45134259a2e22bfc3768a870d0a1bfc58390bb10e6210c41485bd0bde1fa40eb91730c8218f48588ae3221e20dc435886d10ba206432982590c76103c033917f01b2400c3138ad90bb61554513870d0bc709141208ce4881f1bfc48680710172188403f8af90dc21744383838f0a9e103c2218ad881172bfc57586ed160a049c04585e3160e1a84837887110ae1ffc8ba86030dfa147481485e322e2049c57f8aeb0bc61a848ba85ed1216019c8bd490b824e2bfc57585e30d4245d4107844d121e242c8c283691c223cf4089819f22ee3a042c281b4a30b0da47a284711ad545d68b88a87160e16f48378873108620a437687e903ae1a142f7917303aa11348ba51838b7a1be428e84cb220d45ee0fc917a8bc72bac57f869b078a2b8c1d88f6b0e523ce2045caff160a178c0459171024e2bac5438b070b7a1bb48378873108620a43f481d70d0a17bc8b990b103aa45d6486825922ea2be4310807122fe0da471c80db230306bc740517f8186243c48583691c223cf4089849ca2eb41bc4398843106e21ac43688190b7a1bfc32e86e10ba241cc31d838f0a9e103c1f8844115b145ce1b48f4681171cac2bf8a8715d62bfc1e28ae3015e0ec46bc8ca1011603027b6caeb15fe45d41e28ae307623db26a7c66315b1178e582890d22e645fc7618c7b03f23fc40fd81bf00ce3ab401186511a9e178c1fc8af9073e1734777517f8c0645fc03381f91d8a0dcc730916922f545fe3018aff15d61bb454386850b7a1bfc8bc9175160e42ec4398843105217cc1d3917b03f6006c05c917d880611da8bdc3691da145e65438aeb15fe0f1457180bf015e0ec46bc4d4f950e2bac57f83c515c602fc05783b11a9d1cce3998006a2ef035c24e51758dfa1cac2bc8532a2e745ac582517186d23bb28b5c6030dfa147457f85ed15d61bb454386ff22d62c1c85d916f90e245b642b87ff205145ae37e872b0ae614ca8b4c6fd0e56459e2d18532893b0f3424e5165833a35528b1c0b9011702240458650a2c336340ce8e5ca2bf457c14982971429457e55e828d14fd0e2623d847907120f0a8aec3c30b8e0e2c36f515b8dbe041c8a951598c9a08ec11c86df22af133c2688024a2ab39cc792858d1e51454e326864b012241428a8ce731e0a0dcc7734f958332064c04080a28fd31a042f847278e021a1c22a87271f2a1fa222ec0df08ba453e04580baa23f010c0238282a06317140f89030a237186437a50c78d22171430890c69d933b24885c0490a3142ee34286e70e4d41c61f9848108a93d7678983731d41096e76d825b1b1538e66b5825b1da1379e18e8de686eb0dd47ae45df9f76177a08ec11d1c713b4e00e840522353b2628c851507160f02752c3e107ce0e3273bc52f223d398e0a281430df138f634883f908f138e629685189bcf0c6c0384da38c4a0c6c37b4da19b4634342278da09bbf39dc69c844f1cf126d602280470615260669d8ddf034238e2457ce3d1bce068469f48a38d22128c35f44ad8d2212b435f44a78d22188c25386b88f6316f434286ef0f6116662cc885fa176217a3d8c1df0be11e9637f8ed28e43155c49247098dc219742fbc6ff0e1113762e29030847f3a94349823f0dfe00dc896906d114613743d2893b115208b489d89050dd640bc3dd87c910ee41bc39089c70d0e171430885fb1e32261435c85f904d2116c2fb47a5847e1374752906d006e44b432e86e1227622bc45186ff0cba1b84384885d10da1ec401a803709ae3ad43d286111cc522be45186ff0e12217443687b1006e44b426b91530f4b228c76488af221a24fa26ec23f20da228c01b912d00be0174018803500c2018c89d84dd21461e9449d8905115244343d8886d0f7e15cc4d881b513011e96752823f20da44ec26e90a311461a4c37f805f00ba00c401a865d0dc21e942c281b50e12217442f886d10c21ec43e089b5130200cc0188891056240bc19381af044e05546289070936b00c401a888b130306bc8a7837b04863382451c34f069622423d2c23f0b763a94836913b09ba44a4851869322aa1e94326826b22a21aec30185730afe15f449a88a3136a26044cc910d0dde1a0c88547a5847e3a94836913b09ba428c02f869300ba00cc01887a50db619442a185730a6e06d40c847a5a2764554019803505be0c348ab85730afa24d44cc82b1221a1ed4378811910ae1e9417651578ae6228a8aac57311fd137637f8037225a254c4ed88bf123a0d2c32e86e109ba44328a9c5c522a11e36421878ca2a31a4c30885fb04de3c628a6c031006e45328a7c1af1cbd4536259844a9d4b3a94836913b06c2325a8a5c573036944260d78c50a123168c0da4ea5847e00dc8968ea522121c74029800d00c244ec0f9836320623b4484888d9118e237432e86e10696135a848d091069624fc0ef88f0a1231a2437f8ec90dd6077c39089c710d6197484851099d4a00dc8968053001a018489d81f32062014c030800d03e6) (ReplayFast.packedGroup 6 0x1c4a8bdc0871c7945e604380baa2ef1904389512189420fe423948558dda21cc43890cd21ae215427c86030a3a1bf27d7c08b22422bc457f8faf22ee2bac5788533219545de83e8b0720de21cc86686e71972100c37b86f921c6180c1d388549f5f2bfc5718faf22eb1a74395517395c62bfc57583c5213545c63379036a243448429986f8a2d72b642aa8843144d45a65758af10a66147c2a985631ef944862bd9120a2c717448a7c4eb229b1fe4410512195e22bfc57191211f5f2c1c83788750e763eba89ac555225b198c3834fafa25a2c1437c910f0a3a3ebc56c512d8aa61be428e90e8a24315f457f8ae315d60ec41e2808b0d3a1a0c57881af1d2245a4301918290b3120442c502b880643fa5fec4030aba1512393c0df017d17be2b686730e31022e045847f150e2bfc5fe85ef160e1c9c5718571205544662508ad90c420e9457c902187263d6a5fec08b22322ff483e902a97fb022c88c8af122422c142bd8bfd206e19cc26380e92041449e39d858ea243022c88c8af108fe2a1c57f857b15d615fc583885710ea1cec7e7c5531f9d44665788a87098a2b8c07480df015e06bc6a1510f8ce6441e2b687128c43188437b472790ae21cc3f386e70d0a02bc393845707e20fcc1d88ad915d615bc26687e58ab615122f7c08b150e2bfc86f85ef15c617ce34d85790e5517be57586ed08fe1a1405783b108ae1f9481d85f30bdd43fe2af8544a1632a1c395869b15c602bc6c580bf0182036c00c80871d42048412dce5b033638ba045c08b21622a1c37b90ff0c4e439403382190afa1cac77e869b017e096a87fc6f7150e2444486862100e207e487f80dd0afa1cac6c5869b015e2b8a87fc57d1dfa096c06d8f5ca1d306bc2c950e58446189a871c4cd0a9a1b7c28d81031ed9437e29486f8a17703f409050b78a32144c2688120a163022c5438b0715fe215c439881f2162194c85b8b050cde19cc57c8ad90dca0e4c37b86030ba142de32986410dc641cc2a7855315e2409e2b79026a1632a1c5838aff10ae21d439d90b1216e2c12858c7130df2153c2ae851d21622bc285bcaff150e2c1c42b88750e761be428e852915e2154c858c59303524082852c6e5210f0e4c2e8508584620cb283ec69b0e55022e152808aa0c3037405f502186d24602053c0a720bd0e261c484758c8e11d2045c91101162ff4810503f87060f0a5fec6f90dee180c5758aff150e1a142de903f0c7a194c33786730e56189c56c8a2700ce08a42bf83c515c602fc1d880af10da0fcc5fe8fa3104940fe28e8aeb0d0a1c4c2658fa107622b8c34d872b0b3614ca810d03f150e2c1c5758aff1222022c37685bd206e1904329867315b2289c7d383f315c617cc114885710e6408c34285bd20420294864505f8e661cd281fc911011618f481bc5650e2540ae1b48f44a0431c04887449d8082127280ec029226920d61f988349fc71bfc7f14fc58dfe3f127d5c04322c53b4e0088ed29f4316f48834f9b89724462316c9b521c518ae316862a9f2f1bfc7d54f8b8e023e822efc5c30bbd3e262de903e90db1bb485847398d121ce2430c6892041216e0248f8a90b31a0c7c447e98b7a1fa242bc701217521562de912690a7011c8904851844243fa427c70321d1210e37f8f9a908319fc81b4839808a4072417c7011f2d206e07182ac86531c0c19445d18b761742084c02b021117be2de85ee839300b40e441cb805a072a0e3c02d038d0e560178394813300a404c40958052025204bc029012d026e014809a823700f408d40b1807602c20f1c03f03c5078601f81e083cb00fc0f243b580820ed21dbc041076d0ece02083b28e471c0439145f18b7a17c23c4c8610f11205e430881a8ff721b43fd477190da1dc23bec8390ef91d4e41c87528fa720e441747cd90aa1f323b5c8550ed51d8642a87608f9321543e947a78f921e9a3c7c7c90f1d200e40b88028ff3205c3fc47df902e1f7a3bac8170ee920c642190a4903b210c42047f590ae1fd23e7c85710391ef63de87ce8fe31ef43f847d78f7a1f5a405c80b10611e8640587a08f07202c3c1477f90161dfa3e5c85b0f951cce42c87328f0321643c046d790a61b5a3a5c8510dad1d2642786d680a31d2c02847438e9201423a0c74300a11cd63a08050800f1cd400347bb8f761f2443b871ea02f1c0484343258e060c92196c70306590c9e381832686571c0c19547078dfe1c1a387c6ff0e1d174e2dd85d28bab16ec2ea45d78b76175a7ecc0491fb14026021914e9d4b171c7524f6d808a40aa71ec043216d37ae2e28dea99cb128c71e48a38cda228a487c66d2299242e02490e490d715fc86f48378b864182414c049202d1ffe022907c8f2f1a1c826446b809211aa386c213201109e6046827883e7011c0f941f5808e07d20fbc04703ed07ee02381fa878701241e143c780920f1a1e0c04907810efe02483be878b01241e241f9808e07e20e9c03503a5070e2e481c2871b171c1c640bd808602f2060c043018118062e28600824701140914125808a0492094c0450251049e0228126817f010c05f40b9808602e205dc0430175028e01880a28243011409045e18b8617822f2c5c30bc917fe2e285fe8bfb17142fe45fb8b8a17ea2fcc5c50bf10e7e01b839e873b00dc1ce43a3806e0e8a1d0c03707410e9601b83a48bcf))) (q (q (ReplayFast.packedGroup 6 0x2bac3748af10dc6154c8d485df0cc644d48708865074e207c7fb85f88bbf2bc4575851f0aa6164c7e780d50bd22b642b18f7d0bbe2be432e90e10fee0f341c0849b076a1f243f745df8c1e19c437b85df02a245a28d4c80f101a42547ce90af8e0e18a438f50a58dea17e428e83a709f13fde301860f214a2be2566c6030de92a1e1c9865f0fef1b9426584eb0fee1fcc40f87fb0ba213e430183a70bf120de30787db8bf217fc31e8699106e46a40f947d995c63fdc58386870e021f642b78aeb0f2e21cc3ed8b05221e15748c18ad90e262be41f9865f0c82190c2dd8831144e08b48578acc8fb72b8c7fb8b070fb215bc575879710de425404587db0c1e2be432e86e1232217da3edcae31fee2c1c3ec856f15d61e5c43b87c710de425443890d710e6408c374808b0d0e1bd437b851d061a1b8c26584f909f646441d385f706f217e42ff8631033e1a640ea8267150d1f660458ae31fee2c1c34385c515e2160c26686df0fb62be48d88b05221e1f6456c51b195f219743709191202e46be7d285f6a35b1c1c7d7c85d1f3a1c923edc60f0dea14142fc85ff0c7a1a6441b8fae8fb3197c24083f30aa21b941c984210fb61f643e787e10ba241c42298603015e0e9c54386990bf146ae06f8284a35306ec2f051a787060efa893c555226a12048938866a34b066c27d4ff78ae615f47fb51a38bee468685f83269fef022c7fb8af915c62bac57891a1160a1b8432e851f0aa61c1c433873b21d146868878ad9233f12041f9917f8cbe147c37284cb0aa20e4c27584210fba1fda30ac61522fd3fde3078ff722ff467c37a474b90061d2a2b3c56722fd467e34a83e107de17e28cec1b30b71466629786150de93fde34a860f0dee17e41df838b07063fdc16585e4a2e7066c708516b865e0d9285bce971d22113c6a150b1843207ca7d7c1c103e52bfe07f8e50811742c457f808b094a3ebc297916a95ff2b8c8588faf01162bfc85b8aeb07623dac1f083df22d7157c2d750b7a162022c2978faf00da45cc85b50b1a1622bc47d78aff20fa2c1c837886f212a466c8c5856322d5464e3719134a317154c7c050b195c62bc47d7808b15fe465c1fe90b100da14ac266851521761532858caeb07623dac1f090ca8f7b1ef40284fafa32615c457f919321623ebc5828573231546563378712a327464c5788faf160a022c03680690afe159438b81b5035e3a041aa8364a32742c45758faf160a022c57f8ae307622b8c578910f15b212f42408f6107c245ce1f186f4a16315bc2bd8faf160a022c5718af10a561bd41f6861f07d22be48878ad909020e4c7a94faf9f5e15c457f90b115d63ebc2b98b0720de21cc8668681011614bc2de8ae3076221b430186fd061a2bfc2b98b0720de21dc3e3886f212a14bc3718d4f22e6155c56c84af0b7206a48c951738e0e3da4329866310b62b62858c56f1f5d408674d8e9109ee37b27d7d02115fe2bc48588aeb0a3e15fc583906f10ea1cec7d7502195fe2bc48588aeb0dda022c57183b12042438628f85530dc6132c27c8707212a1ff2858c08b15fe1b8c81085530e0e21747ce857d20de2c1a810c6530cba2be465dc61f0bbd2136338839b1f9920e604380b8871302bc6bb408ba32a21340458839160e0e24582918315f2443c1d2902115b10e2657f906f10ea1dd4437909510e22bac3769173197616f4488840309961b8c6a791131f021524157855702aa457456c84a10b6a0e240d4907e81174654426808b15fe14a48589199160e41bc8708b052306463c37a50e190de425487086e31a9d39460a1812090732bac4268aff20fa45d457183c5150e0ec40578d77107202fc06d91851c363a3c0cd8e50a3333b240a18121216e00841e0519595e221340458aff233245cc83e8b0720de21dc3e3919523372c142b2910f1f02154456c519995e221340458aff21622c1c83788770f8e4654582910f232e1594870519795b22bc457184bd09023dda858d07d22ea2b8c54390b1015e019405f8d8a909b213457f856f15d615cc2b88ae3078a0ec48cb8b0523171574887871315b2194c8c55197a3223ce4791835106c9463e1128626909b022c1868aff15e2463c583906f10ee1f1c8ca8b050aca1c5c1a3884ca32b0c340d7919386f246461a78a26a31f15f45758af115fe15fc57183c5076206bc74890dd1ec2120456c85631ed2443c2a98b04a31b0d441a1518b944e2c1c57586ed0d021c7c43987010b7a2b8c1f9855d10621c5c11683531599462611a833ca30b021c0604f5d9eba3bf2843c65f210d446670884f71e813d96332870e90ab15a42dc408b90aa022c29886f890ab022c578885515d63d9428f8f7f029e44aa7b2c85515d62bc47b29119160e100c8c28b050aca443c3898ad90cde2be41d28551230f0e4c7ac518595fe41bc43a873b10de425443887f50a3e132c7e785530dc611fc83984eb226a194c1c78ad90ac6110288cc57f1ecb21545758af101162bfc57183c5076206bc28f8e91029e3d9242ac8550115437e08d87670e693ebe2a990e890ab14b437c408b95fe2444486808b1f5e46148ba8b0721be2bac8b9906f0d3e100c2658855074e11cc88c84ab00e1353e2a7855b1a9e1c1a86fd0df1f5d46167d78aff0ade15cc2b88aeb160e2b8c83783b1099621528c1c66f23031574389517f8ce6) (ReplayFast.packedGroup 6 0xd6c398531b87fa1512975c4dd1e324c6410a92eaa6331a3430886b8a62f19ac1a987148d8746bc38f46c18d8618f436053158cda12cc35c486d8b7a21b2989c14102454c4636e85350a823e441a2530f8fb2411c82a530d852e31ea985c57d0e614c2608c8e22a60f04646f453058286049a981c865103a1a9a980c0650241416e2a6840920b54bfe2668512a5fb0ef428952fb8a82417297cc3f308a54bde7d29016a5eb3e7483752f38ade404a978c40308e54bbe10d82a2a5db15bc3f2479d841e033c04a829d0e9e1e72975c0eb05454ba638f863506494b9e14b824ca0ab196c82a52e58c1a1a3435c52e3882609427ddc3a507d23eea970c5730e554b7e33d9272a5bb1b2c36286c9222a435c17684fb061a147437c52db87623e8296ccea706ed4b5e15b86dea5ab0a5c1bb52d3837607ca855c4a121554b460a792cf81d206d2966c2bd02160b72965c6050ba14b2618c9010a58f411438f52c582c64b0e26691a8a3df154c8f747b38f662ed2960d2b9028a048c7b682ff8a060bfc36f423f8c4a08fc03852bf897a131c06f847ca57b0f0c1df900724514aee09292b9820203fc36f52b78c7a191c222444b8c02189a21fc44b0c82110a216c43f085a194295ac2c504720d0a3c2c7d70f094ace01480d10e691dbe35886ad0ca111ee3eb876e88eb11d423d47a18e861e8414e52b18b1a3dfa87dc3ed21f54abe07584c6a55b10dc26352ab81ca1312954c06f00d614ca953c14f03694a96155822104461bf2951c585252d4a863a88096a53f0f8c1e2529d8c7a191c223529780da06d2947d12b252e0a5c149917520fa06a49478a08a5371a947c252998c0a0e5294bd17525263bf294ac0e7055601ac0da52938d460a92948c3d10e894a3e351858509123a8486e8f76a51b0adc182528b8d3207c42fd5289841200b401e812f0e8d17662ec83a08e9343343a4526381b2498a3b5c76b0235040e08186dea50f169c299528585ea1b7a941c3010dbd1dfe3bf8754a50317741d0527f88be14441df40018002025a3b2c77f0ec949f61c1903f0c1e0e8293dc075016149e603f80d90175430e7ce8fd7218549de3e087bf1f6a3e7486152758db60c22939c7030d9a49c641887b710e6430a366c6cd0da649be38f926d9f6e0c92935c21d03a549a637185530e15499e0738ff2a15300dc85452658bba0e92931c07f0145498605a8366a4bf08040f1525d899a145292dd0bf22194966519834f167548f61a5923ca4af0d3c5185255a24a1742929c6d10649494617b827d06d132c664d8c630bda32c2927c2f9024d182e3a1880b0c154936332924b8dc617da924c23104c5491e03f80b8a07f0f7481f5245836e071a921c3a10881490613980dd054548fe598923d8692298a91dc0370062111291cc1af0e4a48de7cc8594a46b1bc408c81a52467113c27f5137857e44da918d099155548be0a08126a45b036c05f522b8d2e07bc300476982121d7c3b452298d2e1942913c6890e3d34e60d08d38a43306bc90c522589022d8290cc51f243241e2911c20b0e8d3d963718f64a443147c2c9521f8cbe47ca90ec7530ec5486e07e8122a433164c3fdc7fb1019485e11491d0a42b0c64900521390ea219c39287230c521b1438352119646120458a520f86b61cb2906c34b1f2d482e3ec8a38a4130afc36f52078a3a2b32902c697077a17e2901c6890e49480615b82dca3ff1b8c38550638d3a418a195c631065547f618c86f8a3f70adc18c82daa3f3033404d51f7876211628fac65d0cca29ca8f9c3930bad47c61a882b91a9f353c19f51ef8dc61c1a8f6c35106810cfe1a8833ea3d70ae48ac8340866b0cd436f50b383be42ca8f4c70723cf3e9439151e5a2b20d0a871c69721c5478e3388fcca3c301fc01251df8cca1c1a7c4c0af1f1147763438fe6a3b704641d884fea3b304fc09051d783be098219fc2b9067d475630185faa3a708b41a6902ea3a302bc3458262a39f0ac485951cd83be3b428e5c0af0d1641c23a5c74b09f5472608c86f120f3132c83c51c785620c9a8e2c145024d07e610b81f8a387019426351c185720b72713ce27033e360a8dfc141024146f633883a0a377058c82e51b982c646a28dbc349045a0ca28dac6e90a3e46ce3918f990b2546c61998364a3530ff42b1854aa3370ae436f51978dc6147c8c8c70b21e7217c2c94d4f868608d41b44affa1e6126a575c86f212a1c1a571c65d0dc21c1a3e4c0890181177e2af8f808117177c04587c920ea2c1c2e29197160a2bfc5758ae308061b8c8c890991e8a3cb44378365066642546a7854895c7022c2e287c90bbe2bfc5759075160e2b8c3cb886f212a465c58286e30fb2289a8ccc14d00e11f961fe87e4a32f177c2b38ad901161f2483a91990aba1c5c389866f15f20e941c9835506ca3cca8c5c4a10ab616d257fc4cd0a521b7c28a8aff0df1438e1de84728bbf2bc43e4919b0f92462c0458697089a41d458390e30bbd462e57887c9232e443c5828563231545a637186e90a3e46a42c950e38806171426683bd21c6144a870c387073941d634a872a8fb319941a785f68f931f242b887d89fef21d43914a879f6e1c8a3e4c08b0fb21a5c226857b0afe1f2458347f7a0ea13ea3e4caf115d6147c37485df160a443c56c8551150e2be43378fe90c1e178416a86f68bbf)) (q (ReplayFast.packedGroup 6 0x4f8637e85ad0d81445e25c9116847f188c11f4aeb8cae2baa8d7c657235d02660ff8098a32f154c8cb515d8092457241ac65910691eee37587baa08f195c82353a78cae4f829b9c34926e54bee12c93a68d9b14d497d46338c661b32a06c13128194fbe1f293eea83b04d49b8541b8b864b5a0e3c209038d49f61f4927ca31715c48c547a381c61e8aa0cc4670e4d4e1609f9384a6f316849bc524583fe491299bc145266d4a3618c928c90db1a0c43652e58cd24b9293fc3df24fd49ee062927aa82f086c0e9524f8286493a8fac65723e92ff62b88bfc8fd31b9c3f44853842a214a40dc2211035502e06c940aa5a7084c969430180760c02287c3dd0a1d02f606c80bca7db0f9c9a451a787ba469a414c3dd10511c3601a870c8f771eec8174aeb95d63f9a15ec2bd27d946be8d78fe6a82b3f5c192541387fa158c2a45411a74217e2a07c6290c6249ba31cc2670c721162875c22121d51e8e10d82ac85d7212c3d182eaa02b0bdc80a53bd873a4ef41d0540d89ee03d408d540b80fe49e434f80b8a81301bc03481d30036028aa03c03d02621d12a02cfcd03a5500e037806905461a4c1565401840a17340e4c1b7039102c634882aa8007000c05853ff81be119c8bc53fd8c8211e29fdc5290a314fe634f8476a4cb0fa493253f781ba20e29fac6490c9e11f29f9c74f277d4fc600b83a0a7df00dc072843300e2005c1cf4fe5829e03a4854480b81ca202a047c2231fc90236047808d0ca14fb615d8024a7d7119c06f84bea7d31a441fc93e78cda194287ac2b105de43d4192415b82be056c82853e584ee4f8e06e8faa88430fcc2105047852e1f6482386aaa7c30a4c354428787be0f0213fc2870c9209fa131c67f04c54f7e307928aa7bb2b4454c8f8d168d4f6e43b8724a7b315242a584cd0b054f4e0a093d3024613542a253d7a37a111a221c443088e19c42875189857e4622965c65525953e668218f990b2d4f5606d9178a7a705049e8d36b2436152a7b1c4cd0afa15126c1cd831ede113c7b153cfa6d61b7a9e6c51102454f2e0a182f9024140fe23a903f2742401c34b8478a7930e749d0838508e54f1e3a79398a78b172c1d0480b8866028a304c80b0c11040e0828102a78710649dfc075277d4f06035806703694efe0628096a77b19c42f053bb87c201c29dcc5a50369118e1ef8463077d4ede2379278a76b1d1c4038524a7671f5c02853a981be4ea29d8c6a30979459e1f0814f0a0a459a9d7c751012e4eb6205839ca75701dc068911d27394ea623180baa6eb0fbc9ba447b823611ec1db5375829e4dd29d3c01f03e60b0c36f53a587d20e829d1c3e307854e861c183dd07394e7e1f38532a73b034420b8096a737034420c8096a73301dc04b5397879a0eca9cac22500e14e4e0a7939181b606d29c7c64108f94e3630c86690d754e2e95c8122a713113424c538787c20efa9c2c0f702450bc617886de9ff7087c7fd529180824a429c1c00b002601c29c0c009002201c2165c2cb0dbd1fb695c936e80031fbc3f687610e9e0004084537f859a1b7a9bec4ab1ced021634b85fa8107020c0428650a6f7141c9bb537987d605142838532a5030fa49405377828a486a9bac03101c201c29b9c22d218516062c0907c8eff19a4899427784da09dc328409981321dfc922537181e6042212ac06500da131433684be8497092c3188254a6df05142838122a6db06dc01f87410e861de43c181c7051a07820f1c78303c54dae286810102454da62369008a6cf03f47b6536588de0efa7efc0691fbd4d8e0ff81b703954d86112821d0bc14d7e2379178a6bb131425f866d08914d6e1ee846f234d3f960758fe498d331a4635837318f931a61b7837118d14d66022804724e94d5e0638c0098cb105c068809a98b304d40844c5398a6319462c535581b2491a9a9c0770129314e105820518a543de0db90f697c3033406a8be0817b01fc05e534587c24d129a8c6b7231d310e2e68c429847010401e8c22a69f1b642e285c70a2e145422f83c0a67f4d3c625933f18914d3e9a7858d0b1632b29a7cca50b12328a8b1c65f0726458a9a6cc9909ca32ca9a5c46724f14d262e185c707414d1e2e185c5231e4394657480b90161d0a9a2c5c50b8e14141e15343861a0dda9a0ccb319521634628533f8b0e311a99ec86f1f6a0c9a99dc5c30b8a016c02c8626a673170c2e289b7136618144dc52ad81ca4ab299bc6db0b8a17240358151266b07d41844caf98a232041b98c7a9853327c65784f718514cce2e185c500da01ac313432b90ca217440e8fd706561a9a998c3ed0d6e4cbe07584c4a65b05840ae8024860300f41808d24a57718f432182848a1f0e0c1d04301807e35340208d791812143c0a2850907c24aec022830105f61bdc2fa915ca653100c23c450fa652350c0a08c090a1e406695c81208a1f4ca46a18141007e35340208d7918120c0c18082fb2032143c0915329807e353499483031ad54ca60208d7918124ca495c81290a1f143c36f5329807e353499680411af20c040e0932903ed4cb610a82171aaa0dcc6ab532b842e07da994c5f50de94a0e9418120867b0b1411c833ca163180485885f8a64f179c10f8fcc9537123c2448a9aa64b058c2b1905ca6471ad43578650a6430ff42ad8548a0b71b7482d531f8c9e08e411d8f8ea63b) (q (ReplayFast.packedGroup 6 0x48ee3368037006253ac91d55778cae1c1a9d9c67b0d0e2e129cbd3b3272d55d611687baaae7153c8ca506ba57204a2400d06b100144b68968fa50f2d2bae33d8aea906708c44195571845a0d34aa590bf06493f1e1aa8fc6aadf1c0c116946b87e651aaab6c3bd25fa4d9c28d556b82aa468a857c863215d55a633d904caacf15847e055658e1a0c22937c689046249baab1c3570e350a163278284aac33f5c40c555fa616191c7b148338d160fcc419555d8d2619b4a76555b869a54c47b255599f8205b47de55578ac64c6aaaac6691f99554e36e82c3080e1532aa8c16108121532aa7c6870e3d55361fe8f62aa970d34926554981b602eaaa3cb6d170e120c5dd55458aae44b2aa1c57d28ed0b0e16082c2aa833d8ca9fc64729e954f606f8838aa035404a7a83332a77191ca9355398afa428aa9bd5011ffe53d2a9ad3730f0d54ce3358712aa6342fc427552f8d0e5442a2fd4d328bd0b3e16786deaa5b0f94239552b9f6a53147d155298a8a05e42a651d784520a348eb5527899a15f42a655258c9e152aa91c1631f79548601a803305c12dee2418b7aaa130a3490b54118d1a1834a088fcca9cb5394535828d156137066e08f7d09ca3d6292cd50924b1547e15c951d82c6353aa8dc69109461af2319c7010c6550a6a079428a083196c8205517a0de2e6aa4ed0b5293a152a974c16328251b5e34495168c6f19ec32b86c28c6718cc36b911321a221c497446338c6e18caa8cc3512311545e3438aa2aa2b05d4223508f8d26423aa89cf291e4213946d855118cca0d3c361550f87d24d2228cc3e30a31543678883731df5542e10a82a299cb228c1398ce4aa130d2ca83c34914d9541634e908e867f058c19f550387fa158c7b155018afa1cbaa7fc57f20f953ee33994faa9fb0d4499254fb8ada1c661aa8718a9f346541d054f782c63e42a7ac57d0e5553ce0578d5ca9e3183435e531d857e4c741ad89b5262153be265862aa9db0ff42b191a9216a527626984d5293a194291dc063006e00c402e935d24753ff633684a31ff939f66b38e0d033e39f2a75c4a307f21112a74c3e50749539e3318b66a9cb0a5c1498a0ca9c706bc1bd50e98a9e43a218bc2b7021a0c5c16e54e18d2a17e2a31c29328c5537e1ab9498a9bb0f9c1d254db903a204aa6cc83d1076211c7da879129af1f1ca4954d5852619fc35554d3806e00d42f3546f835e0df2a2fd45f28dd534626a91a8a99f12cc336855b299b0ff4223505f82c608d4a5d48498d260da21d6c3ad20bd12be22384af089118ae1a586ff05621bc431588490bed3f8e15886e31fc5532e15c9159297553261c9860309d61474a5e54c7857a1b7aa1bc2b706324b249c282dea84f509ca1b9430a98b18dc36983248eab0c4c3aa80969fc7132c7f154c38e661d32a60c52924b952fe08781d5061552f618c86fa872b17341ca52338a6214a409241a782321bc491981a6a9770ae48c654b987b61d123d7c39308411d563d78754a96f0f549da54b5869e28f2a59c03f00760992a58d0bf0fb1406e80d83129fc71bc47f154af8c064a2aa56c04700921802a49c2930cfe525ca499248a957441424c54a983760c22a53c1bb03e94b561a89420a1031f6484092d4a94b157c0b192f2a94700ac01784f08f9b1fbc3e68394a5ab0d3c96a40078f06001aa50c155293d50e61609438a93f100c2b88548a93b08dc1198024a937120c2104ee58c0a3b927f0c703056244343788fe0a9330adc16d549784620ca2a4ac4cd0dbd4bfe2b792fe85870b0c0125493833a0deaa43c67d290d524634f84030ca1523e0aa92f2a91b0e8421f548b83e20c22a44c69f08e5521e24186a6a90b498c0c851d5a046207413086a903aa4752a41c7b71fae408c3df826106ee07541868304a5b308c414992d90649520634a85faa8ff0f9c1ce547da4f20652a3dc29706f551e621f83dd088551de34e835f0e6151d623c83f1106151ce20686aaa8e315cc990546f8bce51bc2f044af895e0e82a37c3e907393ff61fc84469bf319b47fe4d519aa2067c6fc406b80d60194151442587e61092a36c0e3014551ae3338830a8d308841514e0186e2356e700819f1ab5424e33e9092887b4c7c82d8342885710ac21e8650a8cf18f4323844087470e141d1546587ce0e82a31c67f0d51518630785fa9f2b06640718f949f8719c47e68fc30bc1517e0e78024a3130d648c4545d870a0e72a2dc0510fe21262a2cc55f25e5513e2f085e507ba0e0c338839c957f2afca278a808c130f6c30454578c0a2f3aa2ac47f087d514e0a28122957f0a5c1468abea8a303ac1565097a12e193c2a4544f8526285aa26c2811c7a0a22a25d00f1eda146aa24c01d0175094632d8250a88f03741564fc3839e3f0a835d0cd20d5511675a824719e9174e40f881d0ba6090435454438286048aa20c6030d5150fe11a8340a87b15dc8ba543b8dd63e747eb871f0c6a40baa1cc23303d6070aa1bd28b1f1a0f8c235c90b08d6152aa1ac55f28654e9e33f93a6a86750c499685470a9213542048024a863134c20385449fdb12d47f6542ba85617daa17c6910ae211e2a16c34b04621c24a15d0bf205d50a61a585f710ba3f5c375902f0c6a1b0aa0ac85d0c6a5052a13cf8d251650961f183bea84717dc7d2882ea843157c8dd52ed899a4bb2a0fc78f10d1) (ReplayFast.packedGroup 6 0x1964a6a47db8c1a1f6cae785fa9b5b36b42738f1cac5f1a3c1b0930a8c731a2c05786389bff355c6ff819f1cdd58b62a98b8ca1ef00fc87b50a78d1e429ab00c65d0aaa1204b0050bf869a213c85f8708a63f0cec98f562b87c60f02419c703106508f60de823cac4b5894220548ba9160d9ab14c66d0966589e1fe855b088158960c68444ac471ae435d80eb097d58863278440ac3f3bbc2e68eacac3b157c813561b81ba09c4a855619869a1b0ab0bc34b0d8558563488472ac273ddc2d68ea0ac23157ca92560fa5da28c2b06c6870d122a2aa92c1632a4a52eaa17c403285d582e33d9056955b2ab49458aecac133e7492956058cba47baafcc3f90d2212cc33684730ad2143c85555f58a9a167c2a555ef84523e8aaecd06f063948aeac683bd21c648ac08f8400a4a71c94391863524a552fea5f84fe90ab12cc42a55318e761ee294bc069252d3abe265953092e725cc757476981e204ac3b455318a3e13aa938c7010d0e0fcc9384801900213fa8d9d1ef2323217c910517f8c0a21b28b8c48923de423e42f8fce8e971c0c15881190de21d2a815c0eb09813f562ab9087224a1c3a7d8c6931bf13a2e438909899cb195c8f74b8d835e0d2c8c84b47aa62552a5a2c0af03aa21825a1d4d9274d2cfe34792e0966f19b48474b2d8ab63f2a590c57120552c4e1a5871f15973e949344a93a1e649a24a0c2b11095158630c86c0895b1a3c65d431d863a2cdc51b95cb16890c7651b8b45221e0c72253c1af23650c760d78b130b0a15845a38a37168a24fc4a08b3f0a3a2cb4417920315962a4c80b8b210e4a1a7c33d8b430cd657d465d86f9094e3eec18e8de71d1643642564b2d967e147c5968a37168a154443a873b1faa3ec45904b3f8aa2164c408880d0fea3e742b08b470e461c9436786c50cf613acafa8b428ac32e3459b8561165a28dc5a2910f162653fc59083f3090245fc8b88b3e99bf12f474b4b8d946e15745a245618ac215dcafc95d88ac3160451b8b45166e15f42b090a3162612f45a18551091e15947b94a37946e2e3459b85531e86337c2b18b12946f58145c68b3719ca2d1ca7f8b2109122d0c3478a3729ea2cb2672d609171a2cdc2a98cdf16261c748b48b2d2bde21747ce90170e4a0d9c590867b168615ec6725605ac0a58265c681af166d58165c68b370aa6165440790952bdd462e2b18fc0a13f1a6c2394a37971a2cdc0d79197069e28da5c6d605165a1b8c84f8b470dd22e342b88b210d0e462a5c6d09f168e2e3459086872c0a2cb437486e32317544451b4b8d99be2c4c990918b02d62e3451b509fac0a2cb466f8b132baa15cc26a95f90252427c56556078c321ae2b02ccdf25da2c4ab01c3e10785337eaa288670e7621747ce85572c062c842019605166e06bc9108b2d1f8215ec7de955902ee102c2ca8cdf08fe123c20b8b431d121a449d08472ac0b157c7e08b2d213253fc5a35603a02e2d1c8698b370bbf15cc2ef50d3835e3f5265dc6690c324e3488d8cbb0d72434c37b56018dc21c1c42f8594abff039c15655fd8032048aafdc44f1c4557e683190a320fa2a4c5a18b21015e0a4c6c590611df94e561f69394abef362c0cf8e2eabeb0e3c1c9863b167d57ce3359036abe30a5c84955ef8aa61b8c8ef8a36abdb0a4c1bd53e38cf61c92134c66b0cda2c5a0dfc215037e09a40f94bfd899a2ff287bc1ff21ed02c606e93e3016202faaf5c5030dbd57a67458e9b09ca3692af3c3f909461102a7bd5c10aca53daaedc66d2bb553c61a594f0a96352c488654f19f6a425481786310bed47ce37291f2872b0f5c1ca542f895250ba91dc66929e1243e487923aa43f1b9490f55458dc65512a60c56f2981421e3729086ab8315941aa81632b823e4a9b6c02d26d9578e33686baab87197cae1455d8aba578c38955e58c8e4b82af1c63d25c157862bb872aabbf155c7f155dd87d612faaedc4b30d7d57662bb95d2abaf11fc22351d38cca474aaeac5732aad574e3958fff0e5d56ee03695baaba302bc6c455cfa5a6513aae6c26f2a15572e1ab90a089fb010401e84fc9ec753d4323855f1ec5572633794d28ac31584aa655c38726570aae3c8650fba570a6dcc4df1b71571603284beab87120421055c18c821c6aadfc55116f156f640e94e0ab77019426054e18cfa122435344578d2a17eca7081d5074e099c22b95b9a1aa1e6273dce7b033e3592807c6df0a36403c0a29018ab6f15dc85155b59f6a3fba849c659212556ce0d78596a3430d2c8d0870aab630e0c1cf55af9e223c342c58e6eab5b1a4423b55ab89121aaaad4c48f0cb21aaaad3c0b30121569633d86a6ab47154452555a18cb2292aacfc48916e94be624092f8a9e31a34a7842ef807e00f4177559d8fae0ed2acdc1191a31566620185710a99565e323844896a712242478b52ab2b0464531559389525622ac8c64f050556262af9588ab1f12a42b8949f02d616d2ac6c3bd0a35562e25495898ae216d2553c689154d50a61589428954f1a1c553558789661b02ac2c68d0bf9485e1479216ab07027c1ff8446a0b319c482c95830049049609f8124ab070e64220553baa7653d2ac0c66928bd55fea0786c2aafb08a4147824eaaf71714a4a432d85620cb28f2c2b923c955e6abc8324a3a70d348e99579a17e1c3aa75c67b235d534609487ff29a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1af65eb8c3b048630da035c3192d0e01ac6574333982e2fb40cf8c2c80d75a1c0358c5119120dbc640406b8d7a4d6436d806b2c620b7c0b8810b030e454c634910280d747b4898806b24ea5a1c9ac967d0c9a1b6c19983452a160a8c920806901c6454c07b811f03221be429996898b3632e2a85c22319790cce9ac86db0666056c182805d2a1547b6326835923d93f5632e8fd4ad0f1af436d968305b55a16541834916995a0e36d967f82fa0b7ab2dc14f0df15586074823e98ff55842e846bdacfe31fc322863f2cb6599c35e567f8df259fcb40c5ad25a159fe63f86f70d6e32bab3ec60319cd59ee39d8596acf317142e385090785442686c910889b31364384567782b60d0a93ac6db0b8a1724183885324e9440eb0d91029887310c61b5457a8ae2f222f8c6ed0be13fee10f8ffb2cd70fbc2254c6f8b92171cb354b918cf219f45c84c0d981a1394637567598b631ec1218be8ace7170c2e2806900ce189ab38c679261d58ae2e285c72c5559be2e285c30dee088c872966d80d20ab2b35d32d216959a63528c7a98d31b6c1398271060930f66348c3f187a0db461d56678b861724a0b53d386a20b6a63fc5c30b8a192c36d83190dee4ccc63f86f906120fbc313934700ce06d429485a927a5596e2e185c92c6d31fe2e185c504321be4636c3ef0c4d310663f8c6d06e63102b25c3eb0989570e32186490d7556f62bb872eab0b039ca3450ef87d643baab9cebd1dfa090c6834ce19cbe33841218e6aa7fb0a4c776538f9d3e3df42c68f74a5eb18f49fe51438b1616247b84fe9851a0a5c471485986961c42413c859104e21b26bac6230c4a01c2493c9271aea24dc12e80550092010c02d85671fd224b487e84c10b4e54ca7f4c4750b4e1c4c31e938e9b0f3dcc6c3844f1ecd249e493825d1aea24dc7f480430092450c97a54e18dd254428a1c4a108e9249e4a78d75126e09740248043124e450c49684750b4e155c7c0531b9b1238b40cf8e9ea287450c4a3892700aa016c22684c1090635d449b825d008601146be8e21033e584a8a1cfe904ba35d449b80430092450c97ac92d21fb3ddc7b5844f1b153fa6021825d1aea24dc0228f7988fe57dcb094f49899a4c6a6bac25d009201146ba84cd0a3535d62c28450927b1334b2d45d38806592a2c7d2f50639097612e892d0ba6015c02d857b0a65114602d80570a65097612e894f0dc6114212ec25d0b86174c49b805700b61474299900d127a55cc2c7880d1f3a15f480b8954927b12244a386190dee0b247f444518ba611442fec553126d114628e85d3126e097402b8049008e016c228885d10ce3e7439d858f0912251c30c95850a660c74837857d12a9114687e870a84bb11444a7844d00b601542e9825d097e1314336910688a317f422680550ba6016c12e84c5127a011c26e8451063917f602a85d300ae012402180452ba20c742be8933076235e470e819f036a3a4212ec93d0bfa253c12e804709ba0c7422886e10ba624dc28e9127124e429c33686031aea2094436857d126535d632e86e1102e42542e88ae3071e153c1fe844088a319742e9893712aa41bc437909523dd097649e85fd129e197437f85bb0ba624dc02480470086251c33e84891aea25547a4831d0bfe1804301869929c235fc7b08ed9119220f4228825d1f453d2632e906f0c0a56f44394d758ba624dc4a38489127a016402d95d1063a189c3028f788bfb24f42e98937002e010c022805b0a3a443c1d089270aa21204ae183931ada1f74709819f102616422e9c5a10b3635d42b8892d0ae615bc4aa868712661ba402480470a3a132c7a4894f0aae249c44985d30bfa0c74745c60f0bfd17f637483b109f2435c74545d38cca1b8c0248047002e016402d893d074258a4b1389470c7a410c22586c310e617f42e9860506393d260248047002e016402d910f232a1c4c493839d127a18f43358393128e112c24185fd1e92598e1d8831caba31a54a564d759aea15c44964d758b42166cb3185a30092011c02196651aea15bc49983b1063a57443005665833e3a34749c44f1d25598e0248043008a386470f9661889e3482ae8c0430d325744464447387c20fac239565f8c2217e2af7c6652bdd3fee01a8ffaacbb00841df50c984524322b2dc0450092146a4c6c98f131a0092b2cc2c10dbd595e0b196558abe527a20fc2771f55104e20f84131061594e27b8e2e88c30dc478d445b87be1184260845b0ca1476607b91d8a77701249dd559d87f210cc1c18476aadb22bc9b5854aa6171544ae14f27aa4e191c9854daf899a55b21dacf1f1b5e1394793400380a21d143eb875b00060ed2132d59d00a1097e132863504bd451e3429146aca30d3411687a58d121e92b27c573286959360ce8d68ac971a6c23e47e9a0de414c3f4564987be0f0ab23c6cb0bed43d608c90f4ac8b1bb481a542b8dc650aaa63c64b0812531a319c4cb0dd218cab21c5410e550b0e16186deac834e14ab255cf89a6135432095ceac7f1594b1ec3570e2d58eeaa29125243d49b6116834d0f4b1e94b1d86cb24d958ee38f86c50f4958e632b85f6a28f43140ef914704c158de10f81d2ac6b19ac38a56339c06067c6ae50358d0640d2abfc22d06920c92a0ac6d50d9e1b241a5940f2afe50542fb5631806a00cc16f55cf88120ff4a2f4f1d891e) (ReplayFast.packedGroup 6 0x2f649bc8c04a2bb011c64190eb24e932560638bd9050e117c6024bd980fe0ba45ec8e3c850f17142e3828697b301fc2338bd898ef09cc05c4bd985d2030c5ec4c7187da45725ecc0b904e63252174c0d305d22f6406a8c71269631da62ac1fd041e082c62a5317879a1d1a986c3d10e8d31562e185c903a63152583c0dd160d49ae9e38740984731847fa8c22a4cf1a8c15650a9844a42a28d5c6450c9a17142e4821703ea07dc80082f701d646aa5ecc0d3019a2f62612c13b025a3092888d1f106c93186020803f18c132768888c9ca48f03549ab500b844a402a64ccc9927da3264a8786f4a3db168c9534b1f9716294c1a68b1ea3c305040da518d8b86171425985ad231e1be28aec5c30b8a1adc8724ff585f63fd2888ccad09ee309a278c4cb09e1442632e86e109ad441e65e96691951327e653844f193d440e1f09678a0a31b6402280490a2d409602191e099730fac2994c6981ee4dba55cc0431571317e2e285c72c9131063a7935284b308541388258987b01dc067809497eb01d404a4b0784e620e2568c419013527762d08532924303443a0491f807e08143a0478384e6491a3a1c2472489078610182e703c10ba606380d317e908fe634819b033a2faa0fdc043008e0a22035c23f0c7e0ba43a18caf191201ac0c2871280d701ac2e181fb15fa2c24174874318be180c370823f195e171458189210df2053c1408b072ce228aa174c06b03f62474490863f068e1c541748b088e8732240fd806b0e862c2403581fb0b862bf411f86f927da32643c1839315b91e0e31f91068e8708fc37b8cb90d6e180c03585c303f62bf4370865d2cce320c145891b123e08fc64b8c8118b6319c3848ca9041206dc4328869103e1f1c2e8837b07a604e406a87430f06078412b835106c50ba61a582e915a10a06322863f2ac21afa0fdc1fb050230f48128c412cce08fc36d82df02e2061c08596310b86325c4ee827322a540961a88280997308fcb374c838b8a172410a81f698fb053c86c49dd93ba28044aa88c10dc252c2634cc1903422fba620c64d0c8a07ec140806b0b8a0d446208ff1222131061408351047e01acb4183651881317e11f86f6957300cc2e485c7010e03e40124a17845a55e20fdc28106a207ec61e8ac10b862ae43708a992962285a61ec35705012f0e31f871293d308640fb428193d201ac11f86db18fa171414049e9847e1b6c16d85c30b9227a402c81d293d31b6c0fd864d13d20d0c63486db0c9a07ec4f4834300d6171411f82db1fe219145e18a992cce44425e1c23f0db60b7416d863f06922a0c38d966702fe30f24f4c06b0b8a08fc36d82db1fe20b74b1886450c9a18fc07c9051010e2f0c4f4832302e61c6c1b28289158127a611f86db2c620b7407c905100d6171416d8ff113d12f0e11f86db2c620b7407c905100d6171416d8ff1069627a6043806b0c8a19340ad8a9906ca0a22140c2db05ba3fc48ec910283f701ac2e285c904ae07ec4f4836318be077c1408bc319060d2453e4bc38b8a1724035825703f627a41b18c5f03be2f0c1ab8bce9787171403585c904ae07ec4f4836318be170c0ef8bc3285a0a024f4c6db0c9a46342e285c900d6095c0fd902504ae01ac2e28cb903be27a40ad5103983a0b9c62e4281863a077c54c423f847e0a049f686f4a17b311461c85ed189d3f567ea8cbca04b0da462f4ff58b8a17249954bdf89ee4ed2140c23f0c7e0a0432286bb2cce1ae4075822121f6170c37a815117da43c25eacbdf17c613945ea4fd598ce17b46504cb9924227ac0ef88ee850317242e1926b05012fb665e8c990b9a316a140c28117da08fc2e18cbd1932316c2e686f5176605448844bed8502171403585c9044207dc11f86db0b861bd4297852922ba32f464c8c5b18ce32842f685cd17852f1e6218c4e850308fc2e18cbd1932316c63d85cd178e0a5c53b423f8b86171411286f3050208fc99d9333231e59cc85483ed17da0b6465c86db03123fd42dc4cb98c9618fc22282ad195232645f49675082e2932631c6e51fa930366068c7297db08fc99d9673044a4ccc854910285d3193436d9676847f1bcc11f8cb905d2191432586d90b8a0114021804913d611dc28b8997217a26ba174c2e917da1bcc2e185c7274a30da5f6c23f0c460894035863f20160b5c150871506d2285c560834f19050ba6035825706d2325a11fc5c30b8e188c14086452bb60e7c112863f0d7e12ec2e2806b0b9207dc37990252c5608fc174900b186d0ba603585c5008a24844f588ef269e077c4d78c63183613dc630423f8b86188c1408645044a18fc35f84bb0c9a447c80586f30c0601ac2e28321222e08fc878891d13d222fc98b86ef05d2254a140c5c500d6172411281f726b20a044e189c523da2fb41908d7497db1914326863f05422fb414151ed850259cc1128bbd14de0ab49864cb98b8617148f64281a6b21bcc2e2806b0b9208940fb86450c9a170c65c8281051203747f9934123db0fb49a84cb9a6b2193432285c500d6172411281f7296a47b435b828301be188c3799267269e32e42338582a4cf050c9c193caa3db52d4379934124ce47b2a5ac6f30b8a170c8c7967321f63fcc9a05359992e01ac1b4534d8ada11228f6c6450c7e1afa881c6f3186d31a61a594b4986f4d3460a4c178de616e25f6c0df0d7d)) (q (ReplayFast.packedGroup 6 0x585c83688f092cb243c89d890c921f0bb448788e30d121bac37195111161243e48786e305da018400682e503e6137446e86810dd65444443490f8dc600dc83b886f212a551431d8965006e18ec37183fd121e153c5ee870692cb00cc01a8965113e1c2449283471fa123ee01b863b09ba271a47bc85d11373f5cb04479b916e57244544715861a1362176c89b22761e6c17686e50dc62f8438a88f717ca2fc415c8c832c620c346ee48f78e2a1e6c89d8be100be018caba943b0cf61a1c340883b190632546528985139a271c30890c7226614cc37a4715868e0d2489f8be485db226c89d879b1bd20abc15c89a70e2a0d2447882ed20de41ec81b42edab920ae449d910f124a0e4c33085bb0f3644ec47886eb006a00cc1a382e3061a0abc02f8031006e21cc438881f222a31348f982ed048e0904087856519d2530486c81988e2b226c6f482af0572269c627879b11ee1c5447d95752be6251247dd13b195a58d448647158e2a226c6f482af0572269cae48c4f2276017403080630d460a5c62582ad0c4e2f846568ee5120d1c5644d8de9055e0ae44d38c4f00ba018438a82ad11f60a5c6258cad1dcd312e4d3879b006600d46ee830d189523ee38a85e922761e6c81b9575121923de15782b9134e44ec3cd867b0d0e1a0481b8633204a23ec48688f7218e241a81bc2b9128a1c5449f50258f36399e88690d110ee20ba38ac66b0c221c5437b49a7989e44ec3cd891512960d24aba86330cf61a1c34089a713de264c86389e49bd3226c627879b2a420d1c656906d06ae252caba82b10d0218cc4f2957b134d377614b90ed20f536d601a80370ce2179a656d13b06ae2452627d13b0fb20d3c42e8c4f195a417c4784cad9fae3e74929879a989f1f6442e8f9d189d31363cd8701055e0ae488984cb1261226e3cd913b1116226c45b86e3113e417c448489f8dd60d2ca14489b8f3644ec44586eb0e020174019803700c61c14ae48bf1115222442dd86e50562159465688b10caa41ec43988710fba444c265889f189a3f0444b889b09820e4c241949b09b636d269cd0ed0e4932c633d86a8995b54cc45b4ca58ca619ac33989650f360174018803700c20ab44e6867b052e1aac777841719dd32563cd8035006e57242f28c830c06324633d9054990700dc4e9863b13dd31d633d9055208a41ea639c6110de9313e417879a989b19cc018803707fa4d32625c35705c5310e1378308987300f486f4c27a26e0afc84481f10c593046247930297e72fcc2244c0d8ca6197432b94d31399301e32b8710938706846f449999a8637b40d08e40926b38dc69c8ddc8f37270c34e805f00ba00cc01b806325c206d43cd906529ea24d42998bea91ff05e47de479b80be017434e92e1036a018c831917529ea1e6c2998357180e26f447f899918171b8ca774c07806600dc5f54c038a66399a39bc5530e6e33925fbc65722e11c56164871497e70fe426249c380ba01840318bf313fa58f445f95cb206e15b44e1866b12f227dc15684c7052e123c7794bf3a276247437188bf296241b44a94bf186a644fa5f7c2b72c612fae0d795e897cf0ec48144be5927657244a54be1920a572448a4bdd8cba19944544bd58afe02ea50bc665142d2e8e37291628fab0adca4a4783856e54823b2c0470086193c323828888f74efc22794aa87bb0f74ad841c7838e1d94a0e4287a0fa41d41e241e38cca5862026c1af232d0016002804d02de013e36c864b0312152a026c00505d23264026816902ee302c2738c4a809b001417486d90db6041c025804d0db2001432581830a95013611f8c2c809700c42e485c7204900161748c99071e1e0c0678bd5000a30ec639804b02fe3032025cc9909be31d2002cbdd17aa2f4c62f828705d2030c64c838f0b8617146388be1000a0b946418ff31832312462790bd188a13dc5d1400597c20a1c3c180c505d2030c00282591fe62fba002cbe117ba31c45ea8bd318be0a1c174804b009e01340618c9917ca3fcc6248c39217a31141c084f7076e11ec3ea800503c52f965f0828705d2030c7f98c1897c32f746388bd50df52f4e36c8bd30a2d2f765ea82870f06034417480c31932311c65181b5028e13946084bd581860a1c9538bd495ef053c57b4bd585d231425d1cba32cce310a143c78305d20a1c5ea85ad0b4231325eac0d119510a1e3c180d10db22f5428b85150aea0a1c6544bd58f06033c06282e919322f545ee8be517ce2f8460c85ab09be309a5f3cc990b8a31246018c730b4a16ac6388259185232b4658841d16bd2f9664c838f0c9618fc22485ab18a12f8606780c505d232642e185c517c22fbc61d8c4518e2096427b90bd16be0e4c5d14be1993216ac26f8cb697bb1e0c06882e9188e2f742cf8ca697bb328c64c84df19492f563c180c501a217142e38c5f078e30042378ca697a70f7c9a747838f0632641748bd7071e2f9c5ee8bd30b462f525eecc99071e053c5ea4bd385d22f5c57bc0c303691e0e5f382e917ae051c0618c9902fe2f9426f909117c50ba63c180cd05d2031c5e98be117ba09cca0c8be68f07035457b82e9248e030c3c18c9095ef2bdc1748bd998e21bd257bc0c717b232545fd8c9905d231c460385c90b86505c5f885cd0062030c2e283eb26762fac8ae8bf30bda2724875927517ee0b9c57b533b818e) (q (ReplayFast.packedGroup 6 0x222e28391c4910f036c7f9485382864dac9429018837f4354422400b8cda261426e85c51e324c6400581bf200e4c8a41fc24518791ec622e80bf0176131425f80890d264f9a38ac00927291956014926a8c270f4c01780d502721d022f3c2d907ce1bcc9de838726fd133e0a583e70a661bcc9bf82d9099e4ef22e7c14f0b4614cc280937e876700a43a287350ea21f449df83b308160dfc1ce44f38082148c28f939689db002437a86f9044a466226cc009011e1adc7c34453835e48dc9f14411848e02621dfc0cd27310be69ef883685db0fcc33e845284933a041b98f08816f050c80c409185f24062031c02d2445018611b80b70121017e24784831639017627986c909d900de004807121d6088c37b4035801203ac04790eb0ded00ce33486190bc100c618388530611003e00480452245002e336868d0962184c35c4009a0da0bb401a80370012231c89d88c3001623642f385e50cd200c444388e3221a183c3db88dd103a19e4124400ba0da0bb400488c72276230c00786e12962221a004c00b001241b4176913b225d002e0058031001e0d2c1188c0d00ba492a005c00b20da2242006c2931d85002e00582ed051a003c1a7800920da0034030803312761b8426c830d2c620adc0f9805f128a19fc9878603290220fa02fc2ed061a58c415b800920da44ba019c00b04520a34007834f05da0034030803300ba1c244e6913b03e624141c888fa80bb21744348fd70f8e0c941bb82af061a58c2019c229001e0d3c3328033210217dc186885d2c623f5c157832480671b8c007400b801600d401b85e50c06179c3348db504520a34007834f0cca41b437f8945124a19fc124930f107a1b1c84a87892bde4b8c388400b806a00dc2f38669051a003c1a78665001600cca5885f7121a21a415b87c7268658c2019c035006e179430185e70cd21b2c7f787b72276183c866890d0f62277a005c035006e1794301828d001e0d3c02f4009a0da003c00582ed006a00dc47689530696017420588bf051a00cc4ed80090bca27dc301805f8cfe0924987883d0d9656d202ec00b05da23b402f805d00c2018c4bc8db521e200cc14688be8067002c8368953001e0d2c019871517dd00ce007906d0016254c17688ed285a2472018c2ed1fd21044458400f806600d42e780311296003c1a488b6801f0efc018894b2276245403082ed001a07cc474800b13fa0e444f294810c1e137400789ee877f00c4176914911d1003e01882ed11d20a4c35182ed00ba018415580312276002c4fe89d30caa1a8c176800d00c2018c44586270d2a42c4301803105da23a400589fd001e17cc4de9463107a211c7da87c7077e0c34a3743bf80620bb44748033006a0b8c85c9630801f00c400589fd0d460174007806313260efcaf084c5137a1224779488b8062245403082ed001a07cc474800b13fa52044f2860503be3b0241fc93f0c0a24ea3dad2dd0f691e0e26e861122520bdc37b403185da017403080312be60aaa018c2ed0f0657cc7f48357006200d43cdcee719de091c756478386ae1e0cb1a88b08f0700d417688870e0a1e6c01b82930caa587ca31883f0f9e443c843889688230bb47f48293110d0e46118914684c319ac8c0405383be5912013c691095215c4978400ba2761e0c191800b08220a4c176805d00c2009c15582612b921a24029871d006a00dc1b18ea91dd2222c41d88f111520e445f048f18caa1734a31488b8f06002c3448f9d26e624c23c1c00b08220a4c176805d00c2009c15582610d12014c38e8035006e2fc489d8be511220d8c4788ea91dd241dc2e690568823009c130841117e22512208c02700161a2489d88b1121a0e461a4957484c30bb402e8061004e0aac005805313de4ff438e913b20da0d8a124c035006e534c2f286532881009e029800b0f0608a4344828d11161c8c439902304c2241ca5990c905da44c40198031004e00d401b9635068e3ab46d38eef19de31e47c582090492031403a81351f4e104404b87510ef61d141c89362920f075426e913b13ca077c48a488b80a61bac8a086e70dd60bb433592eb2276241a3c1c78300a658d445b478380a60d5c45b400b80a60bb4474800b2c6a014c176835711d1002e44582ed00a623a4471867b110e1e0c1a988c72aea002a3c1c2ed110e238c33d888b006600d43c18fd1118655d4463488b85da00cc01a83471fa2231c1a4888680a744ec371890f138e014c4458293146d014e48789c7051e08a402986570cf600c401b8a370fb20d3c82384d710ca11fc48392b723a928de029890f0cae19ec018803720ee21cc575881d0a9e515435549c7921e19ec17688c3110e269e37186eb2a2124c6176888720ee222a029c05322760ae489f9631068e0c34371890f0cf646bc840888a925721bc84a954491972174390cf9d27c5014e17687211196551442e8f9d00a51c86487892b12621c8447886e315d524c64878657126124ae4878657125624c61a587a49257269c390890f2a8a21747ce8865103a1b8c32b9073208628dc374893105264e9c8498603240a24aa4d3c90f0cae24943d283470f05014e176890f20f6002e89d88c28013014c0058009001e56024c2c68d2cbd1e9611887a492cb3e74901490f92ca243c371913b05da230c3448061001a07cc01b863b09ba2414483865d0dce) (ReplayFast.packedGroup 6 0x267cab4886f212a093c67289e6849f02ac0dc80490086045c20184770d2e267cab48873103a4fe446f8f1d075625aa053c1b901560124021840308ee1a5c32493f903ca1b1436580a7136e237c821886f212a33944f3871b068e49bcae0831c814f06e405580490086100c23b864927f2079405388d5049e1b8c4e0424f8d961b1438d834724de570449b40a78d8a06e405581170092010c20184770cee4fe48218873103a029c469824f12ba123c32c86ab051e2282127c6c50156410c4379095022e0eac67289aa814f012402181b90156100c9fc81e5049e1b14821886f212a3394053956311d5029eab189771106123c053424f8d8a012402181b90156410c439881d0f1a100c23b867727f2079422380930756106c47588bb0cb608a4147824f0d52071430186050bc2275a20dc6c5208621bc84a8ce4875706e402480430806079422393f90bde010c02294fb02ea06041b381af12690a9e72b8d810342389212ece2d034236220edc19d1a41075e2f686a8822f3f040dc40ab83723f044e281171402154c0dc825d0d220124021864703ca02ac4bd84470d3e01140eb8e2d1b123a7c0d081691cb1075e4fc88ef00aa010c022805911820a9c1478d50822f012402181b908ea097432380ab12f6271402b8055022e145c0da81af2ad9045e4e281170b16161c0dc825d0d2227e434f88ef00ae015402c805b036a0aac1498c02822f09740dc869113f21a7c47789c500ae015402c81b5055606bc1498e64815706e412e869713d61a444fc869f11de22144e2848f1f8226bc053c5510092011c01c8043008a387c76b8f5f1af6044c08b81db03ae0eac1d780ab014d0976021804922fa06e20f2c63d0c8211da0dcc1b904ba07944bd425d83720ff49ec85171402106c12e45178ce623a212ec1b9132e0974463441b8aa6271212ec1b9132e010c48288c31b1107964cb89c50902154446341b984ba23c445b801700b6079424481b907fa23ec9ec87850a2e243c20d83a10882154c33689f28837010c20d490f84ba23c40f288b7091206e447d83fd002e016c2c5901710de4254487866d2485243e4f98ae3139d145e482858b0a2d1e160aa816902c6533433689f3139e251c85f88b28a2f012402180451a26113c6f041b984ba23c40f281b90a2e1e14482c04900860114b308e188f0b12243c2896e8a2f06e412e88f103ca12244b785170f0b54cc2a989768a2f015c02a8043118606d40d78d3e8837230c69f41e580b622dc00b841b073e23c40f2825d118e405c43a873b0a2e137cad9451780ae01540228e13033e243a20dc1e511e2231c45b8017008a016c1fe93d90836139c1d0843f1c2605a40cf8e8488370ff49ec801700b652340248043008a05bc0b48d97033e36820f2c04304ba23c46be8583202e21d439d8049099a011428b851d2b6506e612e88f10d0e22dc3808049008e005c021805b081612041f9839f118e24148388d7d1ae6352c5ff8d6d0fc61f9c2c1841b07020f2c7d1887309ea06e48ee920320de0edc3c281e4920b1204022890511b206bc6f149058902231c205805700aa067c4868905083a243e0da8e84921b015400880a2920b015c02a81b519b9231e0218045118d23c645b825d002e016c4c388f1132a23ec4ab839f0aa2015c02a890d036a2412486c393130d241e02180451c3e35ec0cf8594920b010c0228e871ade067c70a48fb802e016c1fe8673248523c6478886f212a5812478c049105e480c837898911f23e3446748c79c3e35ec461c05700aa012447d48b79186231c331825d0aaa22dc02b80550092010c02288f10902387c6bd88fb836a5992478c92d113a0d3447b8710918f22dc46188c7125a255c1fe93d902aa2d1c44e48c784ba230c2a9805700aa06d40248043035e3a347498d3e916f097447888b712ae23ec02b8055118d22de15c825d1186170c02480450aaa22dca4a858312fe3d9c71586e909ee129a45bc8c304ba155445b88fb8b061334a9248c38b8609740219195132a230c15c88f112ee120482f88eb015e35f4a4a858291e30ff40b193d8918709748ca85c3132a015c02a8049008606d40d788c31bbe160c476c7d506c9238e0248045099a145a46ec2ad223d231e45b88c7036a230a12ec98311ba160c26688dd0092011428b825d11da23c447189c091db005c021804500b625841ce88fb1382155c4768393136618ec4dc84831af6067c70f48fb802e016c1ce896100ae01540088043008a01648ca89b1072623b405188fb033e35b420c8cc291f7334420c8e1284bb015c02a8049002e010c02c805b04ba23c44b0839d232a26c41c981b51d063a142278d3a91e319cc7e588e98bde05d4a66425d91ba2704474825d002e016c4b0839d11da0e4c4d9863b1372120c7ba48ed8092010c7a78d6f089e3d2a12ed1b91f96229412e81552ab523a62ab896111c746e47e588a504ba05545a348dd91ba236446148dd91ba010c0228d23009235dc02b805b127a266c29984f71b0523760248045033e386c2278e2091b3015c02a81b4918f010c022858b1afa067c71048c38092010c74a8d41089e3a3a45fc5871d2922de02480431b0d22c63f2932125da469c48583df07c210fc0b485b091531284890847528164a7244bcce51f4a55a2058c27701612246004869319761c320e3c1b7038d)))) (q (q (ReplayFast.packedGroup 6 0x22521c4c54f071241bc438886f10ee1fd47da90950f8e3e5c371815528265054387802f00561474277470f805e326401486f9061a214c1bc81a9033616e466984331c2d0e262a786e325da1fe41c48b3f135a22f4265822d0cca00a4016802f0056094c3c587cf0fea352c277870f13b10e26976888113ea268466185f30ae6006c4c59175116203041d8838911c11fe6976802f005658e46a8886510c6217443490230fea3f5c3e394930ff226b4265862b09de246c28e91fc8ff34bb40178c990be615cca38810322ea22c40b0887b11a2233446b83b119ee2f823efc54f0dc6155c49192ed125e1f7c26b89510be615cc49488b121351f7e332888e8f4722b40b18c790dc6155c43f9471110a135c33288788f1f0d1c1a7834b10f227f4447470f8a3a446a212c663084a412c387466fa5da57544d645d7805e236c78f45d587620e22211c8ad0baa108c2b3802d230219bc44a88a7243e20642ae8f9d20de22f2211c2610846159c2eb896d052e1e3c1a390a08f1f159c014802d005e092c3c587cf1ade460c4b145d7a14200a401683470bae1e8c90f88230f1e092c14b888118ee250a3d1c56b0e26190c8ca95c11271175e1a38667005200b411682530f161e1c3e78fd7243e44348c191fd1205108e294851d0ace00b4017802b0f461b9433085d710421f7c3fc84ef00ba1324265854f12b254cc7df89a1084625f23d1c56723065374130802f13960a5c7778029005a00bc75b87a319f5175645688830baa147429489a50dda205c4f688b5104a27443bf84ad132227ec1d8902910063fda412c02d005e1b9433085d7229a278a40bc5290a3a22d44d288ad0dda205c4c883b122de20948b6878a904b196c14b8029005a34fc12588e706922524837906513f5205e14b8029005a2094439878d0496220c1a48c791291175645688170be627ec340882510e621bc40f881d0baa27b46bd86031ae935ee7da94bd122622d48869657129135be37292ca8bab00b4017877f0d222744372921f0baa25c43019314904b17cc83789fa902f205c37a4423805200bc1f986590906108a40bc8ad132200bc01686031af627446b789a510da209440b8d829adf47f44898d8710e647744fd95b7287a27b46b788e69b0f00b4017881f1b071b942ea4d7b8c0618644f68d7b23fa244a6c0c7b7204649226bdc991115a1a0c6b788e71ae627ec83d8873103a35d682a88b49ae715cc8ba4d6f85263e223fbc1190fee3f9a6b6d59127f133de016802f1e9a177475c477f8c321dfa4f1c02f0056147429484ef09962692456c8ad13c6159438b88ad06ae278a46dc029005e00ac67b81871b6d22b6456834f115a1994014802d249a21943c68253045a08a418e905f11b5354632e8709224a352a212c029005e10926a5c02d005e1b842eb4d3f805200b4abe40918286024269dc0cf0402447461e4d21a48a1df4689c76305f5002600491aa99d300248774c6f801231ba668c0091ae9330e004964e99770024a634cad80124eea161c0090585329600491ba992b002498f4c83801248aa256c009095931e600492d498ef0024a7b4c4f80124162626c00923c910f6004843c98970024aa94c2780125272606c0092ab9300e004931c97ff0024a764bf18012532a5f7c00928692f9600494fc97c300247e14bdd80123e52575c0091fd928de004943293fb0024a1049f78012445a15ec009057927be00490ea93d700249be49e580124c924efc0092659023e004808e93b7002498849d38012416a366c0090d9927360049156938f00248ac49bd8012456a4d8c00922a5264e0048de692f3002473b495380124402428c00910a1252e0048f9a928b00247c8493f80124172200c009080124ee0048f8e92630024800402580120092038c00900e1249654e828d148117861e682e70bc1247667982431d6521263478848922b59148298796921f1b6483549078c6218d48d6490589a613341e348fb9f5e58e23edc68d0fb5075e02081d69123224496948f18dba512a474c02d21ed1ebe32f87ae899f4fb426742ed89060bb2463c3ed2319230e2e49658916f15ec6d742fb82560bea030c40500c1229606e8c7690af0d6461345d38afe174a3c2c03d1c5d1c6e2be893c8bc3081c9b645178dd2469220dc3512a3d0eae334941086a7196c973430b8aa645a2182c00907de088c88042fb81e20422147c0f9027e048c0b98fc0849f0e1c9d241e5a6d64a0a0f1c2fb1ca1075e06a93168373105c1df410186160c14080944282b7002418c8351062e4b3496491eb0245045e1a99188815700240ad90b4814f010c02481b903ca02ac08b840308ee4fe43488697014e26e447289a30f66215c438886f0fea42540eb956313e5075e2a986e3226a25bc220838f1d5d029e0dc80ab022e0124021840308ee1a5c33b864927f2079405381d7133623544db86e910ae21bc84a824f1382195c2fb8347083624dc0f188a4849f215c439881f049e46544d9424f8c0a4b2c1c78441210e25820ebc1b90092010c08b84030a2e02ac9fc84770cee093c837887310de4254672887121ae207481186e7075626ac47588bb1fba196c14781d71081145e021804903720794055824f20de21bc84a8ce510ea1cec28b848f0aa2241a28bd56312ed106e0b18f92849f02ac0dc81170092010c20184770d2e) (ReplayFast.packedGroup 6 0x156c2b78a4514ba198c37491e880630cfc533815b146a00c445580ab046a0cc464a8a0f0ae2294c3e494f281571b8c19f8a6702b628d40068a7711565294b2b855f14ba294c05586e921321a1c36188730c5e198c8fa87e7148a30346fc8a0f0d1a02bc8fb8a70867f056c51a800d14ee0cfc52292c512350cfe0ad8a3511560cfc1a2cc7714e90cfe0ad8a35001a29dc8c9885d1f3a22c44178a2282b7003453b815b14ce0d1453987f914ba0cfc45e8a74867f003453b815b067e299a1a2c00d14ee056c53387f914ba248c43790952be629d41a5926882b7056c1918031001a0d9c1b28693001a29dc45595f32062368c8fe8a7514e225e4373868105420e242ab95db1489056eae58a7514e647d40068a7702b62974374867b05031b8cb0b415b94e6056c439881d001a29dc1408a750ace351452286030cb256942418bfd14a50a06539815b10de42547da91f510b248342a7948e82b700349f18a76806322ac0ad8281146a00c415f855f02c625141a24281801a29dc1408a7508a61576371834b11ee1c2a229c00d14ee0a0453a834b0a9e056c01888ab1f660554979949f14ba294c374909910de425415b86e30aae17dc52291f5165a30340808b45141d056e1408a7514ce056c2298a3482b700c4455815a88a7003453b833f86961fe452e8acb001a248c53b428186ae0a042f78a44850358d48508a7314ce123c2a88a6714e600342298a7684bf0aec0e94031944600c4539833f001a29dc51a95f314ea07e6371889e8063288c0188a75001a29dc375904310de07e419f8a3483f31b8ca784031ab96288c0188a67146a07e453a88cd001a29dc8878a45091e114a0fcc00d14ee1bac33d8b128063299c0068a7714461bac821886f212a00c46728a74806322ac63b400d84be15f412f8a5d0afe294c2b98a67001a29cc2448031144604640d780b7097a4374a688dec816f388c9178e96801b097c52e857314ce00345079065146a06bcaf98a750696465a006c00d050229c2006c55d006207e405b800c8abb15fc12f42818062288c0ef86ef0d0a097c2be857f14ba294c08c96450762200441686d50f4e42ca0fcd0db04ae00c41b0825f0afe1c3405b82b927a5003652980af04ae288c26e800d14e60a941498edf1aaa0b9c06080bf1bfa006498040b78062288c52980af04ae07e453885c50502137453982a5052602dc6fe8d55230a02fc72380db033639aa140c0311446097c10b81f3016e006c0608d25023215f452e400d84ae137453982a5001907e612b85e903be07e46a69185018202fc722801900ca036c0908e61033637d2018d063141e00c45388695241e28d41408a750e1e1e0c5394281a0c6283caf98a73054a0a4c2eb40318aba29cc78a8a352be6418c507868504be22ac15b831923fa368c37b851d07de180c018828b05024b5c3f6900d09920c2452e8fa10e1a0ec489c8a53021a17cc2994281995e4cdc140403186321bdc30191fd056e17a42f885c918f6074c0188c69227117c634287ed201a0c2452e81d5207240f42f8455da0c6283c3518293054a15741ad8a350bae29d41a591f529b259f4a3145d7a0c6097c2eb857f14a5175e507844d015e355406080bf0036019c0e9831929bd157683188d7141d097e83a8a710e3a236c85191750e5e41f45338a73141e294c47082930aba28d41ad8a23015e1bbc0ef825f0f2a40ec81a88d114b91576149823123a21e4c7da90950aba3fbc2eb8a749247405c83793e314a629c48638a72923729743fcc1af0ff20c2c53a47f986ae1ba4391887121ae246c3fc8a22923713d415b831923f6590490a49039fb61be2473c407197523864708a350696572c53a48e1915631e246dd0a3251e29ca42fc59510be1c4246bc257225229cc15293fc91a33d8c53b48bd917a114c466c551221e291245ec48f09122914ab38a52916f05b473548b1a40641bc507828914e122b61c9914f243d229e33d822d052e0d249b9878b24e620eca3948958dd60d2c158943b281e217442c48578ae22fba144c699046a0d640f8913710ae51340438288911f01b48e14885843e089416f48818c1a555243fc387074121ee0788c5890f303149a948358052033c3a3452582620f3c27b8524904b196440e94731061208e0689398904316f41d88834823f13347de857b023e22da40cc047037628da40bc5c30dbd200e0a5939e8ff3046483c47df84360b6a3e7c60f0ded1e8e1f58151006913e61d386f50a3a13e23c7c6890c222ab48638aa720622b923c5c22d0cf60a5ca9a82508e1f08c41a5867f0526195c8ea87b710ca19be7f785d78d9658e22d8c34b0b61144e10994a6880b020c051411d8d2e52b483483bd240a07bc10c811f139a1014871847d07da037c08e8070823f4814834821903de0ef434b94ad1906144cac6811f028a1004674847c8b63195c388886510ba21a48118fd729ad13c6014802d052e092a277c0e509811096add85b0884712ec8ce438986961c7c4378fb5212a094e38586cb1f89017621182530f1e1b8c017802b09de47fc43187f500ba528c278851d09920e24a0a855f164219bc2eb882925fe2564212897c89df1b8c8ff88630fea528c2649610871324bc2af852925fe4bb49d085d684a71e3c45687a30fbe0e2437184ef005200b4332822d0fb2507c12944ef8aae)) (q (ReplayFast.packedGroup 6 0x30c616b86f693032604696819d0336346a600c4e71ddd17862f085310a5e166c2d18c010322038ca368011006d30062f0859b0b42168c2bc819124f2334c9b78d1525723004623819d1861345629785a10b461a8c68a8d350d4a34dc8b04d359a2a1a8c69a8d37a68e4ae269ad1650879345662892b899a70644662d2791323266468a8d33033e374a2f0d4ff0bc123361f584c68bc33f7c95486a3055a34d40c286a3097a17849548ddf0fda32522f0cd35030a1a8c25e818d198a4aa46ef85370a6a3f7c6f188cd017e02ec34e801d01121cb49c3947f0ca209f46a88de907de1bcc2258d0d0bb634dc42c89911ba639247298e450bc2390a4c8cccb0336264466989f51c2d37a66ef8de78dbe0b2437b4de3a5ae47126f0c29304c5233646686a5133229cc68a86f306e639226efc6a30b8a170c63691069bb74dbc0a28b8127060fbc8834d358d463f7c95482ad1a3242d469a86f31702064493c8da5919a26641b98dfe9a6b346435184bd1bb210f469a81909b2f06746bf4d35a4f242d45c08d15833a066c69248cd919a34d40ce819b1a2934d669a81a11bad34f606e80369a6f39bc7208ce11cc2397c0e38da4953f378c69e81a11c7522be54f8ef290b334dc72341db9b2e21640ed88ae9bb33fe47354dcf86de3b726d0c3611b9644e415b81cf1b41373604080a29b970d441b09139056e55926e4d3ed1b690ffe21f801d07fe4f5a3cdcc6f0a861e6a6e2d0090a9907de7f881f705bd36de01e8e189b6b18fc325844085c718fc325844884bf0b7412f82e29b5f0af416e412581ee04923cdc1610a821e6c36f4da39b4614e4953818e9b474a9c0cc4a77807a29da6d0d477266936761f3945c9b370aec16f4d9790b2373a68ccfdf254d2e060a2938a8447088c3fc4929a68a24a25a9cb5317022d4c2418b669a1b34646864d9587c20f125c8c67b1721364e34e82829b23240424488f88be30a4c2f84d8fa9b61aaa66ec6570cb65682665c02b005e00a466542f3842e0bcc0fb4cc5998a33726c3c19f1ac529de0208a769a1b34346c8812f1b39175e2eb8a1a9b070f0c84f4cc581a6331266eccc501ae033c66e4cc9805600b40148cc8978f0ce436f46bd978e1af40064d239a4639a26bdc3f908ed35d632196209a5b34b40cf8dca9aa300f46a84d6f8336393268cc1331a31348e6918dfa9aa700741e14d51808200fc6f94d4b8ef2072a6a0c0db23c134fe7358d55033e37f269bce6b033637f254dcd6b1d02067c70843dd87d20f7422549ad935a2a6a698c0d1018a35fa533c0d514cd343609a81330256376248fc91f1d852fd66808bf51afd3196632809500ea35c23fcc0430ff134269c080a2923f0f6c48f49ad935a06740cd8d08935b36440d08d0c926b24d44d64d2b9cd63b9c1b78ede99d70b9c1894cd7a5ae574a662ccc5019a03546754cc599ae03447324cbf998a34ac06880cb197d34ae66e80c51a79331606680d5018e3312693c8d71535348e0cf8d529a3b35fc0cf8e229a3304e40968d929a17010c06c807094cf031c6bf48ab94ce343a405c3e510151ed667b8aef166a0ac459a8aef173222ac19387b5234534160d881b300e133f62c58ef2901703944054bf397e6131a67bc7090dc24952678c29705262822674c36504912006097880099070a2c6414c959caa3a5c0cd8e22990745445fec37106da39ba54fcf0d06e63a5a54dcd0b1b36067c6c745f18d462a6c2f88a9e968b067c6e64acb83ee3fc41704aad840e4072553c243013529de01d8d1c94eb03c408d4a739c62067c6c64a71848a2fd2533c19f1b29222614b82931111202e9c0880a94bb01049864a5384fa4b4a522c27d06c1184e3af8612946f19b4af345998b32477a51ac9d10ea1288e0a28532941f053c9cf49f587a64eaa090c2ff0241278e7368e6906da39c2169c2d30dbd276676282011dbd000e01d844f079a000a4e8c2112971272e15f89c68fef1ba43fb49c39a6e38d40d08dda935b372471b819f1a5524d649a819d0336346246bc9ad11ae066c69147c984f61f224d6ce3f11ae35024d0cff32cb606d24c8c201041a37ba4bec97d1322341420a8cfa9323105c20c8f589317355472381a11bf925f67a98d01083a3dd24b6cd55089e3bc24b1ccc7089e33f248ec209041a3ab23cdc38d0579178e3cd85e312391a0e34192da92a30d3411686652c8e0c922dbc5290b6d250e2e292d6927f0534074871492731994b28492f808633a2494c64b0c8a11da491c0db26ca11bca2447cd87a61f3424c43ed81d61adc1f684c09237177438648e1829e14ca46dc69928c113ee8738379025a04ec27d48d7833a270a468d023242d23366938e33033e3712261c51f098655a245ecfb7209922c626586f123b507de0e081f691572bbc08c8b9890b3043c457819b033e34c2400c135027236422ebc48f0bad1fe606e80708f4f011c10c80708e1f0f74a9683a4865b08b419646ef8c8218f4021804908f9182e9588f768be32ac42418aa28baf120c5284519848e1734006445380be484459c405f80be2c3c2448b0a887b391c72a86a51cb90d161218cf0867f146437a41fb8c8618f40fd415b8b9a0f5c30540ab84f61174328400d82b628d40b1800c80630d54850400d82b628d44558345067e299c0ad8a35001a29dc45586e300620d1c49f843d0a9e) (q (ReplayFast.packedGroup 6 0x34423d43359b123a7c0ce8e58864f0c743028b40858739846fa819f1a99040e08186f30586441c164949485a33bb45a28f3c858714ac3518dbd02061bcc35184cd1f8212f46938de6834714b4af582f52031040e0818171099a42d41684103820605d480981030302141c7e0927902ea3692081c4cd0206151449e94311975040e0818fc1099a33a46db852d0a5615f42828507014e068c9c9816b18de152c32086471b3a102420386df058629dc4c585f122d60a120d1c19102c61a8c45786f7032205541a38335014a45e4b3986df055e017c19387b921a21dd443b81a327c654340d78bbf0aae2dba19ac191014e03b403886211f761e6a081cfc1099a36dc296852b0d463754aa08bc30e261bdc31391951a1a029c08183350c7a19042a285050a0e0e34225816b1b95112e8bc808700ce00940e0844a9b971c4c321863d01da1e9c1418dca9bab13348bb854a9a3f0d9c7a24ce99b6e372468f954d258a05ac3ea836519d23bb26dbc52b0d4636dc6decfc1255536de3518dbd1f82349c29692cf0d4633fc6db85070322550419cd4950faa0ce26e5c36715350ce619c8a9a9b7b3f0425e4db79f823d2425e4d2f808236da168c2d10dbd349e9f682e29a470f9c9e44d0d8e2618fc36f4d0384923bb267fc0df2c9533e6325864508f1333666682431ba933c67bb929b1df9189e8ca83e70c4e5372142c285184d33567178e5b0342362a5fecbfd1ee6340c20b8f569993410c8228cb097fb2ff467c841519fd2ff620c841d1ea12e06149829714152a7e120824519a90ce619c836484cb4b1c35541db84ca41f40ed48d784b63a820edc6a304ca34bc132872b03b61a8c46b8a9f1992076c0bf814b02e64e1421e83ef0abe14ca46bc1db11ae09945c081711b7a1cac3978ce702c63ffa5c0c1db02ce235e13288d6953f06242b48803153d175e2f1935283b7076c0a2826502461cac32292b8892b0064a364287a4c63b4c05141db9a1a0a1c5c082650d4641f493c85d707d6125469186a320fa0394260843324f2076c0ba8e011d41076e0ed8d2709ce26022ebc26520fa2e0493c82871322175c0ba86f317f9125621b8cc8850f1a8c1328b8101c24a9c143917509290a1e5c080e104ca05a48ba907d245a4a9c29782870b5a33c44c54dbd8de6320a6d1c3eb205502ae0558faa9b43033c0688ef2970309943958b81242a574c32482b919af058c1a14b8184ca1cac3228b8120fa1a8c66b8a9f1b460c646d091389b470994397835122ea0d826d0c2cf070e34da66bc26522ea0d443978cd706320d8266bc2650dee0fbc1a8872b0c8a18f48ba872f20ea335c6e58da121c24c9a678d0fd19e134361328d0c9a6f4a0437b4a9f8c8e18f454f84450b4e3f7cb254d2fa2ea0a92686d175252533262d384bc87af0f5c1e88f4c997f04cc09c8da894ef36f47ba84e71ea529ce05f899091af1cac32385488bc3235c72d44958a6214bc69b42658bc2099424a8ab914e5125613285e102e612543948a7727da4d1497084510f3529de2f0826514e715cc697854126fd125613285e102ce125248ed6331ce51ed615e82e084cb15cc13245d79bb229cc69f86a51a3912569bd8a9a888709f48c242fd82a214ca13cc0c7019a331a132c6a304ca3f7c2bf964a84cb09942f081751b461a8c1f7853311c21bcc9bd8f870afe49e45fe42659b46178435183ef0a664ccc379937b11c234347ef92a90c0605542a0857f0a72150c36f9179197e377c394833904f2443ca66843f0886194c3389003071e5194b358f870bd20dfc17e870d033233241a38a770bae56bc48e87b5115e122424a82648f6b3bc41b98e908baf1ed453682971a7d09e62f085391b460fbc47081990bc2368c35183ef0a664ccc2a0937b0de63f7c4708ddf0e5215fc8bc85431bc63e1c1ab86a30cea194496b82790bad378e2f08da30d460fbc299854126f61bcc9548fdf11c215fc8bc860f1f0e506c0fb85d7915e37fc69f8373052e35442eb4ddf8afe45e454d4bfda2a22ff469f4da38bc2368c0bb8de307fa17846d180811b92150422886f70206377c0a880251d4a14ca6f1c5e11b463f7c6e64da39fbe368c2f085410a7211446378de69a3b347474b4ddf85761b7a2f0c5730bc135467378ded05ce39824ded3851269189e21f8673232a111c1fd83a08bc31a8c7ef85e12c960fac29988e108ce4de40a892a9055a36922f0cfdf25521a8c9538d5120c6471415685e10de610f22f0cfdf25521a8c2f089bd055a027c6a8869d08a215fc8d48bff24f2134c26a86430ce21bdc0128d9307de07b43134d518d463f7c95482ab254e26f49aa8d50937b3f7c95385e10ac626f2697c14b0a660fbc37b4d1f9f9610fca6684d307ce46f24dec43f10060642199c6db0db226f211fc23f06652d163528f46953f18f4acb48cd953e23340ce8b44919b34bc0cd8d1e8bc323342d185e10b36064c9c28579198a0652466c6a325523f7c15688cc9bb74dfc37b48cd8d463f7c46692a71bb6052c9c2853307de10f26edc5e10afe1a8c7ef88cd254e4aa46d192791aa3376c4c84d37806e01641554d359afe39540d08e2284bb097472c4d2b84e64182641cc831a5534b60718036887b376421e819b192a21643528e309a373a0468ad1731c9d107e236841e99a706746b545e18ae617840a5853307de) (ReplayFast.packedGroup 6 0xd1c3eb80aa8ccf068c02889b90cce15f419c46678346014459c8bbb0dc61e3c44f87d50115164e006910914d1164659d831d14661b8c37386812a2110be86893da838f010c02484748347068c2c881630a0e071c2c9804301ba10ba2c9cc7d132116460d18163099a24f44e986de890b120446641a3890a164c2c8953302f2071c0c2852d0a5611a40d145998d2235ea2c8c1c70b3231f414583470faa0d940d7837b1cfe1f043df857b212a3e747dc8590853f0a7c15080708b270d5c1a38051038e0a2c333851d0aa6164c3c7c0510a3a2b42333cbd11692197e0d7889b2119164e93488f711fd0ce62668338838f071c242c57d2a7e100222cc35f2591108633185550902217a0e3c8d72be613348cd81c70fae108426688d7068e121422c86e30b26405c43790952a8a49345214593963a2d4444f866315be135c3d28b8320622a8a22ccb6d16762e1c34384591566164c5db85bd20de21ccab78a6c8b272db44c290310a0a4e841b2863b1e660e4c5d8445987e61a1c11880af08b22edc2de906f24e221bc32f8fb51762199c7f7445989ba26140ea83a704ce56e422c4485838e10845df8b3d0dc6229c53787d523a62bd20e3d2c50b26235c4518421068e071c2828985090a1b8c1a392c302aa3ecc58e831d0d0e1b9ca888a32890b2cec5db906f10de3ed424291c70faa2bca333c2af102d164e9628421177e2cf49618155168e29ba242c1552585108626688d70a3a13d421086670fae06bc3d784850b2620347ce882f202e41bc392878f171d164e28e85930b2e153c23f8163171a152a242c51d0f5e06bc3eb84cd00a20d1c2c887bf101a0dec1bc85930b2e035c106854f0aa211fc58b897512e22d5c5c69017090a4f642a2886f02aa05c40b585071f6a3f4c8db88010f41199e21084cd11ae147433688a30f5e4b140d783470b22199a3d7c1af16ed199e1fe851d101a164c2cb854f08fe54547e545919f3a226c80b8b248843235c3d787d7035e0d1c28e8a9316f22e5c54185510902199c2c888130fba4c2c2108b9517911ebe9628599899a235c1a3851d035e16643eb8a930f5d2e3632086470d7d1ebe28e8b79172e1544240859110261f743d78bc9059e00ca2ccc8d70cda0ff40d7851d0ac64b0c0aa8175088e11fc61585530dc616645c68a3c985706bc5a68a83236e54c42cb4a938aa62a4a5cac38f0c752dde2a985930e76484a5aad06f176d0fee336861919a212dc05083fa920f19b4a8d48ed863e01c246bc051068e147447688d706aa1f5c48380ab81562eec5b58b850aae4bdc83340ab835e02ac2a88593101a1cec7ce9213202e2e4a055cb5501562dd2483cbbd17a22ddc5ca86e3224d235e47680510a3a0d5c3eb8ad1068e235c59c8bbb16d62e149d986e30cc6155c1f9890724e5235e1a388d7035e226c406885d0b2649a45a9c55116e92b465688bd091af235c5a448eda58a443c02883470a3a4b0c0aa816b11da2b445a985531f662ce25a9cad11f6623fa568c6e3177a58b45a548ed977606bc4768e8091ff2ce40d788fe954f15f40e349998cba003247fca931671235e1a3926910ce1cec2a98b151f5a1f5c59148a78aae154c5b747d791fe3f02090c61927e23342055d2f724d1014602881212cce02ac325863f19320e3cb128ca919320e3c2e185c50d4614ac296846921ca19545f68b528f973f544e4427584ea0d9a3d3c0dd201209da1fdc3fb088d1426b268e4c88d3010c69e4121824211a40bc8fc088d33ef4090433991ce1002090c05118fa0484283857d087a45ec19c443d932234ac68d4121899a014463e95511c7a2d147a28145024110be296852b006d0fee1fd948c88031334a9443d79f023ddc2c58ea0838f13341fe9528820709ac13a865081571a8c02883eb265e462c9574051820602ac0c2805102f230d4628819b1855014605581c7220e040c0c286a307d6326401793ed0c8a192c27a85072206062c95f840b18f632f46288c151942034c62a83d7026601420e3c10302f21a8c08180ab26660fbcb3987a70b8619147fd86f3031606346408c6718b630d460a9675038d02ae081818501550cbe6b58e110342393a124c8a70019068e0d189908157040c0bc80ab0a0e140c296824884b71004a444249808a52546259018815702ac37988d710b20924a4a857d065e23b20d1c507154d02ae08181850156141c0d18ea080a301043a080510f961f5c21e41a38d46040c12d81a311fe12f20d1c6a30a56040c12d92ad01561424283818b09ea102c2178f6b03463e1477e83d708d1068e0d18cbe88d3083c069804119964a4439a87410ea21f443e5843d19f60a5c8fc443d87024a641db425b820605e421e40ab820605e435180ab1bb2235c56889988157040c29586a3087a096c0cd819f1a6633fc06f8ad108d2131c6b784350155096e3518dd3033a096c5688d2498975544625439185260e4265dcc99071e4aac17184bc968b57dc7504ad188ce33fa553c1211e8929de2668fca887b10f42838cf082434ae409048fb8cf623ea080c6dd0201179e9f685e688130f342044a759ab639c2494c0d115a122be0678aa6914f197467b48918cb2229a3dcc047112119564948cf88c4f04ac53a41c983fe07222f8c52925fd11ee0a090d8876703141d944578d16115a01ac3eb0069112e06686548813)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba462380d71875003e37c81b917b20b3c007864d0c7e05bc64c838f0c9606e40b98449157219142e285c902920c64995828321762f4c62f831f0b861bd487d85b3231e27dc2ce81630ae60d8c6498c2109ee3232167c64d03721bd463882cf21f6170c2e2918f097616cc0078645063223b488f81630ae60d8c64b42cf801e05e4167459d9932170c4ae839313390b3e37a85c90b8658dc619400f8df206e42ce81490b86171437a90fb044a463c25d89f7001e0b3a2cec6f90372191432685c30b8a0c8418c831f181e0644a5d859d0e561bd487d8be318e2463c88f89f6983303940514c0f8372039436c86db0dea43ec112800f020e012c11f4807993632620dcc6f9186e06e40b985b88373386c7108c3705b21614002c5c50b921bd41128319265647646128c1b183a387c00286f5181e326401785c50b8e1d1c0dc880709ea4e8c60c8371047e34549208c7a9833312460c85251889307661f8c2f03363072710cc3702de0c64085804b23b208fa70fcc5b03fe319a70acc3f02763212651c21d280930ce36d82e08373303c64c802f037130966128e1497f7010401d8bfa837352dc0dc8c48981f32641e983d519452f8e1b18c0e8667011c12c8ff5066506e664c802f0e8252dc3a78ca3186606e45f14e1b8b7238660c58c36981f326464984e5181d30de64c838f186d385e10f8c6c993f087c16d4c05993e301270acc490262306260dc03f007a306a6b6c69f1ad9366e5f69675001907ce9698d9b03e511b6236869108ce4f9435f4cff88ce12f24ecccff13b129de53b85829b8f3cac79485871e4934a66e3819f1a51326e1e583d51935384e97d928299c7338c7a04e018cda53326ffc5c5080648a26fdc05103b529761028a5c8d4b1a947974df3895216ba6f7ce391dd937a6321913c9bc703c461c4de18d4a127a6efc60f1f99363e2c284bd1bb23a5a5f3c6ed17cd16566c785949bb337645a7848f16f937662449224885f10bc7f74dd58902567a426c6692c0d187e30f884c9ba7010c02486669ba30a345304b038dda1bc45814dcf8a5e27ba6e5c68523ad36fe1468229049936f61528eec9b6f12cc3368446875b0ec443283ad10c536b696f86ab01260fc4aeb4adf84662b7a30bc2b705bd07a60f486170bf51c3e1188de087470e8c3874dab91da1be26d2c9790de935ee0ea928c9adf07c494643ada19a435ca5f964487530ea41d64d698e1217dc332800c8e93132c3a44d5b846a0a8a69ec0cb28b5349e37882b1222532fe99e8724950f2a1c8db49e3997e278a162d2271f6e525a11cc239058a070a23ec64518be11f268bc6410c8e1ae265dccbb1cfd32fe65f8f0106e63b8a686d0a322ea4a9267fc203041a3b0a67dc279018a350a4edc9db0a9533e644792ce99ef0b2c12f4ced841a083c781461d80da0194262460b8c163a8230dc61d0c3601c241fc07700fa331a0a1c0450286264c09346af907e396a22ec45d0d6a1abc9f2483f9dfa341c6e18f2d1e26507490e883e99d303a47f94c439ad239340d08e0e860f310c18345898b123be2671cf3d0b0e3d0a665c10306cd118e9d4801d08c532fe1b88dce997732ec6b78dd088c311847764cbb8336383a62ac19d0336345a615cd691c1e067c73f43b598560ed2625c65d29cd30ae6d684df09c636aa1a2c4e71b7d09061208eb1068a3b82613cf7d1c5a13dc7b445899dea16247344bc387fa100c25e4bafab2a28a203cc07b00f220c25cac2c1061109061208ced048e3aaa120c2450482338a5bbc5532b7d2bb628f8aec96ab1a4c6134b53839a0b6a4ccc665133108f6328808304792b7e0f6828295a3190c141485f996e32cc2c48c50901b1c5c406458d90be1632261c48f0aa2130a553c36515470adc18c956523f52036652880c95271b8cb1c484b8c064c3a406c80d24b23c6c8fe836489c31384425480d994a20340d78e9f0aa606bc74d851f247d20364068f2a914f229c9c7481390263e024e9c6811373199493649b38dc61b0a4b0c2331f6123fe43788f79f6a42544a848ed864223b22c6c58d1d39235e66886f4896f12dc2588070919b01b4ae2415b8416056a2c6cf730b1a3dea45fc20f0e8d229e8a18e9b0b0e3a5a42fc85f117e3a6242fc5890b163dba202c0e50809204e75085891efd04863118120901b3ca42c48e7287f7188c1fd480186ca3d123d9c55316a51ec606f87b08f1f3dac7c285ed1db5199e348847c8b230fac9f541a387de0fac36040ab834602ac5e180ab0b22010c022818502f208fa2c9c9b3072625822c8c1a30156159463744018de632ba19ccbaf07262daa0d6cc5b197a082c0d6815a8347068c29580ab0c9614b4a9c84010a0e15ec9a48339216a31bc0ba8055014e0b8c25f43398c8a18fc0c2856302f2588c312823f08d224bc35f42cf808608fa0d1c0ab1932170c2e28051068e068c5dd8bb5175e0e4c8848b6b154e01aa0d1c0ab0c9614ac028851d034615f420041a380d617143d9864b080215ec83788750e7643a465d80a718dd02ae1ab80ab2a7213348cd81a30faa199c37182cf124e240444f89c4859f0d1c0d180ab292a0abc33384cd059e00cc19c8505130a1e3c2c895710b251e3e59e957114dd199e0d180ab292a0abc59d89c114da2efc19c957f0a0a43444c2887716a902ae0d180510a3a199ca808bbd258a) (ReplayFast.packedGroup 6 0x186c35c425b89a207b412d48ad86a24702234c86f212a11a244ac9cd0b8d217e1a58fe28b3b356c2ce446d88da2d12429c6f905921942236c0df22f10016002846c8edf00143b7481b800a384a403c00519ed1fb60028cca88bb001422e42d3800a0b4a3eac00512c11f2e0028fb0880b0014202423d800a08f2081c00502051ec6002938a883f001420f47a7800a379a3c5c0051bb50bfe00282fe8123001404841e5800a079238ac00510a502c600280b08857001421546df800a2cda36dc0050f611b6600292848b9f00142e746bd800a1f5232ac00527c9116e002845a8ca30014a4a464d800a4062325c005201d0236002808c8c8b0014a82463f800a5242309c0051bf1172600293e88b8f00148cd4083800a020a13bc00504ed171600287ec8597001416542f1800a0bc22e1c00526fd169e00293ce8b3b00149914593800a4af22c8c00525ad151600292b88a330014960442d800a10b2285c00524111426002850a89e7001480644ef800a194225ac0050dbd12be524907b14351256458903310d911f61c083b688d31b8cabb44498c86192435c442f800a2f1a204c8952bb10aa67b282a92a11100615b830887c726b42728980876741841b8c0050f4d0866945831c83ef08640fb43638a1239fa19fc3e31215012e1e9804a86730f6c6f043338d1210ba174c9db212d096e0e3825a8127024c67d42e386963eca0d6c12f03590b3e295833e850f0d243c542858dd22c0a12cc69915bd090e2d0859083d31a640f4423f80760eca10fd2bb0509032e1e684f28007032c00141b9805627d20adc02d02b506b61018cea824b1b94456410782824b3a025c41701a24e74882849e801f12540c8400981ee4f32002c64b001e32641c781070c7e012c02a805b001200142d6812517e64d748f68dd2824b001402581692169041e0d6804b19320e3c6da800f0086002432a8049000a168c65a8ca7180a10544ab404b800a05fc36d810700960b72055c6e100d70d3450b404b820e00140c180ab001306b400286f5001e4144024804500121694463806a801300142c28125001e0124021804b02f60022025c12519320e3c6da800f008a0124828859d00963272092c125035b003c46c8004824b00140079051009201142cf856900d730a42ce400f98de003c035800502fe060c05586db05b902ae37982cf015501ae37c806b193232dc26f8cb280d71bd4112800f000a1b6c2e185c902fe074c170400f800a003c0a7804f00d616b465c406b80d61bdc03580050c8a18fc16a86b9030206e411095fe80d7003c00286db0de60c14035967e820f0614002404b86c63262007c00502fa30da002c00f0096170c2e480050db6505c16d400999320e3c6548ca117d225f42048c08800b012c00281510de6088408382d9024a0fac0758009006a32b464c838f0b8617145f687ca824b06b400286f3024a08fc00286f3020e0b6400781510096087c002863f0de6191435c804b044259b211fcc510c8a18fc35c8cbd195232dc2c59338843f34b40554125800a1bcc08382d9001e054402585290a5e11a418c8125015605bc11f41ad820e001400786f305b206240554107801e012c2e185c90db60ba2055cc990b86322465e8be90a32316a035c6450b8618fc2e286bf1c2e1bda025c00f0c9a3142007c00f0156012c0078005009e32641c7806b1b920b8c63886f707d60bf4259881a80d7003c002804f020e003c00286450c961b6431f806b035a1ae42d08544835b001402586f32cce1b6c16f406b800a012c298852f08d2013c035864b0b4211f46d1406b809659bc18680050a5e1714007853108d2013c14583470caa31bc0d681db172234e4035404b800a013c025800f020f114463740ab82e242d2025c04b043e1bdc0c382d90371012e002800f0b8e013c32585c30c7e02ac2d0821f048612d425781750dee001429781430db21b6c083804b0bc1090e10f86f705aa06e42e28005009e087c055852f0c7e191435d85a101ca0a1c277421f88020012055c00f0c8a18fc35f8c99071e36d4055910718de06b664c85c312de0e4c4e740ab8c8a18fc35f80050a5e4d1a007c18b001d013e29480aa801f06b4007824318e21bda007c1ad0dee00140278179001d013e32285c30c7e1714b33821f0d7e31b2007c1ad000a090c2e285c7009e02acb01800f193231446548c5b182a30d464082090c265072121ccaf035b05e40d641b999320e3c2e18d9a835b00140d685a707d602ac17e41ad800a1bcc16a8c99071e192c31f85c50b8e013c055960318460634b1281ad0666314c64c802f18a232a460a8c3517d204cc4fa41ad9846001437986450c7e1ae464c802f071e170c0dc91070d7a06b464c85c30671013eb448004801f2fec12c8c60800b1be461b8005048632641c7864b0c7e05bc224800f0b86217c0274243986e05cc002d0b5186e00140c482d90316052437a90fb18e2002463d824318ce0dc4085859286e300fc64c802f008a0124612880706e230b45eb8a9f1a75164e38a80df1361090e64c802f190a30bc70a8bdb18ae31ac62e83d5048600fc69d4005801e32641c785c3000a36d499f804f8b2631ba002cc3702e642d402793411c3230dc16c8004809f013c61b464d98f60dc4644436389be139c60942e9a82e0b82167cc99071e18fc2e48ca28373)) (q (ReplayFast.packedGroup 6 0x110e099845f08861e9c6d3850d1b422d82286c5850886216477d850d1dee1e9c6d38ef31c8e2cdc7788b6302f633bc03b80970ea220142924b6388322d8259bc44310b23bec2868ef70b5e1e9c6d384df1dde391c13d8b3696c305ec6774b37a6b606846aa4b0d82ce369a42cc16d02ce369c3d3cefb09c61dae77b850d8b463bf222fc59f1df9110e2d28efc84f73bdc13d8dfd23b216442868efc83a30744a4c427b800239ac0b38e471df613d4087813101ea262c77e8eed0aee15d413d87c92a9249e4779807319de368420c94bb012e0d943a882e50ed509ee2d28133800239aa043c45f234d000613d8cef000206a459b88591a7e37f477e93ff1de62d740438b0d007a3bb409987a702e605c477d841916c20b6475681ff1d864944a7f844296c3407416c85e28f4f06a459b88591dfa1e9c5b04b5f85ee294a3d3cb371b4e09ec00081a91dfa21642a7819909c63bdc2a086f30f4d09ee59b81a91a7e3bb442c80d928164d540bb816f04f63bec6d38dcd08563002000c1a9166e2164641800102ea33ba000cb371bfa3bf40d48d3f10b22d7c5b18c831dda05c46d381791df64ffc7798b5d010e2c3401e8133083200043a38d1280032764221800127112d8e0d48b3710b234fc77e93ff19fa2d8629c8efa96bf00ac0148da702de33ba5aec3d9079a0f4c77b8ef11dde2d0e2378505234d2cde77e8b370df22d0c28685450db239425adc59123b12d3e2718efa9687151409491fd166f051477e888b26d61642586c0c301aa02ec2338ef2826704ec09c812d02663bdc76f8dfd1b4e47649c282f50a0612d2581cd3117ea34c463245878b0e3dfa56cc55720cd2b4e2ab9186953b14a44ac4a9386d221241414a778abe16e22dbcd450c22188c2f885b71fb258722dbd4c1148e12a42db942f0282036c6684a478a52238a35cc6e50e9104862b48a47299e1ae4259866d0b7203840d881212c4d291ea6786b9096619b4298962701420482520c0451321285e07192ee8d73561c2598d170ad236dc07186b90dea373c37b46b9ab0e12cc68b85691b6e19b435c869300b2038c15148298d3e1a644144a079a9a0b9c692495f8a7226424aec5451ed9256e29481da92b3157c2d949419cc61ec2126c665142e507c1264925808a442a44cc54502511e966c08fee8897224422547098296144c89c470583a200ca335d4130ac629da30dc18b05bd18161a58a9289fb1964a4344af852e0a4c5038281149a1a74a7a8297095e286c1c881190526281c1408a4d0d3a1a8c8ba92e10afe290c25e8a3f035e122405b44af852e0a4c503828120c62932140c28107221af414b84fd05020e4438e88990526281c14586a3095e21bc43a90950eea0d9426688e72c3a290c67281af14961594ab1854b2576055483f428189fa0a5c37484f5145a19ec2078a4b19ba0a0227ec2970526417c503440f9f8e103c27e839109960d5c2b29563232a19ac5b88a490b761b947f08ad9062e29241c884cb16e21b942dd8fe1139a2b6227ec40f0c360e4427e86e9208621dc3e3886f1f6a21cc40e878d2b96290c4af844a89fb0e4426586e9208621dc3e3886f1f6a21c486b8873103a1e3428f8fdd09fa0e9c22586030aca558c8ca863d001a17e43028a468c370e44374904310de21c486b8873103a103c1ab87011922132c8508a4320f2043c2b291951546003450d85bb0dca2502225c67b0cb60d241168287052e46dc1a983770d560dec10483db0272112a207c3910dd2572c58781af0e4621c443a90d70e760e441ab91c924422b0c2a78317232a27321c8c7a5081e0a245b2861b0e0a35cc1c842898512186c586428985122d841a587090e1f1b1447d470985122d8433d865705010a261448b0d06960a24586840f0abe3ecc0aa949f169e1a1c4dc8a4085131c3c4928b5d12b244243848b5f10ba0a247ce9203153925664ae840f068e27f2492c70f057e18ec40b911b070e51fa387cad30c3607e4586461b881e257463c40ff825203fc30d440f96b61c3c2078b65124a2d8c1ab963516c24f8c43b87c712ba31dc5868a4112730d2456f492596ca417c586834b11362174934470f8e1e1e96b1f8b628e1f1c3c5868b5b0e0a0e445208b0320c62b4a387d065081f103c54e46fb8cf60a5c32d822d26e649dc41d947b0b161aaa304d3e31f3e2b7a207d63f16c61c1420782570e0a0e444ae83511949103e5ad854f16c6103c5204391961a2a745b1834b072218245ae865d124a1c243d2886916ca1f1c59b837b035e2d6a304cb6307222c3454e86fb0632182237dc34b0c0618645a18b608cdf3ed484a866e8c131bec3048b6512722902304c95d095a076c5b04391961a0d2c54e823112b625744ac8ad3056240bc3db90d11fae408c40e88770f7e2e445ae907716ca12b45b082930cfe195c96c83912bda1c3c9d386ab061e04e4063860897232b4c54e942d16192cde59f8b6103b647f2581c34d0aa6496c7b24adf835e51ea3a4c5bd0dda1d244364ab984621bb40ef90f4894f1ba42534a9f82aa32fa0adc12d02b5285e33285f693eb0d3c3ec8297210510c6438882e884f10c421384ee93b737a4141447387de345c23944798d2211e2025c0750095273e289928c939b1ec455149b18f624b224b7c3691a05258608186be918f1c5454d461ba3b24c1416e44d18cd2) (ReplayFast.packedGroup 6 0x1df626688168eef140c40d411d899a56340a2811d0c9919fe1528abf00010fc66e88aaa84c70a4c1a586570e0619fc11882630bee1b1c36587a51fde02943db881d106253541f8904884c708c433f870310ca2174811881d1fae098ca6a94c5014a11fca3a4769857a12d23b3c01b057a23b45a9461b8c360b6a3aec5732bca15223a9c68f0c251c26344904c8d5315448da46438afe428a303c73b2441177633e83f3090611522ccd2f7226904060ea81008a8b26f40c94515a3da3d02289c2f10df1125e6ca929f0de9122e3db887324a511f633d865b052e08b49b98349050e20ec6d6444b9cf2361c7044387a976272c1a88317139a0c641a892150b2203ec8fd8317057e52ec626864304761ec4a2f8309070e377c2894437841a084435444119f6a55fa041ce8119a6393a030c08300c10db60c9819705eb03840da427b85ea145213cc04f10a5091e2a291be83ff3edc0f0c67b0896415208dc35f1add03f689490a306c20c6415b8ce723fa188c28c84f306121c24299409981fa46fa049c0991aba024c0be81851a2236246c588d90b46138c6c24093808a02646ae80931aae26445a2854101370b2425a409982360d2c08d834f0136350c04c81831b1205ec688816900ae015402c88932976139c6ad82351ae20004444880b1bd222ca08dc09b1a8602640bd8d11030658f46c4816900ae015402c84e71ae2202c08d894f2976356c6f48235030f457c000411b8692026c6a18099030658f445d4099998e026c6a1811b02fe362404c8d71083a059c699883f0126355c0238d4d05b210446a340998136350c08d81671a6620fc66380931aae011c6a6801700b60b646a3839d048e102c04c411b998e34440c3801700b60e8468880451a4a0bec3b187d3008e353408d8d470256026c6a180491af2016418085cb0bba363410285ed07a220d43038001035b1a8caff4187808a34940238d4d198e046c6a3809b1a86015400a8059030e09140e980010c760ab20c3cd71008a349466382fb0eba1d8c3e887531606061c2728d84830f16b40248d790796024c6ab80471a9a09ec2288d8d09ea17b423e411b848e348204dc05700aa016402d809b1a22046c13c8a671016342421b8d7109ce362208dc0451a4a026c68882fb0ec600ac09680931aae01246bc80471a9a005c52e8d8d0236351c940827b1ae1046e0228d250136344417d87630efa00ac09680491af2011c6a6805700b20c040ff81b70e86072c0eb8747198e172c6bf83cb27de35c204dc0451a4a04b40498d57009235e40238d4d002e016c16c8d47030e046c66382470e8623a43bd83cb0ea235c49d6809a823701140d4811a830f06a40228279023705bc4c84093808e01146928a07035a024c3b48d108127061c6638029009235e400b805b0236350c049836d07a20f2c6c68d71073a4a049d2840b1a8e172c01981e086db06b402380451a9a3494097852501ea0dbc69981711ab9046e66381ad008e01145038d4d040634940978057060205f40b38d5d1a6603d46c5811b0ece0db400090d90b4a168c6bf8d8507b24aca0c3c17b030e122c6a1449186da0002245c36f1ab906b63c080451a4a011c6a6877709161eb40d6448b809235e46bf83cd008e0114503887d1a4a362c27b8d851a9a080c097830103ae1d1c6a185a31202122c24b849111f224442cc88f48f030114023830d08011dde0248d79008a349427b8d8500b6015c27a89dd1b1507860238d4d036e0114692805500b24d8c3bb877b0f021d440f088af04ae1dae15580008ed31da4313452584060b9c61c427b89ca1bcc6c24133809e3f7a048cd172c29000613d8133000239ac292809113161d7e06d875b828e06d2292c133000239ac048827b131637f47238eed110e3b7c77e8da70a4a33bc9db93551de209f443d8ec30eba0b9c3b3940d27263bda292cda702660004735809104f6262c6fe88871dbe21ec3ae87630ece149431384f5000239ac0488dfd04f6391c77e898b01b604cc9c981b51dee01b4a0689231de1149609980011cd6024413d898b1bfa3bb44438edf1dfa0b941738ec304fa50649698ef31b423ab45ae928884f7149477d80011cd604cc0b38da704f635549c9875a84f7149477d80011cd602446fe81671b4e05a4677875f1de604ac13d93c30ea21d84084475f800239ac0b38da70a4a3becb40875b89c63bda13dc00104f639aa292c001116d143607092a688bf4e148ec84438a061642181c04f25510bfe23386da84f702446fe80f501e22c34723409184f6369c0a081331a820c046aa8eed23c24b3c07080911de633bc76f813505fe391c0b690bb1df60c0c4ec84430a323bda17fc1410266350477691e100d24b3c77982ff04f6369c9e080911dbe04d46aa80e119de01d4061802b01e63bf49b5850d24f6095c22f87512786208c9ce88791df6102c77781850bc63164932875f1dfe206c48f445f84f6369c77680911dbe04d422f450d84f6369c77680911dbe04d43ad845f8ec24dc217fc44d12da3bf49e685112cb909ee13d8edf01ee3bb498991d902f60bfc0bf830319de3bdc77d8ec313b204f401f845e88870314014844288bf00a40a0813323c24b3c06180db1de63554221d145278509ee38a8efc826704cc3b584431bfa14346d3851d08be09ec9c2450d969e117e000845f1cd5))) (q (q (ReplayFast.packedGroup 6 0x26bc024804501520456b298f6a815b015402d95330e26159c37784c0815300e402585a50b5a3dfa01cc04b00aa016c13f8039073e158c25f40398092010c2e9835b2ba2010c049805700aa01240238039008a114423a89951106279c05780a9015a23ac83181b5123206bc1618ded1d2207740ec8111022a0ea223ac04b00aa016ca9984c488a30154025805b097e443c4e0435b8e3657441ad89b70086024c024804513360e7c4c183b11c3a02bc08c88d520c624021cfc0490086174a1adc553073d0a06097852484ff0d6c43d804b04fe0d6c251897b050215ec4d789c508fe423caa2439f8086012c02b8045259e4c6a1adc47513f10a0613f8403138a012c02a805b1ba6131c8c589af08a2432a13fc9c50096015402d84bf0ac609fc8878f810aa6280213fc66b0b06058c02b8055008601140da8a9b038f1af41b240a780aa01643b2404b838e012c1ad80a700860154024804700b20ab40008889052e35b43ee889c838f012c1ad80a700aa01640e3827f055a11d4000828112564f8a13fc0a700aa004400b805900b60ab4051847500020a5c14088bb0ad646541cf897c838f012c1ad80a700aa005c02c805b0ad2071c156800111120a5c13f94f91175071e025835b014e071c23ac05500b20ab44608359852e000213fc05500b235d4a3388dc838f012c1ad80a70086024c02a804700b24bb441a82ad0002222414b827f113a22842e881190342223417183591125029e0098011002a005c23a80a70fba2632053c1c708ea015c02a8043008a06d44af80a688eb11d44c788358ae2071a23ac049008643f42b789a3106a11d4488483582321742405c80b11d515e6468887286b7012c2bc835b00ae01540248043008a06d441a8b45132214e42be85d303b6229c4c14835931e15fc0e3480b93ce077c48c47dd91b21f722bcc8af10150d6e397857906b6004c0088015002e20d44c6887d20c61dac467487d9ffe4b8241ac5731017012402190fc8aef0124022857727f51cbe2b9872e86b757440238045057e0d6c41a81fb118a56f42bc88d3101626246f8897e9017010c022880b015e566c43e48d38092011446f88d3119e0ec408c8e06918b20d40fd88c511c621ac46a904f119d238e46288352ba2010c47189b710d6262405784891ac5238e41a835b008e4732462c83503f60d6cae8804713c24734472483586b657441ae88c513c223940ef805700aa011c0098011002a005c0218045106a0b0c4c685790369231602a805906ba1d96155864486b70afc488835b06ba1dac462435b857e244439682bf03f62314ae889090092010c34d88f9015e202c6b08d6307623644ade887c857f0d6c15f4645911200020fdc76503f619122bcc579038d22de464876b128d21f647e81df133d202e0248047008621f22e8c0430126012402295fb1c3914de79e844f1e7111d602380450801012e2e88537009657cc4ca404b88ea14dc43d868f109a5744351805700aa012400b805900b6202c09085b704c20e7c68489ab12ee279c1d8804b1ec1202e23a853710f61a3c02b88b70cda202c35f48b788ea14dc43d868f109a22dcaf98976916f015c02a805b00b2342400b839f0a6e1a8c4be804b1ea60e4c2b289d68097010c0498049089e12044b1804b1e9921eeaf98a008a6f174423a80430126015c02a8049002e016402d887b132e43f405787dd11de06d42cf86930242213429b897a90f7174443d90a3115f015c02a914b0fb921ee02489851312015c02a80470086011443d892d20ca3c5446788f903be0b0c6fa81b5023216dc4bf487b86962cfc38d8983009a25fa42cc31d11e6077c46448358086024c02480471daa113c76c481f8d26276a405d0d90fbb010c02490b70126011468e819f089e38722e8c043009221ea29bc39f1a1225f2242c0af012511d6024804700862614242847521fa3dac76d8f770a6e26242f6887310de1e3c40f90950c32261c3ee899515c61b8432e85d11016105409089569017010c02484751016260a3eed10f210e255a242c71d106a443c09087dd0e3a048424248358092010c43d871d106a2164af987dc90b320d41308977002e016c2af890d073a25f241ac049130a14dc43a873b10de425441a85b70092261429b886f212a005c02d855f073a18ec42c8ae31ed2267487c89c890b3005c02d839d0092261429b887121ae21cc866804710b2180c486897d072225ac4ab837509be2f9a42cc557072225ac4368956906b1c7442c871d15c6160c02489850e3a005c02d88e3073a147431d88af12d23eb44c3448591b2121229bd06f202e2622242c83510b201244c280170086011402d839d0c7622bc05385390a6e56b42c188e30a3a1ebc4cb848512f522be4e289b718961b8c83942bf857e26d243ecd491d96113c76647dd940201244c289e7138221f44d58835009226144f3906f10e61f7400b805b12ee0e7431d89d70af64c2c4ca487da0de21c486b80490086147c5f3899510f7100cad64879a6e620ec64848598a9e029a429c98513cd20fe1d889e6906b158c0534823809201149fd481b82aa058c1718926902f19c4a66480b8b0a015c021804500b624f4299897f0616147c713440186321002402c31906111f4e0218a408ed71a8c02a805904ae0a4c3b547a78d0e26e23d2c6632b8e47ba3c0c67d2b55) (ReplayFast.packedGroup 6 0x102c2c2871b0eca159c59286470aaa48622b3c58509ea102c24085670d561bd44668cb88ecb102c2c2906308a612f4355c4f50bd2226424b86aa8e3713d42f490631132125caf98453097a1aae7118f610762191e08c8ac48acf180c3088827063907ee2b481fb2c4e53341cd80a1002d1396487899086171a8c14b86aa802b139454c836706162a2cb06871b0ace2a3c0d7901710e6207432380150c71191e54786471529159e2728a990ace2a241308a9527c6120c32c8f4510e63cf440e85a1159a521a38dc30b1516139454c901710de425454b86e30fb22812185c4e506ce3d142728a990e362a343748571151e06bc39188770f8e0c2c35491b5152e2a242a79533152a2a3c2f78a05068e2b7a38dc57b09ca347a323c48920822812272c4e5151a191c2bf857315162a3c38d8a9505862a440d7851f233e2a248878a970aa643ccb02471b8c8e15cc547857f15161394546963f0e35191e8518a950c8e4a3c547464789ca2a3483e8a8b25c241d4323831d076243fc4828f6a8acb33942a9919089cb13942c08a8a89cb13947b18a8e89cb54e454a8585089a13342be9557151212f4a9d855109123dcc2b28173152e36ec371912709ca1e9238dcbf7152d18e61b38e808adb2334967447da1ae2f9a208c56d08f90df60d590e706f9077e0d7893913ea1f04365841080a7077c02983b1105620b486a873d0c711c661a883588e2726143088c730dee14149548fdf064232b22d8c67b10f109361a6822d0499162e32b834b0b620a4c33787c1107a0dec2c594d48cdf0d2c33746fb92ca20ea377c2930d551b8632e86e128451b362ba811c8d570a940004679a8a64ddc26a9598802300443b4464580221d9a1c3c011070d18b6008889489a3004426845fd80221e8a2e9c0111b551746008893e8b5700446d242e980220ba22c7c01116a9162600888d68aef0044476456b8022203225bc011096d0a7e008829e87f700441fd421f8022087a292c0111b5d13de0088d2c89db00443da44d980221e6a263c0111a09131600888568983004485444bf802213b2182c011060900de0088036806b004401a44ad80221362242c011201511d60088cd088cb004466144518022239a1d4c0112b9d0d660088ca48657004463c42c3802212b215fc011189d0af60088c0c855b00445ff42ab80222fc2144c01117dd09fe0088be484cb00445f041fb80222baa0eec01113f9076600889f6822b00447f240ad80220af2054c01113dd029e00889ea812700449ba408f80222792038c01113bd016e008808e80b3004436640578022271a02ac0111325012e0088978809300444a9404780222142022c0111295010e00889448073004449d40258022009200bc01100e1004e33d82648023012400980110096010c022801700aa26ac01c80470b5609742ab9413014d015652380128093004c008804b0086011413f8011008601142f08013009616b40248045022a3dfa023c043008a178201cc01300220b0c0254017ab96004a00ad533030a58d2009c04b00ae4b3c3e98011812600540548011002e00e449b89270026153c025847f00aa0124023805900b654cc26389470bde19eca28889302d60a5c32d85890d56119441d86010b1d02a604980170026153c025805500b61c64a998673098d005604980170096015402d80150989024e0b18039002e004c2fe894e8073004c2a7963d00220554009801705c601244e088bb069246dc37d90d113e621dc8378852802f004c2a78039002e02b402540178072024c0258043008a005c7bc8924802f05540088163002d029e00888230511024e0b180110dd2055404980a7129e2654aa7886f1f6a46dc45d40a7807200440aa871d00920b8c40d892d014e0d9c1b28f8d21360c72053c049008a3cdc70784f71e7d024e01c84f502aa004438e8049008e010c37793f5164218fc6ff86dd06ce18b40238ecf10160b8c42c403982aa058c2b785712b96012c2d085a500221c740248043008a005c54d809320420d9c1b2819f1f1a387401c82e32cc624b201cc83f1329005e49982e313550056a9981792c69004e009804b00ae01549dc8043008a004c29c931a802707640b68f80802301540238059007202a4ae881dd167e004415f801305560d4405389f313c2244447288b303be0d3c1468ebe80270d740fd401183ba2cfc195834700aa004c0088015002e010c02c82ad06b2418c2f9864511ca12144c6435980aa016415683a913e60d6445d43a980aa016415695d1075227844888947116644343db90231b9635cc47243a9808e010c32b800111120a5c6c98893111a089ca15432b8656077459f83a92ba2279c4f989190be615dc4ad86f5132a26ac1cfc60309290cae02581dd167e0ea4ae8847f00920114228943d073e076c195834b11e624cc08c8e1d1c5215ccb29432b8086024c0248047008a3b1c7918e031e5213dc4cf893311fa19e42f681a105620cac302439f928e0d2c1cf4451aba2011c22889e1122223944a381df06963b1a228c76b11920d2c1b08f1a8753418c1cf83a9069622da1d4c9f30ed623aa1cfc5731e590d6e2af875c858716943e9427f8b4a26420eec2610096015402d85f3221e1302054c0392b96010c50080a9008a26440aa816312aa2d1c46041d9808601145a240a98072012c2d685a5124a)) (q (ReplayFast.packedGroup 6 0x4d60bd803480c70f541e58f290a0a3c8a01ac0ef1c0639cc07d80351e523cb40778e031ce604b401e81731e5605bc67980cd123a3c6c9ff8b071e4a00041ec841906e63c1416c8eb30bc62ab201ace7301de380c07d81351e423cb401a85a11e4a150409e80ef1c061e2c169927d1d663c8c1e68062827b15bc79641359ce603bc701813d1e5a00d42d08f250b363cac20a83d31ce602f40778e03025a00f46798195123a3c6c583800106e63c1460b82d91e5e178c107901c806b03bc7018e73026a052c79680ef1c0639cc096803d1e5600d479280d5036e1404299880307920f841f78f211e463cbc37b802f0702105416c8eb304161ef41ca41b7836e170c78241b7829606dc29983ef0f1506de739814b01de14ac1b9878b04463b9a01ac14b1e5a0fac29985010b86052c01a8c82827b05bc07d413582e603ee0cd8e4a817b035405e8f24818f1b644ae40bd819a031c05e8cf31aba128493140d387d6288a05ec0d3019a031c7738cf31aba498c05e8429087209da07cc2011d8d03d614c829708ad03be79680ef0e2a3c140db8e4b01ea168c2838c6926de36c409a91671e4601049bc8f2501f203dc2868cf281f33c14101820d04123b1c77380f91d6503de0dc8a0f1e4103d607780f501f633cc06880f71e4903ee077818302f636c409d8f2881ef169408340f59e5203bc07a8cf302f603bc0c18f2b09c636c207ac7151e5203dc791851101f64e140148f051e5204f4a8980f526b604249d08d5d0e82102c9f940f7836e392c01487151e0a3ca409e80ef02824dac02083cf01ee1d1c3b18b5b26e236c207bc7151e0a03dc0849512836f03bc9bd81671e5236c40cec16d0277138c79540ef83ca04ec0db8f2303ca0674077935b270a544a077c1b71e46067479480fb1ce6079409f8301270a03ba0cec1b71e464dec72583e103ca39cc0ce936f0d9a35720dbce73036e4dec72582811e0a06749b78d5d1e360064452837300010a060f2813a836f07949c28f29079e39cc02081e5027e03bc09dd24f1e3503bea8980ef02133c1410481b681df3ca46d88f05005639cc09d87470f5a1d8c084831301de0b9409441b7836e3aca0f2c7150a0e1be209fc0d5019a031c7928cf32696357207bc13f01ee080c0f28ec681f70f6407d927f1e49085617282e714a63b1a0dbcf0504060844763891b1e5d03d6020830126b63c8a016c12f007a082401681c50b46059c0bd8e4b19e603d407982810e823b1c3a782150bad03ce06880c51e4a02a617f8d5c807f0f9c05480f3007d02a605485a11e4a0f6c3798f2e8153054429985050de63c8c1e88f2e807f380c6d882eb00c6141479184f502a200b40e283e70de63cbc10593bd00460dfc1c180c3036e24c40548e73007e3b1a1c1c12b007a1cd46f187d105ca0edc2f485ed26563b1a175ce0300c636c40e283e71e560e0c2198e73036e018c2828f2309ea04ac01e830d005a07141f38c8b190e13cc37982af1e5e4ef4105837f0e6a378c26d84e90fa20edc2f585ed05d510ce795812b007a07142d18047000205a438b820719e6178c067901d070b155c2a88a6c870714041f386f3277a090e1c2854a81e707141f3814526f6141c29980f30b36064c8ec85e72931018e1f380f3021e018c0a585e70dee320c111c2231239018e6d883e701e639cc096803d036e07243798f2f00c6344a0e4cdb11e0a4a2468941b781aa03340638f2519e63574219824281e7168c470403f82fe36c475981b7007e0004016818302da33cc2f18e4b187a03cc03b87510e9a1ccc3bd837f280207249e28f2084e305b4725426f889a113c9ea8d5c8377176cb1b40fb879e0f5479183831e4103e60dd80f90f223c1480a8f1a81f3086c07b80f901f64bec138826f065d1e4618680190042149209bc13700560f64490476b8d46223a024c21b00911da61f585ad11c11d9e2d282fe80fb01f439947659a961eaa3aac3eb250d085610a80488e5b22ac6cf471b84e24fda21ac12b005600f41e78bde86e3117467f941908ce10d41b846cd80424d9235dc67b0cfa2e5a2e3c5c70b220d92323d017203e54222f2c4d50049159e09c875488fb02bc149867d09121e0441d87910fc240b48e8445798821d021cfc5750d9a4bf2134cb49214615fc5a491290d1e2c9422b825520c62c5c1348acf29ea0ff4598800b02060c741cf95e288af2c945a4868f002a159c58b8121167653d43098b31044e1a2c28f84cb08ae180c30892db0639115e057868f2bc6429c145847f23a2115c3ca847d0639159e5a482c316821a3c2f292e10acd1796a9c8b488acf2cc4592919f1675114e266955100210f7630889e913b50e962e9806d0b11095634e872b0afe418c34e8567063a53d412a87cf0c1e20dc30a91a712160b2c2f242558d3a4b84a7a8567063a1cb4395906308160f74917825508a612f44d0840b00d2036c07083a51a6a14e44be425589ba184413786bb0d82095496743dd8d3a4b84a7a8567063a1cb439590630e26102c22984bd0c8e0f7409481270ffe00640328e550176365a1eec1e90816347464a927904fa14e44be83dd0bf5191e2298cde8acf159c34e94f51636191c355d63f1661191e34e94f525c22ca40d792570841159e34e90630ace13d42f48899092e191c1d88e1d25c204645634647a5c22c722b3c6ed20c6) (q (ReplayFast.packedGroup 6 0x153c2dc86fd0d6218940ec8693080a04340a987ff032101260cb81b70a9e06842d98045024253a42db9305283215cc1b4819f09be01220cfce051abe067c73a41b78dfa065c254812107da1ab40d092e112dd06860cb84bb097212fa0cbca77032e1bf43118625098d067653b814d084616220cbc54f14ee05340cb842308e9065e53b95850d810116022911a809339ec7054045808a048431d93a1130a0b0c3bf80330c32153ca9985b70a6214bca3f80490b42008442685610cee1a4c10d8a170ff2339c9198849032e112c20c8cc1199e067c66c419787220a1409f8b5716b228fc0c3c6e32a2104fe29b8d6a808b048431d80330c32153c09f8397030e01242da87050089012601985ad009215820c3c5b30dfa0874263413fa8fe0e741f285ae827b4ddc236413b897614bc2bb85a10a6212ec23a85b702761da47ae413b8bfa1bda048c6c11a2e024414f847901ba586c05c84dd1aa504d606b80cf1a0104c62af85b4825f46146c5411d854a061a08ac601284a17ea01cc5350071040e08182a4821303a4b4084be81f70bc490040f98a82164207bc4d3071903ce3818d2681e31baca9740ef8ce207ea065c0230c8903165c083f0817b0d2c929407388e201ca046c6bd08350186046806081530fa42ec4089823a4bf203bc6ed075901ce06e841e80c705042d3405b84be186437b403f8cda1102017c6f9060a1bda016c30500b616ba015c6690caa48ea00ec01d005639cc09f8f2c805700740778e030056357406281a1027a33ca015c01d00564f540b48cf301a23c942338f2c805700bc794802d1b623cb40158183027500ae00e802d19e6065c06880cf0b3e3c941b88ee6803b00746ae802f1e5203bc701802d1b6224740d0819d1c950076796803f0b0a00bc794801d07920f6417f8f24803b00fc01780891e4602a479291551b8e05b406d8e4b003a11340c18cf3017a018c01f802f1e5200b46d880ef1c0603cc015807701e20dfc065401d81b600bc79480ef1c0600b46d8954924f200740398cf32a2602f407880f383fa04240a6801681e300aca0393ae817b036c951803e815300bc2c2802d05fe0f94a894089807e00bc0778e03011239cc8aa93ff01f5022601f846f0b0a036caa49369245a022405483df05fd02a601f802f1b8e018c41484ef08764e82031c02f005a544a01fc02f1e5200fc791802d1b6203bc70180631ce6066c725891d1e362c1c00080a90869018e0178f29005a36c42718f2b04e200fc791802f1e5200b46d884e31e56544c0778e031e5a167c21a81a10212221c6ae403f805a00bca898f291b62138c7958563274100be01a80631ce602f42c280ef1c0600b46d8812b005600f448e819b1c963c6c796802f160e166c79280011e5602a407883730e8a3c143f784e702a23c841f3803f0de63acc797821d0672342c20c8cf281e3018c73980ef1c06066c725802f1e4a3cb448e83cd07a63c8c5a18f208153080410682071d8e3c145af8eb280c7082401ac0351e4a03bc701802d1b6204ac01580631ce624740cd8e4b1e5a3c6c583800101e23f7c2828f230152075c68940a9841e08340548f2e81e303bc7018e731e3624740cd8e4b160e000441c827d1d8e0804796935f1e4645e422680d5005a36c4095802b035e320c24e86f30d4902a63798f0480c73cb457b802d1b6202a479584e71e420f9c47084f5006a3c940778e0301e204ac01591671e460f34079862718721db4031810881e700d479291671e460f340168db101523cac2738f2107ce238428084f501de380c079826f02d233cc07b8eb30866072207bc3cd1e360f9c16580ef1c0600b46d8812b1e0a042410a823f1ab903ce0a7802d06d902a60a780351e4a03bc701802d1b6204ac015803d02da060c7258cf3034203447968d5d1e36459c86c88871e46000478283cd041a07243a380f71d661db427a82150c4d018e0778e03005a36c4095802b007a011c37980011e5e035c1ed88be806b0fac01a8e4b01de380c0d080a91e5900d6b40802f81de24749ff8f2c805b00d40168f2501d2051c9dc8f2c805b00d40778e0303ca392c01680db03423572016c02d1aba079472580ef0342380a016c02f03ca392c23f802d006a05fc79685a302f6200c6798f21087e25f403b80d107a64e741c8874f006a168c0bd8cf30052051c0778e03007a044c3a081fd21b2221c00b800107de33b2017c03502fe04d479483d919e60344795841908fe371c0f28e4b27321d5c3f88499089a03bc701803d005204c43a887451c9600d40778e03034235749168f1b1a5609f407c8000805b00d40b38f2d022a3c840168f29006a00bc2cf84df1e5500be0dc8e4a805b00b429380690eb600d2016c03502ce392c08a8f21005e13d40778e03007a05fc795817b19e6107479685a30b9e018c0798f05005a4e640978eb30ea21d14024820d0001045601a81b7022a08262d18f2c822b00d40db817f02ce133c7968501048605ec1f3817f28ca51fc69b8621277a04541ff8010836f06dc79641e582ce00d20dcc035028e03bc70181a1272235720dbc03502ce392c09a8cf3005203bc7018f29026200f40d08d5d1e3606e40f285a50aea06dc792922d1a561d44068827d000203e43a241e58ebe00d20dcc3c907b21d9c79241b780ee16942cf8f2527363caa09ec1691c95) (ReplayFast.packedGroup 6 0x25c0ce8116812f196c14b86eb199219ec83d8873103a41041ed88770f8e21c488a878d069e53ac03c84f11bba0dec365822f04560c4418780d505de1d043a78779012e072a08bc08d00de41ec4378fb5221a01ec5a0905f156d023603d8197052e196c33d81170b6207fc046930f0d8a33220ffc2970cb6045c37d8cb0822f180c08b819d84ae0c2a08bc30b00f6065c8c4928b022e02340ce885d1f3a19ec10b86e70e3d06761a7924c822f01ec33d89b9045a4dcc1a4927713aa2f048378787107607fa046cb4123122ada03dc197052e196c33d808d045a0a1c2d8937311220d2493b92df06f60ddc41d807b019a04e482080290bde025c4b38a34811b0234887811716210236205808d2b96045c59a84c30d7a2caa08bc08d032e0c5c3518117054a485418c8aa30a160e1c0b3936b13c502360cb867b00de41ec439881d20820234ae5848f1f8e2cd2046c71d0bde103c0468b10832f0d5c0ce819720f621dc3e3886f1f6a21cc40e878d04c20d5c1a889d503c22d020cec2b704c208a41a3867b033a27541a88b4126e649dc3c3883b0ca2078445e8ba481a31b1c3628079052e196c33d87010e3e332443988770f1a207441887c704a20d4c820807b081a0ddc1bd80d10416159a03cc2970cb619ec3808c751bba41ec375831110e621c4361878d103a445436386cb09e2094482082ef01a2209403c89d12541098612f830d04c109b637489b284c319ec37b86e31095097e371908084871d046a5824a84530674114822d068e196c33d8351002a2d0437184d729d64c3c18e94af00dd06761a38355001a572c3048b35112206745b3423faafe3a9c49c42159e1e3c442718da881cb01940728214805f00bc6e083451ea908ee06d832e84471a4c4b0421b8a260d9210cc6ef0029004e37480128397072c12542178432005210ad21b04274e140c842098af21c22103c6bd03eb53042db81f483f7036c9ea8dc483eb157c2b792ed1f824bcc04c9367084a42ea0f2c67d2081076612a801483af51f42a241c987b2501a0dcd44726aa09b493c85c924c506de0b6943083430bdc522419fa8f24e820b2c0af1645054e35e87b080c31a7c030406f8062067c57d403182a62bbc037816515d200c4a9c8af882a70594574803115f256dc0a98afc80df01bc57e416582ca06bc0b2819f15f6465c1a7800c833f00c4af98af882cb2bbc0188af902ca2cfc57e4031ac7e00c457e819f0ae62bbc2be8ae9035e159457d419f833e2bbc0188afd12b645d44ac8a8503660a4c6868000833f00c49478afc8063065c00680311592224456b819d8ce61042018c67b00622bbc0378afb001a1c8414b883b2b5253ec56b40318062065e0cb8afa82cb098457d815382ca054c0068155200a2b220cbc67b02a600344dc8ac882cb054c564806f15de157c371949f25e62b8457486870dd22664b0b415380de2bbcb2b94a515c22ba400686e30d0e5382037c06f1592054c0b186e31f7a2ba43748553133247a20a9cae100de2b242c2871d02c61b8c2cc866b15ad01be0a98ad70dc601ba0a9c5850e3a054c335815505c5054e8c58ae90dd21c8c4378fb5212a2544006406fa26a217444d834d001900e60378067110a005c2428c9e806f00dc01c82b91bd2335a01cc2b902a6058c1a192b50c9e08ec6ad80e3096a00e40ca40e9857205941a192b50c9e00e425a40c9819229c201bc03701230c8408691c0806f024418f80370c4a1bf2048c2b90ca20ae404880eb1ab6335a048c19721460ae404883192a3902460cb90a303b200dc15c91c105b6024407480df0ad600dc9c2819d0c3252f40b991f0833b2a8c38681d3037a2a4c19e4091857247040cb90a303b200dc23a94bd259e02446a741978572016602c84b4806f0ae401b82dd05c205442fe821d125e485437984b52b861ee41a0834310920a0cb21836880af085c10982da806f00dc02b81632975015e15c814b07d608ec19d8057032e1da43aa84b31832065201bc14b07d60d0419e823b0c5a14cc25d803708ea570a0cbc14b055614ca0a9c2210fbd041623a86c081034bb42b884030ab619c499087e5215622a4250844728620204082839b0b260afc81f823326a904ee3f987f51f3a42ba091cac1015e2e5a06ec6dd04f502e631e8ad0812305cc2b5404990724614a9e80691b0501163368444805f054c6e0402d805a06cc1d2402d94ee12ec25c8576804f16dc25486910ae2009c6f9943108e60f0a00cc0490a5e006401685ad098e1894360402d803216dc024802d02761b043798d03128214c423a86250c22153c2da8de9171a011409094dd167e564c94f80f7005e152c36e84d5012202761b4905f06c902461848091004a07d404e95a68123006c0f580c1132100be2a08071118646c2016c0190092320c29786f30d8212ec2bb401980320124298852f053e153c0908b3f005a0d64017836717ba117c54d402f8a5e011c017402da0c24fdca4f4019809204ec298852f053e153c2db819720c203749fb80b90be600b400c85a302460d441b38d1a805b14bc29885b70b6a00b40484197809214c4297829f008a0484a6e85b7167e0d442988367136247140cb85a302d6310a0cbc935033e05c4273872c809347f4024415389c636e2024c54f00920c7c19081d90339012637e86230c4a131c2db81210092))))) (q (q (q (ReplayFast.packedGroup 6 0xc5402982ea8107020c917832e83db0d4401b409785720afc58c8097158607b435e8391213221bc84a87d9145907b637182b8812f0ae423882bf16320ae404b86e11621025e15c8479145a11bc34b946103aa0b9441b83bb0b960afc58c86eb0e7200540f68097162a19a4417886f212a210c2a7847288f30afc58c831d0d0228b415f8b19134e0ae2239c40300e2163a238c34f145911be15f8b1905721bac58586e30d0e544451642bf857e11bc58742bf857e2cfc58a446f88de0e4415c81af08e2159458a4471835e11bc1c882b905862c4432e8553236511bea9c8b15057f0ae435182bf161e256c2b9917512b20054149800101ce4a9215fd4ff16164a3c2be8bf70721085eac182be828f0d4400e404b842e0cf201cc03903663f7a01cd2a7009614bc0a3817d08de1b742bb80390ded11be95385a90b46059c2a341d183a20db2211c42316de155c1c1446d95aa155c1ca4469807634f222bc3ef02a2005a229c6f90ba21bd2228c3650dbe0da21dac4390769112e2f28010811f023c16b809b0a820642222d2570d5511063718d68887714fc228440f8aa6103a21cc43914660d3c1b6443986960742091d63f024510deb1f86ba84d358fc1344435ac7e3752219d63f28ad10a6b1f8bae884b58fc3d94423ac7e2dda20fd63f2a8d1076b1f8aec864f58fc1934415ac7e5a12208d63f163d103eb1f95a2881b58fc91e4405ac7e457a1fbd63f17610fd6b1f89fe87e358fc4f643edac7e2f221efd63f13f50f56b1f891687a758fc48943d1ac7e25d21e7d63f16010f2eb1f8ace877f58fc4d443bdac7e26921dcd63f16490edeb1f8b7e875b58fc5dd439fac7e26fa1ced63f13750e6eb1f894c872f58fc4a44395ac7e2bca1c2d63f176d0e0eb1f8bbe870358fc5724371ac7e2c221b6d63f16750d5eb1f8b9e86ab58fc5b64353ac7e2e1a1a2d63f15650d0eb1f8b8e868358fc560433dac7e2eb219dd63f16990ce6b1f8bce864b58fc5d44321ac7e2c1218fd63f17890c56b1f8b92862358fc55e430fac7e2e5a185d63f16f10c16b1f8bd085ff58fc54142f7ac7e22e2178d63f11690bbeb1f8b4885d758fc5e542e7ac7e27c2170d63f16ad0b4eb1f8b74859358fc55042c1ac7e2b6a15cd63f162d0a7eb1f8b72852b58fc4b84287ac7e292a142d63f14290a0eb1f8a62850358fc52b427bac7e29b213bd63f147509c6b1f8a7a84cb58fc53f4261ac7e2e920c9c193029a0db212dd27914e9092e15b9201270a522c80841d1ac7e541a0cac2c12951015e15b86bd062a015c90093850611034618b867101de4d840e8408f832a06642a085c2801703440058a21011e0064513408fac7e28a4068855714361b8c12d8a1f0cae092c13086e90cf618dcb0b8347011e2862130d63f145203442ab8a1b0a9e002c5108a2b2baa1d7434e964284b7002c0fa8a2081a3002c51080d103ea287a068d63f14520344513846904c228ac0689569144d0346b1f82611456002c5108a2901a209dc13286290d021a1c5128a1d09521c1c42e8f9d04b6426450f425b873e41a41de857504b50996b1f82611456099450f86e901a228a41388a1b07fa1b7c1c48a1884e3099450f826104e228aa13bd63f0dc628a2138d63f14521ba4860954484cb002c2db8a2081a309845158a030d12034450e963f04c228ac0058a21145207d450f86e90712595c50c40d1940658fc51482611456002c510901710de425406891ff14320d1c0ee42618016177c510425182c60d6a005c2510062550400542518ac658fc2a78a2914365514433873b04a2434c50e42518062002c2be84cd08a60ee43254031ac7e28a45158031143e09c412885631436198c37190730b32289408f8a1c84a358fc1388a29145600c450f85851f82287480b886f212a2b8c130800d144e464c50d866b02c2057430c8264806358fc0188a2714561ba451482710dc604ee09d8eaf071e47a431d8998806358fc51588971451002e50f800b04a2289a005c00b0c862872005ca1f214600c450d800b144a0ec42b1963f001619b4514885b0aa63da2018d63f14520b0c0d79601006109c6b1f8553145109be2a9908a84c358fc6728a2884a3076cb1f8a290aa62fdc672851f143a219c2bf873b1ef63f3c2b1848f1435092e3518a270dde280a121c1eb172908be2af958e845758fc1c242299f02161c7bb4217ac7e0464584411dac7e0472105cdfb0df10216831808483ff0a5457f40419f921c8a01ec041007a13fa03cc0790019072e16486f8833b14ec2284197845a0d24381867d09120a5c820865b107a211c7da87892a561f1c8db832504a20fcc1fa83f706f60ad415994c3077d045e26586e501e503461a58fb5212a3fbc365870a811b1af44a092c8810b1e0c07e407b828a1ec203cc19700f602344488079010a2d048c4830a810b0d3c03c82e5011a1c3c1a782970cb619ec38f86c310e621bc43b80d10f1a207484a87c704564104603837706f6106421b813906261d941254079811a0a5c32d867b00de41ec375887310e221bc664878d103a445484a904107b6124c042834f29d601e460384f11bba1b2c115841906220c3c1778242810b0234037907b10e62074af8865b052e1bac664860320461a8c03d840b0cea22445a08b8b010a2adc11a863e810b21046e581d5010a2f02046c08d00de) (ReplayFast.packedGroup 6 0x285c03882bc8077160c33592e902aa3ecc519402b8056081c521877d055e4b149618a9f146500ae53792ed1499005e3718063004e219c39d802b002e06bc2a9922114ca00ec51e805502aa4684157865080ab3ef49618a590842293201dd2c502c629347de90d314b1005e015806314de081c013802b00c629bc00e8865103a00ec52c8055002e11fc2d080850aae29342598a810cae19f456686a6810b29bc2d285a10abe299474f8085005e0f940438c2701ca050c10a86fd06e612b40004085a70a05c412e8463184d005e02a855f00c600ac532803b14b2132c013801d10c6435c3fa8865219a1b8c0988a770a3a2f9c53e80171eea13ac1c7813d149a120c5698a8125ca003200bc0630056218c86b8a650076296443290cd004e007402a855f026229dc28e8be714fa155c526813d071e469c00b806700ca0284077929d010a17e209ed629087e19fc0ba9279165a509c2724017a1ae299452c851d17ce29f41f38531002e00640f4867e8263296453281b3036205f40b581810b4600bc8d381310aae293459694cd299e4a743388a81001a093c8bf85f914f904c67ba8c271ed2124c2278d8880ab018c015803b004e00742af8f810aae2934a09816b026204f44ac403b80c600ac53284cb004e007437184030ae2157c5909657098a08bc2a486dd147a19fc0b5862b0262256400584a5095619e40f58055061100ae42e8f9d0dc6405c8379099007606941038a4f14be100c2b88697041a29840db84a9285e00ac00695f907460e441c985570abe3d3a106c85d1f3a42641039017149e009c32b86370da215c4201855f2cae1524ab58a30836f21747ce9099202e41bc01d81a5040e293c52f86970ae211fc994840300c62984015800d2bf20e8c1c883930aae58ec0e2855f2cae13142a48f3106ca50e49308838834b069452d403b90d21f1c433873b10ba1dc47ce88630fea1b8c01381af0aa61ebc9f1920304de0de41bd85230a421c8c06b820d0d9e0a74a51879f00761e820d2ca51023e29a20afc4b3036606c40c0929d09a100eea03803b0349026643488771f710216301824880c7026435e80990b2206dc29a815f056e06bc2c2802724d2154c8cb88691d3e1f1c031837b010a116406241b782be06bc10c8027036e465c51841b7813251dc0af81af004e465c505858b2146298204cc15f048e44ac123821902be1614155836106961334aac955103f654ec0ae8099036e009492e851b07c231f412c83c0869706a4123800b0432057c0139197004e28c415890a314c2195c0ed86f50c061b8c2a994f12af2468c3e0863502aa538c2399413095d0aae005815f0b0a4f0412382ab245e2054851873110d6298486e95ff0d3a293c2448b811dd50aae793816d2abd091e15582470afa057c2c28027003a05ac0c28d190aa6097444386f8855715f4005815f113215fc2be8027035e37b408c8a4f08420e442b185531d3d057e0af821982c603a638c835101d1057e0af821908ca15cc2af8b3f06b617cc01190752a8246141e382ab1412282c84d8a1085571bbc131ca5514f21754530421982be283451982190c861a6c2bf826314d5086610c815f146629440428a0d0462539453591d10cde1e4a10cc15f004e002c1b0872f141a28cc11890c50f6e408c894886b29ca4744528415f8d3a4b840af857d22e90656a9381550dc6468a0afca5b02be290c831800b04fe302c519415fa0c641940058a5b004e577c51940859e2a02120a9c0270039051e01381468123024418c921523f647f4673845f07de065429982ab02be18b209dc20508d1009e013834706b2058c07440d186ca3d0a018c31702a5009e10c834f06960d1c51e80271472195c37180311466081c51886e923d2155c04b80d1001653441b281191c21034610383170f6203445514031869e0d2c0138a39043228f44658ce4804f0d2c1a7802724ae00c42db8a32806308641a5834f147a1144516954510ba3e74013813b24ae1b8c2cc86bd145e00c408f840888a30d2c1a780270276495c10c86bd0ac60ff42288f428277154c2ab8a332c1e025a013c34b069e04ec519801906960d3c10c8a3d027628cc24c855f09961ba43718121145a3a7caa2912d036206cc4318a2f08ea435c34890a5004d12661a5834f043228f409d8a330abe1b8c0d48121145a562c8968a2e827708641a5834f147a1ba43718553027508661a7834b093228cc0d78219145a09542aa9545093a219c3038a3084330864336834b069e126451981af068e1b8c2a984a114624884408880f0ac60ff43fa90d7212a3abc8e48707071e002c4cc803f264e0c5c25b44a1aa72086224ec2190d7a58ba10cc219069e0d2c51c4499869e0d2c10c8b3f147108661a7834b0d46086451682550dde076210cc34b069e1264519821908fe15a4aa6857303b616ba24cc219069e0d2c2448ce50aa628bc433873b035e48842c0925684330d2c1a7834704321a7439b8a330e5e57841af8a3101fe002c08c85731c5d0866351834b043106ee36081bb0d7d124eafe80ba890b4aa415141178b76045a1ddc06d00ca14b42e9438986961a241dd838910ba1b143854479838a36fa165c1210c7600cc30c911b07ce1bdc87082ca88e7304489a44719b3205fc716446f82aa54ea1ddc2310d12430a15cd0650239014e192808b0622)) (q (ReplayFast.packedGroup 6 0xc1401a80550af60c54343856f075a10d4212923880ab00d42668055062a018c0fa83ad00e615341fe8bc3086a3dda039c053060a015418a868700c6022c7f388730fce00d40fa83ad099a555c0ae82d325f20e9c478865080c71af401a4055806a1af40298305006a133404482eb00aa0bbc837886f1f6a3ef40aa808b065a099202ad5230069014e01a8053040e0eb2029c03500a6160418a4053806a15f426680532aae0b4a029c44d035e161401a857d099a102c24084bd1d2a07ec6be80af22ea0c4201ac325006a0c14374805505de014c0aa8a8704c900d6a7f803500ab058c029403580aa0c441778315006a0c84831832500a60554182879710de3ed48db826480ab0bbc18a805302aa00d41908063015e1a2c118830500e60eb40d78feb0ee6408c2c8809504ce134c34a805480e70c9418a8063060a014c12b9185015e157c2b9907528620bac1e3909c80a7014c182807306b60eb2039c07300a60c14a7f8095864a00d419085910a3e132417583152cfa1a0a039c053060a00d419086950b0a164408d8c0309a60c44177823100e60c5408a80af0d1607540f7826708961e6486a91cb05a6158c04f861523fa0ffc30e853280e7014ca7f830480a701cc0d783250dd21c8c43a873b10e2435c029844d07e20b9c7ee851f20f246d435485970226153c1e6871905de09941a4865f01ae07fa039c3ad2caa014e18a803506420c940298063062201cc0ea81f1122a0baa039c3250d0e1ba438f805310e2435c031831100e600d41908075856e132c27f810f100901ce01a8321064a0e9c1d88f8d05d5018e17783250dd21c7401a832104ae02bc1b38d7b10c1014e34383250dd21c7c4399023006a0c8489b83112a12099201ac2e5006a0c1415c805300c500d6172807305de10c486b803480e71c74172841a806b022c19291c9075a00d40398314806b022c1918325023217cc2b8803506ca383a039d115239e075486b81190de2132c458811709fe0bac18f83a71d15014e2f9857325c241d434e805280c70c941d6808b05de47243fe8fb5221a0992030c14b1959017688c8f38808f05ac014801c807333346eb402980120d1c01c8e8106de3c24014822102ba011c0dc8a9a808f00c47284029868e00e4023819900523a0401381af0abe0742023c0391d0233d4066836f1e12002408582d91d6a51140238069079201748bc871b1da20a3c474812d1c2101766b58075012a1d443bd87431da2078c54d4047829208843fc88c71e8900e600481671b6605b47a180e709c614547a2403789c63d02014c009068e0a2c8e0943f1b7a561401b40098002011c67a824500720d1c2308e81001206cc7a285850002033c0018f41029a157c2d28f431e7a106449483d90eae1fc424f82d109be130479a40098002011c67a80cf005200e41a384611d02000c7a0814d1fe633a406d8f3d060235ac06487510e9a1d5c3a787590fe23d1402e844d027e018409b81c91b6600247084061841e08047a38ed10bea4a7c179850880bb0f641808001019e00a493d82930522126c09b81c90e2a1064238404780720d1c2308e8100063d040bd8db30306138c7a1403989223c2201ac7ff121e3ea2012c0730765000e01a8003043a030a001c0350a5204c404e80350b4604f40988035245e053c29781b31262131c2d686f3008e027401c85a3035209441b481e900ba04440c08169004a498c05180b900c2000a012c2511a9e0b1c02e8369046a08e42c2840b013e00941bf8003089a1a7c21580011eb63e140318ebd01ae17343e6400386d2095c93c8d950005044626381fd04ae48bc2d686c10b4606a400081351f0a018c3c28e2f19e255cc1ed8110827b574c1b24131806a0c6c061c52f098d027601a85a31e8900d69688d190de6053c86c86c1013a0bd40da939301860004180813104ae04cc01a831912ba3cf47a38cf51c220f6c1078029048a0b44088c08b02221e82098c14f21b21bcc04e82d1009e053c86c939327820bd401a8001029e3d1c67a8d6b048a01d4064879d0ea237bc3b08777065e38440b382fb1b6504ae17984b4813b053c04e81b48203009c1a140039db6362c7178dc31f0a1e3c7bb8f6b040a04ac001409d863201a404e82192ba6053c2be853281fb009c005834907950136013804c81df0064788800106e63a7c0d881b308ea4f82072c0191f0102861b0886a810b428c38980fc810308cc11b844a80c7584c2d085a31d2d01560ea81148077270c62a8d2880673f7c242402ba3fa476200bc063004e1b8c00b926915b247fc22085f72c72153c314802b006629bc5268a810102533c00e927902ea057c42a807b132100ce013801715b247fc3719639006600ec00c8a488077009c00b91ff0dc600ccb1c803b02aa058c7d98019147100ee013801700c649a456c844123fe1b8c2fb8629005600ccb1c803b0032298201dc033004e005c8ff806324d22b6422086e30bee18a40158fb910e2435c43990cd2046194c3189639165a02041fe854f0dc6018c00c861f14aa242c01d84ef00aa0be453c886d240e2f9a02aca5514261a8405782670c1e07542ff403b80c6192402182ad1472284c1b3889f015e099c080800a8067009c031801724d22b6422091ff0a9e1b8c2fb8629005658e45218a6b0c3218ec0198399007617247fe8907037a) (q (ReplayFast.packedGroup 6 0x78c95392a90a3a016c0fb834704ae49e45ea81910036153c29a81bb096a0abc0068391042e06bc5cc8c6306ad0036831800d012e0afc5b38a4301560d52006c4cb04aa2e8c037800d0232577c01c81af07ed0afe0d7821684b70454a7a814303c60a3c7ef92a729ba57740af80bf0066418c4458d9500a610f205fc13d029a57340654033822a53d47ef828f017e5774953815f006604140a2825b004610bc4c8425bac862642019c11529ea00ca0ccc25b0331085e6a88ce10015079e0f381fb037a085c1cc80808557051415587b084fb178465d836706ca09f420042bd8b0630aa15cc551012d0aae221895c85532cf457a94b114dd0a96b05872485433a5c8678d7e836f55d41ca404382c6158c3358043036d00d63748553006a2c4a060c16304fe0302064c6a30191021635192948047021401140e581ca008a077c0ef004506ee0dd8022807f00fc01141ed83da008a14ec2cb00450476351811c81871a8c06140198032008a148c753004501160228022805b00b40114105820a008a147c64300450a2e224802282071a8c081405b80b6008a137c3a500450996351867e84c70f74011425d8e26008a12cc5b70045088e111802284af207c011406380c6008a002c005004509463b780228497380401142498d46363a123c6a31bb1091642680228473345c011423798e6008a11ad5ad004508ce3518cf8845f117401142258d462f0a10ec7d50045085e3e58022842b2e34011420f8b12008a106c6a3083d08161fd80228403199c01141a38346008a0ffca37004507f62b0802283f7220401141f58f72008a0f8c475004507be4c2802283d71a8c22d41e9abc6008a0f3c7db0045078e161802283a32cfc01141218242008a0e4c2bd004506f61d580228373184c01141b78b92008a0d8d38d0045069681880228317431c01141658c76008a0afd129004505766f58022829b137401141499146008a0a1d0a3004504fe3068022827b184401141378542008a09ac6b7004504c635a8022825f1acc011412d8d26008a08dc69100450456347802282271a3401141118cda008a085c669004503de311802281d71a8c7c340d78946008a067c4a900450336258802281971b0401140c9a0ca0a940008023080a0a5c00b40c589121152048c3510121030e12b86ee818344dc1c340b9804e135a051c5ad08a5019e03380ca813f038ca34408b844a115a03bc40701ed018e075859c80a714e426c40298ce2073c10b40238052008c2a981af004e0126371870b10d21f1c1bc830d10ce1cec48140358c5247a2011c02300a6027c0248063006a00a4371816303ba0d1c03b866528464934045885d226e3e74918409f8046018c029809f165e1ba401486e30e4621bc84a920a813f008c031809f0dd200a403b88ff0e45027e01a80290abe005c011806300a600d401487a7168e52845be40498046018c0248029013b1a2404ac9b9002d02260aa81d68093008c031805300521b8c024920310de42543ec8a60809300d401180630e1221bc84a8029009207741a3924d00ef005c014404980521b8c01180630dd21a24a888a388047014c01a802904a201dc044846506b615cc2af802320ea53fc1e3831d16460ec47b38557057e0ff48ba8049002a05946bb408980ee00d4029808908ca15cc011907522ea53fc1e38abb21362a92044c035011205541ad4089806a53fc12b8465003603042b9907500a6008c1e38029168e098a03bc03504a2014c597835b0ae645d40aa907529fe2aac5d38b7d0d0a02bc03b87b72046031492440778052213c5304063806a0cac0318bcd006a2d2c03b808b00e30adc0468ce70b220c648fe83670a32134c18483ef03ce07ac13e84c700e2264203bc0290b7a014c5d584cb0dc63f8400b40638052018c00b40738632092a031c0350abe2d2c01a80531756132c01486e30c562d1c33f808b02aa018a035d2790075018ea4f942680ab21bc84a924d002d014e1038035806a00a437182191672014c558806300aa009c53582a529ca19947b2806b1df23b8c43282af03161e3418c847905bd01560298ab100aa00d4014857f170a29ac01382a880c7086401a80290dc62ce457880630051014e10c8b3900aa00a401a86e300a62e74aa18af100c7474c535405384322ce402a8029004e00d48ff84cb1fc62bc41af886b170a2ce442e8fd714d655fc157811b00a5015610c8b39006a00a42ae8bbc806b00a42ab8b6b04fe015401a80290aae2dac2a78b3900c62e74aa6836480c700a402a8c0b15e1015601486e30d7a2e740318bb50dda01545de86812a2229aa02ac063176a1af45ce94ff00aa2e12031c54f0052155c5b580350d7a2e74031835f27be2ef401384410dd2479a031c06329fe1c641b3406395622e1405780730d2a018a039c66b0b0604ba031d06323fa16444a08fdf1a32590c5394055899647f4673851d0c061a0a01ac0290aae2dac1fe854f006a2ce4535834d2a9621747ce8fd700aa494c5de40558052155c5b583fd0a9e00d459c8a6b2a9621747eb886520461b8caaf886b173a2e14a5884cb15e254248db957f15620554157942700a701dc5da403582c60ba2014c0350d7a0154031815500a60c1401a857b062a1a1c0458fe710de3ed403982ef238e0d94014407382c6018e01a80550ade15ec029866b00a6) (ReplayFast.packedGroup 6 0x1ac160882f10e6408c02c905f0591016602c806b05821bac6e5873903aa019202cc06706aa01641a38609050d0166035871d003a016420d809680d7019c15b835507a20c6414386bd018216441c8809709921ba41a4848b0e461e3440e887110de21dc86b8fb50f8e41e40f0810f005a0c2414f81d52cfa1fa2033c067058201ac38e807080d7009403382c1040e0e443748585052a19ec9f1887310e221dc811881d21ae1f1c257951909960b241be8287054a191c820884121920f6c09d406785ca01ac7f3832b012e01641588a9f00cd01ae343803905c1019e4378fb505821c74143910d23e2025a032c14d053d01660138349050d015e1b3850b06d1014e029950308fe014ca7f805700ca150429a80670116016403581d680b311fc029805700ca14d4269800d03b6019c37a8059011603240bd83b508fe014c02b80650a6a134c00681db0dea016407083e9097d01ae04585350a8200340ed94ff01921ca44a084390df21bd40c991fd06c20ab4338824f087e05ec035408b8a6a150400681db29fe022c37c8941198a023a033c06500ae14d400681db08fe014c03388a7011714d40c0843f102e4a5c43f4067801a019402b85350a82076c23f8053114e1b74033810d02f606d421f881700d221fa033c19305b90196006847f00a653fc2b191a900ce05ac0b48167102e01bc03284892782007440380270bc60a02032c00d00a6019c8d4816b01920192037d3c10359019e00681db00ce072c25a406780a6158c23f800d03b6032445380658872007202bc0532aae014c23f800d03b6015c2b1941309a653fc06486f500b205a40b7858d087206643ff805f85ca008202cc3fd088e02a421f40578ac6504c0ba929d0e55014ea7f800d00ae123c24482e10042009c0068057091e122417080530cae153c38886e310c6435c064805f056247248d0846f048d015e029854f001a083432b80c900be067401380210562217c0ca805680a7550400680c900be014c10686e300ae132c315802080af2dec1c84053801a032402f81db091e122412382e10a3e132c67285530dc632ac43180f3004100b60f7813d09f10096012855f065600b201dce9f066a39640cd9263042638b2016c00d0032339c0684025805a008c2af801b007604bc01280190b8a4c6a01dc02d0de6157c077402d8046157c2dc81350abe00b4077402f837e13f2011c02302c6006c2d1859f0046059c2a0857302d600bc01bc0fb06c900be7a180371b65008e00d85a30b3e00ec011802f0076131c01c801b0ade167c23580230b4616942b9938502fa077402c805706c900ee01d801b0b3e168c2b991fd00a50166197927912fa01741c84053a2223cd47a084df1e8500ee00d85a307d21bd2011d0e128ba57d200fc4e31ac9006e01d855f003600347b181db08a616ba00dc03b0512007c2af81b300364c4c9768259204e14a42f886410c9e07ac2d7401b8512014c0ee803b057600e400d95490abe50c402c80230a4a0b6c0b381cf154e310a02cc05303ba00ec2d691fd1001014e01d80390512006caa4801f02d651649898cd480772a74144801b0abe00e401d80bb01be16d201dcb450abe0a2400f94530b6500e62b8803912b200ec25584a516421b742629655014e0734033857702e20b7a01dd589007315c4b2a855f164205ac0b386dd01460b74011c0030b5d0086010800d0046076c0278152804700348fe80210df20c3412f800a8043003406480210ae6256c8fe95d28043003406494ff00420f2c1b683b9035e19f4244802b002a09dcaa190410d56211428f967a804353fc0068021004500ce28f83b6805711f431786290c620a4c05791d12b720312011c3d507a60e041ca819700150086831811c801b0744006401185720d24207400d801a050c2be857f004215042a1853902c2078c12e826f00221bd424b8065071a08147dd40218042003437c4021801a47f401580e9028615f4982857f001a057c0f1836104ba09bc21d86f51f76125c09b860300ee02041288021110e038412b81f5004614d4017817d12fa0e440198ad516a212545b440338a3e0a9c120840e804300340a1857d0afe057c1b086f50876078c7dd825d092e01dc040825104de04dc98280330076008421c80388077020493181a10166063c22580ad05aa070a01cc03b130203b44d683e309ce06341534033a60a0b5c16684b50a6a229c047843901b200ea015c0e902be07241b04021801a47f44c881430afa049c03681e3025200841d0800d00562faa011c25d02561be2006c11529ea4aa47ef815f001a0a4401181e904d60a8a011c00d0522057c0a1802306620cdc02c4023822a53d49548fdf254e00340a185c5011607c40a5802303c60874b1b82df02be0a44831835d051e1f2411386dd23520abc09e811529ea0a3c07b83c50286055429c805b00a60d1c1c7813d0c06078c98d8033007206bc2a98ded04d20464381806f079e1ae41c040398c0600cc09e81e3007209a41fb838506a61c0c35c40398dfe005c3718b47063a1d2458e40338066005c33285530dc6468c594403383c609a4141826106521b943308c7e801b0454a7a828f1fbe5774019906304b6032c006964322f212d412b81c104c5003608a94f51fbe0a3caee825b0196180c082814b03460bf40a1815f017e00cc831888b06ba)))) (q (q (ReplayFast.packedGroup 6 0x473c0ea8117116201e446d8270801f19ec3808347069203f420680ff08521bac15884cb0fee383460f84e08013001c38e800f06ca004c21c8009035e01bc7404013801e001c000867b003a006c13c81af0cf61c94438887721ae1f1c56f801323920a0a00dc1b704f5003e00380010cf60b9435e872510e621bc43b878d103a3ed43e3800f002606bc13d839f03c1004e33d872510ee1f1c43890d706f60de414d8299052e0bdc178827b05061ba428f84cb1fba13ec7cc83cd2035003e003867b0d7a1c9443890d7056e04740008347069210e42068317006206bc26186e90a3e3f7400c8f99074e0ff423f848905024fe405a81b506320c1c6414001800e19ec38e800f052e008c0098439000206bc03782a51d02180c6738364802700840118347001e196c14b80070cf61c7410380390abe11141dc87250996004c438887521ae1dd400d80fd06ca48d40d381a90111006e01080390772003c32d8007052e008c10384450026120c00c847f0412005433d82a50abe0d1c18c801a804700841cb839b001e196c14b80070cf618241b6820700721aac1dc82a51a721ba40098487091a0844020848303561d1c40485590abe001c38e807101a1008601380070dc623ea00dd2cd0c0652649458029064d003e00b8276800f001c01a801b000e008417280c9001e00ac1b68277035e0a5c0118adf0ac655040ed84451132147c08c8de500de37da011c65b052e001c064802b00421f143e1881d21ae1e048e483b923161aaa007c0170dc642041868027001d006e003801b0042005c13d8023050606bc02991c90a3e1fec2cb40238192005ca81802a8037008415882972afe0d247eb87bf06ee0c34007c20b0039001e0038027001e00741a88017052e000403786e3249a21747eb801b084609e40118b47049a55fc8408155038a0abc186861b0075008e59e804d1665006e0038027001e007400b8351249a21a43e3801b15be2cf200dc007004e003c00e801706a2493442e8fd70dc60a5c00080eb04ca2d1c0ef957f2102055415482af061a46a4a09936b060d003e0038147001e15a40038017052e030c00080eb07fa081c00d93d1004e4934432881d0072008c59381e508fe081c59984cb10ba1dc443190d707fa0a5c00081530dc615a44fa81a9087a29dc0aa81750a3a069ca3c8be727b9008e14b80010dc62d1c4fa8155035210f2007c0070032155c00380170032051c011855f040e00e401386570e22219440e95f1164e2d1c0aa803a800f003c01b806f070606bc003848f003200bc740827f06c900be1c181af000e123c00c8489061e0fe423f8091067618e434f8e8105fe040c139823f12724bd423b86d10f8615ec1d390d71fba0cf2003c00f070606bc0178007012200cc01b806f1d2e3a04256826b04ea3a8c945842723c610ca01bc001052e0bfa019c00f005e02441c181af068218e414980850001001e017800f0122001a017c02f0836001a017c27f001e0e0c1b8833b056208fc17f400f840e003c1958070801f003c00c804b29a238441958364801f102c19580078056001c007802f0032123c2c28033035e3dc41198e9a8067147c19e402f8032001c24785850056133401793b1044a3ef42bd8fc11e8a05cca948036805f071c79e400f8056003c003858500a2105400e400f8056001c2c282ff052e4aa47ef92670001001e0158383000e00e421b400780560e0c103802b000e0d9400c802b000e00bc00787b70065003e02583710036006401c830f090601242af833d0fce0bb42ee83a70762029419c869900b24e143ff8129001e087a02cc01900720c3c241801b00b2168402e40498b4a48bc704403380560cec1b8910d05fd00be19d836b0065001e015833d06761c0c1ef83f500321964172802f068208c40248039061e048c1f985dd0fc61fac7da8fa30e7a16fc2e086d323a2099c842925f02b2055c003404984621c0c4108039061d00be015833d0676006401783390e0600e4024830e805f00ac00c80391f1a0e9c9458603061e00bc1764049904208b417f40338e060d0411880390cb20c3c09183f3090617743f18fa3191e1c9c5fc402b80be00d401583950092014ca7f93b111324c241ab402b8066006412a81d9014200ac1dc4033806a0124019876b276208cc093857f00420ac40d7823f260e0a0a019c03500a6012403294ff006501960ed8f3b083a0ac40d7823f1cf248bc02c8282806700d4029804906c200840ed80190cb245d47b880330cfa01941de83bf0aa2148c29081af1eea09242ca853903060a6c72a80f51a01019608c81af016d012602f953680330064024830b00ca0d54010806b012e0ac4033823f050d01ae00c804906160324006406780920064006830a80cb012400c8035061501260248147012d012602483910646019400c80670dc6132c315807115b9019e0248067072101260328019004e081c5b781af08460122033c065003201345b74065801a1b8c0648097004252c400b40598232382201ac5730035006601a80c1003100d638e841b0033025c02c8035004e0264868925310de42541298605003100d603280350d7a0e4201ac0590dc6025c374872310de23dc01a8a4280cb019c005809700b2009c0324067812e07e402c406591ee026443790d101790166143806b05820164733809680b3) (ReplayFast.packedGroup 6 0xfac36d8011009e2d1428180c7190500260048ce92d021be2004d3c10022000400280cb03fa08a40a78093040a3eec0044013800215b40668108802300140d78ea101ce2682007c4cd0f61001e8958005801600441c18001000e003c0d283850d0216f4380812d20be0c6435e859106da09ec269906f045a020443981b900321be4a35800506a5004600786bd00160044013800f0002001c09685910992134c04086e3037200642118ad910c61fd40098bb32992318a009c10b075213ba008c02700aa0004003800f034a4264a8b400f8016001c82f801107060e541b6800f105d0046005800720be00443718013002a2cf4a778ba0802b009c003905f113e508c3328a328027002c0138001000e417c0088ac715ea2b9c84c82e310de055484a81c9003d00460088013002e194415795708027002c0088001002e1994009952303162cf418e86e30171004e0058011002e086459e8ac7163a1b8c07840118016004c008836c8027002c1918365072a0ac41c1843904f655fc868887723ba0d4c7de801d1f81003e4378fb5221a09ea003c00b002a004c0078027000e2ee4344801b063a005c33286471706548c1368b9a8037002c04e8bb8800f08640008113000e042c09f815d0bf206f4a2781e703f6158c1fe823d10321af4043819e800f002c0078015003608645d98367004e00040f7814d027a1bd4287870d12e6013c0998303286e001c03081f280370004344809d002e191c00d8219163a047c594401ba1321ba4438951121ae1b2401640158026003c5578219002a28340058ab5137223dc36b886f023e426455440138016003c013800100262ad4837886f212a006c00a8043003f005c00c85571ec9006e0058013001e2ad44e98a0c8027086400780270026006c00f92c30032002c33185bd004e1b8c56c80b910ba2cf44198b88803f002c1b3800f004e006c0aa9185004602bc6ac800b001e009c00d815506ce461401180af003a00840b8804f003e343a011c00b17120b8c58e40218016359c0578b8907122c7200ec1790a723c5a00dc00b2a4615ec3eb83671e2d004e005801100161a142f4800f004e0d9c0098ba1167a2ae457a89cf286d004e3738187002d003e0058383068a003c1b6801b070a41bc439902304f6372c009401b80160e0c000814d03aa09ec39c86eb002703041ca400f80160e0c1a28323087208c4344927704f60a341bb90ad02721eec00d839d073e000400786d1056a489c162873910e621c40ea82030d7a408c86b814d06260d5c159807521920e143d483af00f9003e0058383068a0c8c21c86890036003c13d828d04623fbc1b39482801f0abc199400d801e068c03d8007001600e495485330296004408d81b10019003e01c92a92482003c00580071fbe02fc201823507c20f0c1c58013025e1bda009c22300ad003e00580cf02624aa420180630fd900361b383650486074c30b400580724aa400080050032052400683f90002035c088811b0ac6092c05881ff2b3a5192006c0d702360912002c00700720004006810b0816059440188ad07ce14cc0a290e1001634642c88365001e001449a85391cfa15442368e1102320d5a007d3a107ce43846ce80010236001c69182012a5208bc4f1400d8816002c01c851d29ba003c00680118182106a007c3f704c20fb42a884a6801b002c01c8d19000e1474006800f06da0cec25386aa801f0e4c7ac800b0022004c744800f1ce9004e37281af06de0e0c1ab863309960abc09281c50c3500460058f071e16003e1b285350b210036005840b1a321474211855106da00342a8836d0002002c28e85bb0dca0d5c265874b072a1c041c9840b1d1239d41b381a5070a08ac340906f045a21cc2098cdb01f20aac9318980801b15441ab86e909961c8c438886f21ae3ed41158517236d001e003800102a2000c379800f02ca003414580cb04720884008855f1fbe0bf465681ef003a004ca01842c803b000c0008007002207b400e800b06324c1404d853504f90076000800b00061bcc0c7878b063207b429a930504f9004e00c8189031a5024a5d801d00ee088418c8acb09da01fc21c946927f20a84240841102020e4c1ba401180021bcc00680cb0016088411c800f02ca001c0a88003007e00644be80e309ee50242d58cad002630c418c81ed003a4c140088f751f063d6474f8ebb1c5a34bc06a815a8023004421c4013a90a027c9fc93d8801b00040a8800c800f00040a88007001b0fac3aa85330b420392003c00f0002000c3798239001a05cc0bb8179008a1cfc0038018801f00040a883e70a66048414e94dc801b000437980cb047200fc00c897d01c63732005c001001900265fe8018800f3d6c68384171eed0006003905f0001001e010811c8003001c33d8001012a0004003867b0e3a002410380390e4a21c486b800b001e0a0c1408023068e004c03982708047001c0048207000200e40078283001619ec39288770f8e21bc7da887121ae21cc8119493050a0a0400982711f1a4a2c19f894280271ba448a83b103aa01d2007c67b0e4a21dc3e3886f1f6a21c486b8873103a1e34abf81e10daa1b4401e83be8017001c33d80090072081c39288770f8e21bc7da8873103a408c3c688710abe000438e8365001e524c005957507aa0782005d0d7222a002c1418281050a)) (q (ReplayFast.packedGroup 3 0x160a004c00b06c9001e004800702da003c66a8007001206140bf816d03063d1469588870d5d003e00880090002004c0b6847b02820854007854c802700447a280050a32182a008c0110026000400b82cf0029005e00b88cd00261be432680dd0ca1005e2b18008802b08dc7644013802600540008017019a1b6c5a240178016002446680150022000400b85e1057a058c29e821a802f037c107401580220004083801500d201b407b849324361bf49278362802b002400a85631199005608386db0022486c1b1924f0dfa4cc47ae4011ad02001a004c00500120f5c40983eb0db600440698b448023001400483d71026) (q (ReplayFast.packedGroup 2 0xc35e83bb001619340f8801104763a02001c0050012001c00784cd035e002c37b86f500063a02004c219000200140d7800d2782556468c80091e8a0044046808308ce036c6718ff302fe061402d40099a3247f4004400d800200140d78e811d4200242bd800d23f900460238e808017002c2e3400f8016) (ReplayFast.packedGroup 0 0x400181210049000e00080050012001c00781af099a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32868 : (runProg 6 (evenMask 217) (s32868,get4 s32868 0) p32868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h90 h96 h106 h109 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32868 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3721,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z6078,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2665 u123 123),(R Z7254 u47 47),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z206 65),Z3958,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,(R Z5189 u86 86),Z1177,Z1177⟩,⟨Z2032,(R (R Z6530 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u53 Z2817 53),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4344,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨Z2216,(R (R Z6873 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7694 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4526,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1663 1),Z5732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z7027,Z2444,Z2444⟩,⟨Z3498,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5095 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,(R Z6198 u31 31),Z1945,Z1945⟩,⟨(R u124 Z2707 124),(R Z7280 u47 47),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4156 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1218,Z5256,Z1218,Z1218⟩,⟨Z2058,(R (R Z6650 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2857,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R Z540 u79 79),Z4368,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5537,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u42 Z2253 42),Z6913,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7747 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4605,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1762 u106 106),Z5801,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2485,Z7075,Z2485,Z2485⟩,Z3550⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3829,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z5129 u86 86),Z1087,Z1087⟩,⟨Z1971,(R Z6314 u31 31),Z1971,Z1971⟩,⟨(R u117 Z2740 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4188 u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1276 121),Z5312,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2079,(R Z6722 u31 31),Z2079,Z2079⟩,⟨(R Z2910 u128 128),Z7576,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4404,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1497 u125 125),Z5575,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2334 109),(R Z6943 u47 47),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3351,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),Z4668,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,Z5855,Z1814,Z1814⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3875,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1151 u31 31),(R Z5161 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2009,Z6422,Z2009,Z2009⟩,⟨(R u53 Z2760 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4237,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5458,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u42 Z2148 42),(R (R Z6792 u64 64) u128 128),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u57 Z2951 57),Z7647,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u109 (R u78 Z634 78) 109),Z4488,(R u109 (R u78 Z634 78) 109),(R u109 (R u78 Z634 78) 109)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5676,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u109 Z2382 109),(R Z7002 u31 31),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3415,(R (R Z7822 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z938,Z4696,Z938,Z938⟩,⟨(R u68 Z1853 68),Z6006,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2608 u122 122),Z7195,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5062 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z6098 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R Z2690 u60 60),(R Z7259 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4124 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1181,Z5223,Z1181,Z1181⟩,⟨Z2038,(R (R Z6566 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u53 Z2821 53),(R Z7465 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4352,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1391 u123 123),Z5508,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2224,Z6884,Z2224,Z2224⟩,⟨(R Z3180 u64 64),(R (R (R Z7704 u31 31) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4536,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1698 65),Z5737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R (R Z7033 u64 64) u128 128),Z2467,Z2467⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3789,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5100 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z6222 u47 47),Z1954,Z1954⟩,⟨(R u53 Z2721 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4166 u86 86),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5278,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2064,(R (R Z6670 u64 64) u128 128),Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R Z7503 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4377,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1471 u31 31),Z5552,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u124 Z2274 124),Z6922,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3257,(R (R Z7762 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z758,Z4615,Z758,Z758⟩,⟨Z1771,Z5812,Z1771,Z1771⟩,⟨Z2493,(R (R Z7127 u64 64) u128 128),Z2493,Z2493⟩,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z5134 u86 86),Z1095,Z1095⟩,⟨Z1975,Z6330,Z1975,Z1975⟩,⟨(R u117 Z2745 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4200,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1315 90),Z5425,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R Z7597 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4413,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1502 32),Z5582,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6962 u31 31),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3357,Z7797,Z3357,Z3357⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨Z1818,Z5862,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7179 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,(R Z5173 u86 86),Z1156,Z1156⟩,⟨Z2013,Z6450,Z2013,Z2013⟩,⟨(R u117 Z2780 117),(R Z7431 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4246,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1355,Z5475,Z1355,Z1355⟩,⟨(R u42 Z2155 42),Z6821,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u57 Z3011 57),(R Z7652 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4492,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5688,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u78 Z2389 78),(R (R Z7006 u31 31) u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3424,(R (R Z7829 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z950,Z4706,Z950,Z950⟩,⟨(R u68 Z1860 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,(R Z7199 u47 47),Z2613,Z2613⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5068 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,⟨(R u124 Z2697 124),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z225,(R Z4134 u86 86),Z225,Z225⟩,⟨(R u32 Z1187 32),Z5229,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2045,(R Z6578 u31 31),Z2045,Z2045⟩,⟨(R u117 Z2835 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z499 15),Z4356,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u32 Z1400 32),Z5526,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2233,(R (R Z6900 u64 64) u128 128),Z2233,Z2233⟩,⟨(R Z3184 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4545,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u42 Z1726 42),Z5746,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2476 u47 47),Z7038,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3799,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5106 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,⟨(R u53 Z2725 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z304,(R Z4174 u86 86),Z304,Z304⟩,⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z6682,Z2068,Z2068⟩,⟨Z2897,Z7526,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z555 4),Z4386,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,Z5557,Z1475,Z1475⟩,⟨(R u124 Z2287 124),Z6928,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3263 u123 123) u125 125),(R Z7772 u31 31),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z797 78),Z4650,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1782,Z5841,Z1782,Z1782⟩,⟨Z2502,(R (R Z7136 u64 64) u128 128),Z2502,Z2502⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3840,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1100,(R Z5141 u86 86),Z1100,Z1100⟩,⟨Z1990,(R (R Z6346 u64 64) u128 128),Z1990,Z1990⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7380 u47 47),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),Z4217,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1320 90),Z5430,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u121 Z2125 121),Z6756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4417,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5656,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R u42 Z2359 42),Z6978,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3375,(R Z7805 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z905 90),Z4685,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1828 4),Z5871,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2581,(R Z7185 u47 47),Z2581,Z2581⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5178 u86 86),Z1161,Z1161⟩,⟨Z2023,Z6470,Z2023,Z2023⟩,⟨(R u117 Z2785 117),(R Z7450 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4314,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,Z5490,Z1368,Z1368⟩,⟨(R u42 Z2161 42),Z6843,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 Z3015 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4505,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1620 32),Z5694,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u109 Z2429 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3460,(R (R Z7836 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z961,Z4715,Z961,Z961⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2635,(R Z7218 u31 31),Z2635,Z2635⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5088 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨(R u124 Z2703 124),Z7274,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4144 u86 86),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1200 32),Z5234,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2052,(R (R Z6626 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u117 Z2845 117),(R Z7480 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z512 15),Z4364,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5531,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2240 u123 123),(R Z6908 u31 31),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7739 u31 31),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z4594,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1744,Z5796,Z1744,Z1744⟩,⟨(R Z2480 u64 64),(R (R Z7052 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3542⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z5111 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z6298,Z1966,Z1966⟩,⟨(R u53 Z2735 53),Z7299,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4183 u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5302,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2073,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2073,Z2073⟩,⟨(R Z2906 u128 128),(R (R Z7551 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4397,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1485,Z5568,Z1485,Z1485⟩,⟨(R u109 Z2325 109),(R Z6937 u31 31),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),Z4660,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1802,Z5846,Z1802,Z1802⟩,⟨(R Z2506 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3866,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1130,(R Z5147 u86 86),Z1130,Z1130⟩,⟨(R Z2003 u47 47),Z6394,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2756 53),(R (R Z7394 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4230,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u90 Z1328 90),Z5450,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u42 Z2141 42),(R Z6784 u31 31),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2942 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4477,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1590,Z5662,Z1590,Z1590⟩,⟨(R (R Z2372 u14 14) u45 45),(R Z6992 u31 31),(R (R Z2372 u14 14) u45 45),(R (R Z2372 u14 14) u45 45)⟩,⟨Z3382,(R (R Z7814 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z926,Z4689,Z926,Z926⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2598,Z7191,Z2598,Z2598⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z3902 u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1166,(R Z5183 u86 86),Z1166,Z1166⟩,⟨Z2027,(R (R Z6489 u64 64) u128 128),Z2027,Z2027⟩,⟨(R u53 Z2807 53),(R Z7455 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5495,Z1373,Z1373⟩,⟨(R Z2210 u47 47),(R Z6860 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R Z7682 u47 47),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z688 78),Z4510,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5707,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2435,(R (R Z7021 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3489,(R (R Z7842 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z968,Z4720,Z968,Z968⟩,⟨(R u117 Z1900 117),(R Z6065 u31 31),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2660 u123 123),Z7234,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5058 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6082,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2666,(R (R Z7256 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3966,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5192 u86 86),Z1178,Z1178⟩,⟨Z2033,(R Z6534 u31 31),Z2033,Z2033⟩,⟨(R u53 Z2818 53),Z7461,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4345,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z5502,Z1384,Z1384⟩,⟨Z2219,(R Z6878 u47 47),Z2219,Z2219⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7695,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4528,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1689 65),Z5733,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2452 u79 79),(R Z7028 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3505,(R (R Z7851 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z5096 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1947,Z6206,Z1947,Z1947⟩,⟨(R u124 Z2709 124),(R (R Z7282 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4162 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5261,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2059,Z6654,Z2059,Z2059⟩,⟨Z2859,(R (R Z7488 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z541 u79 79),Z4373,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,Z5538,Z1447,Z1447⟩,⟨(R u42 Z2255 42),(R Z6914 u47 47),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7753 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4608,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),Z5802,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2487,Z7076,Z2487,Z2487⟩,Z3574⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3830,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5131 u86 86),Z1088,Z1088⟩,⟨Z1972,Z6318,Z1972,Z1972⟩,⟨(R u117 Z2741 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨(R u121 Z1277 121),Z5419,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2080,Z6723,Z2080,Z2080⟩,⟨(R Z2911 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4405,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1498 u125 125),Z5577,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2336 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3352,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z859,Z4670,Z859,Z859⟩,⟨Z1815,Z5856,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3876,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1153 u31 31),(R Z5163 u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2010,Z6430,Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z7426,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4238,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5460,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u42 Z2149 42),Z6801,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7649 u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z4489,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R Z1601 u96 96),Z5678,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u109 (R u78 Z2383 78) 109),(R Z7003 u31 31),(R u109 (R u78 Z2383 78) 109),(R u109 (R u78 Z2383 78) 109)⟩,⟨Z3417,(R Z7824 u47 47),Z3417,Z3417⟩⟩,⟨⟨Z941,Z4701,Z941,Z941⟩,⟨(R u68 Z1854 68),Z6010,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,Z7196,Z2609,Z2609⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5064 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R Z2692 u60 60),(R Z7260 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4130 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,Z5224,Z1182,Z1182⟩,⟨Z2039,(R (R Z6567 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u53 Z2822 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z4353,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R Z1393 u123 123),Z5521,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2226,Z6885,Z2226,Z2226⟩,⟨(R Z3181 u64 64),(R Z7709 u47 47),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4537,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2469,Z2469⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3791,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5101 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1957,(R (R Z6230 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u53 Z2722 53),(R Z7287 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4168 u86 86),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1233 u96 96),Z5281,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2065,Z6673,Z2065,Z2065⟩,⟨(R Z2883 u64 64),Z7507,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4378,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z5553,Z1472,Z1472⟩,⟨(R u124 Z2276 124),(R Z6923 u31 31),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z7765 u64 64) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4616,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,Z5813,Z1773,Z1773⟩,⟨Z2495,Z7129,Z2495,Z2495⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1097,(R Z5136 u86 86),Z1097,Z1097⟩,⟨Z1976,Z6334,Z1976,Z1976⟩,⟨(R u117 Z2747 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4206,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1316 90),Z5426,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6740,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2918 57),(R Z7598 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1504 32),Z5583,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6965,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3359,Z7799,Z3359,Z3359⟩⟩,⟨⟨(R Z888 u26 26),Z4677,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1822 4),Z5864,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z7180,Z2560,Z2560⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,(R Z5174 u86 86),Z1157,Z1157⟩,⟨Z2014,Z6454,Z2014,Z2014⟩,⟨(R u117 Z2781 117),(R (R Z7433 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4248,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1363 u31 31),Z5477,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2157 42),Z6823,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z3012 57),(R Z7654 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4496,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1605 u79 79),Z5689,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u78 Z2390 78),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3425,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z954,Z4708,Z954,Z954⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2621,Z7200,Z2621,Z2621⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5069 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1933,Z6150,Z1933,Z1933⟩,⟨Z2698,Z7266,Z2698,Z2698⟩⟩,⟨⟨Z228,(R Z4136 u86 86),Z228,Z228⟩,⟨(R u32 Z1191 32),Z5230,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2046,(R Z6582 u31 31),Z2046,Z2046⟩,⟨(R u117 Z2836 117),Z7475,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4361,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5527,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2236 u123 123),Z6902,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z701 78),Z4546,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u42 Z1729 42),Z5748,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7042,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3801,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5108 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,Z6274,Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z7295,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z310,(R Z4176 u86 86),Z310,Z310⟩,⟨(R u57 Z1253 57),Z5296,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2070,(R (R Z6686 u64 64) u128 128),Z2070,Z2070⟩,⟨Z2898,(R (R Z7530 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z557 4),Z4388,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,Z5558,Z1476,Z1476⟩,⟨(R Z2290 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3317,(R (R Z7773 u31 31) u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1787,Z5842,Z1787,Z1787⟩,⟨(R Z2503 u128 128),(R (R (R Z7144 u31 31) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3841,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1101,(R Z5142 u86 86),Z1101,Z1101⟩,⟨(R Z1998 u47 47),Z6350,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2753,(R (R Z7382 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z4220,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u90 Z1322 90),Z5445,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6763 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2927 57),(R (R Z7611 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z595,Z4418,Z595,Z595⟩,⟨(R u90 Z1533 90),Z5657,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u42 Z2360 42),(R Z6979 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3376,(R (R Z7807 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z913 u86 86),Z4686,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),Z5954,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2582,(R (R Z7187 u64 64) u128 128),Z2582,Z2582⟩,Z3645⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1163,(R Z5179 u86 86),Z1163,Z1163⟩,⟨Z2024,Z6474,Z2024,Z2024⟩,⟨(R u117 Z2787 117),(R (R Z7452 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4316,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,Z5492,Z1369,Z1369⟩,⟨(R u42 Z2162 42),(R (R Z6847 u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 Z3098 124),(R (R Z7677 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4506,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1623 32),Z5700,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u109 Z2430 109),Z7016,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3464,(R Z7837 u47 47),Z3464,Z3464⟩⟩,⟨⟨Z964,Z4716,Z964,Z964⟩,⟨(R u53 Z1874 53),Z6050,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2639,Z7220,Z2639,Z2639⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5090 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1941,Z6182,Z1941,Z1941⟩,⟨Z2704,(R Z7275 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R Z254 u14 14),(R Z4146 u86 86),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),Z5247,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2053,Z6634,Z2053,Z2053⟩,⟨(R u117 Z2846 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,Z4365,Z517,Z517⟩,⟨(R u124 Z1429 124),Z5533,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2241 u123 123),Z6909,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3209 u122 122) u125 125),(R (R (R Z7740 u31 31) u64 64) u128 128),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u15 Z706 15),Z4596,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1750,Z5797,Z1750,Z1750⟩,⟨Z2481,Z7053,Z2481,Z2481⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3826,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5113 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,Z6302,Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z7301,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4184 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5303,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2076,(R (R (R Z6707 u47 47) u64 64) u128 128),Z2076,Z2076⟩,⟨(R Z2907 u128 128),(R (R Z7563 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4398,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1487,Z5570,Z1487,Z1487⟩,⟨(R u109 Z2326 109),Z6938,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7782 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),Z4665,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,Z5848,Z1803,Z1803⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7160 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3868,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R Z5158 u86 86),Z1135,Z1135⟩,⟨Z2004,(R (R Z6398 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u53 Z2757 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4233,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5452,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u42 Z2143 42),Z6785,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2943 121),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4479,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,Z5673,Z1592,Z1592⟩,⟨(R u109 Z2376 109),(R Z6998 u47 47),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3385,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨(R u4 Z1837 4),Z5990,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2599,Z7192,Z2599,Z2599⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3906,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1169,(R Z5185 u86 86),Z1169,Z1169⟩,⟨Z2028,(R (R Z6490 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u53 Z2808 53),(R Z7456 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5497,Z1375,Z1375⟩,⟨(R Z2212 u47 47),(R (R Z6862 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7684 u64 64) u128 128),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4512,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5718,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u109 Z2438 109),Z7023,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3491,(R Z7843 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z969,Z4729,Z969,Z969⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2661 u123 123),(R Z7235 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5059 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z6090 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2667,(R Z7257 u31 31),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3970,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,Z5216,Z1179,Z1179⟩,⟨Z2035,Z6550,Z2035,Z2035⟩,⟨(R u53 Z2819 53),Z7462,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4346,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1389 u123 123),Z5504,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2220,(R (R Z6880 u64 64) u128 128),Z2220,Z2220⟩,⟨Z3158,(R (R Z7696 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z694 78),Z4530,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u65 Z1692 65),Z5734,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R (R Z7030 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3506,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5097 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6214,Z1949,Z1949⟩,⟨(R u124 Z2710 124),Z7283,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z281,(R Z4164 u86 86),Z281,Z281⟩,⟨(R (R Z1230 u86 86) u96 96),Z5264,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2061,Z6658,Z2061,Z2061⟩,⟨Z2878,(R Z7492 u31 31),Z2878,Z2878⟩⟩,⟨⟨Z543,Z4374,Z543,Z543⟩,⟨(R Z1469 u31 31),Z5540,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2267 u60 60),(R (R Z6916 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7758 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4613,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),Z5805,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2489,(R (R Z7081 u64 64) u128 128),Z2489,Z2489⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3831,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5132 u86 86),Z1090,Z1090⟩,⟨Z1973,Z6322,Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4196,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5420,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2081,Z6725,Z2081,Z2081⟩,⟨(R u57 Z2914 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4406,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1499 u125 125),Z5579,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6946,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3353,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z864,Z4672,Z864,Z864⟩,⟨Z1816,Z5858,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7176,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3877,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1154 u31 31),(R Z5164 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2011,Z6442,Z2011,Z2011⟩,⟨(R u53 Z2762 53),Z7428,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4240,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨(R u42 Z2151 42),(R (R Z6805 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7650,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4490,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5679,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u109 (R u78 Z2384 78) 109),(R Z7004 u31 31),(R u109 (R u78 Z2384 78) 109),(R u109 (R u78 Z2384 78) 109)⟩,⟨Z3418,(R (R Z7826 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z943,Z4702,Z943,Z943⟩,⟨(R u68 Z1857 68),Z6014,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2610 u122 122),Z7197,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5066 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z6122,Z1928,Z1928⟩,⟨Z2693,(R Z7261 u31 31),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z218 65),(R Z4132 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),Z5226,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2040,(R Z6574 u31 31),Z2040,Z2040⟩,⟨(R u117 Z2833 117),Z7470,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4354,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1394,Z5523,Z1394,Z1394⟩,⟨Z2228,Z6886,Z2228,Z2228⟩,⟨(R Z3182 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4538,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1706,Z5743,Z1706,Z1706⟩,⟨Z2472,(R (R Z7036 u64 64) u128 128),Z2472,Z2472⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3792,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5103 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1959,Z6234,Z1959,Z1959⟩,⟨(R u53 Z2723 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4169 u86 86),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5283,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2066,Z6674,Z2066,Z2066⟩,⟨Z2891,(R (R Z7511 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z551 4),Z4380,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1473 u31 31),Z5554,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u124 Z2278 124),Z6924,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),Z4617,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1777,Z5816,Z1777,Z1777⟩,⟨Z2498,Z7132,Z2498,Z2498⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R Z5137 u86 86),Z1098,Z1098⟩,⟨Z1977,(R Z6338 u47 47),Z1977,Z1977⟩,⟨(R u117 Z2748 117),(R (R Z7367 u31 31) u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4209,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 Z1317 90),Z5427,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6749,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),(R Z7599 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4415,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z6970 u64 64) u128 128),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3372,(R (R Z7802 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z892 90),Z4678,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u4 Z1825 4),Z5865,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2576,Z7182,Z2576,Z2576⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R Z5176 u86 86),Z1158,Z1158⟩,⟨Z2018,(R Z6458 u31 31),Z2018,Z2018⟩,⟨(R u117 Z2782 117),(R Z7441 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z384,Z4250,Z384,Z384⟩,⟨(R Z1364 u31 31),Z5479,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2158 42),Z6824,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 Z3013 57),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4497,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1617 32),Z5691,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u78 Z2394 78),Z7010,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3427,(R (R Z7832 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z956,Z4713,Z956,Z956⟩,⟨(R u68 Z1863 68),Z6038,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2623,(R (R Z7201 u64 64) u128 128),Z2623,Z2623⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5071 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,(R (R Z6166 u64 64) u128 128),Z1935,Z1935⟩,⟨(R u124 Z2700 124),Z7268,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4141 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1193 32),Z5231,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2047,(R (R Z6590 u31 31) u47 47),Z2047,Z2047⟩,⟨(R u117 Z2843 117),(R Z7476 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z505 15),Z4362,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u90 Z1422 90),Z5528,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2238 u123 123),Z6905,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z7733 u31 31),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4548,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1735,Z5749,Z1735,Z1735⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7044 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3803,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5109 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1964,(R (R Z6290 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u53 Z2729 53),Z7297,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,(R Z4181 u86 86),Z317,Z317⟩,⟨(R u57 Z1254 57),Z5297,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,(R Z6690 u47 47),Z2071,Z2071⟩,⟨Z2901,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),Z4394,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z5566,Z1479,Z1479⟩,⟨(R u109 Z2322 109),Z6934,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R (R Z7775 u31 31) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4654,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1788,Z5843,Z1788,Z1788⟩,⟨(R Z2504 u128 128),Z7146,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3854,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1102,(R Z5144 u86 86),Z1102,Z1102⟩,⟨(R Z2001 u47 47),Z6354,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z7387 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4228,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u90 Z1325 90),Z5447,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6779,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2928 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z599,Z4420,Z599,Z599⟩,⟨(R u78 Z1536 78),Z5659,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2362,(R (R Z6981 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3378,(R (R Z7811 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z917,Z4687,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5958,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2584,Z7188,Z2584,Z2584⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1164,(R Z5181 u86 86),Z1164,Z1164⟩,⟨Z2025,Z6478,Z2025,Z2025⟩,⟨(R Z2805 u86 86),(R Z7453 u31 31),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z398 1),Z4324,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5493,Z1370,Z1370⟩,⟨Z2189,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2189,Z2189⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z7679 u47 47),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z686 78),Z4507,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5703,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2432,Z7018,Z2432,Z2432⟩,⟨Z3465,(R (R Z7839 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z966,Z4717,Z966,Z966⟩,⟨(R u53 Z1883 53),Z6054,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2649,(R (R Z7226 u64 64) u128 128),Z2649,Z2649⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5091 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1942,Z6194,Z1942,Z1942⟩,⟨Z2705,(R (R Z7277 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z256 78),(R Z4148 u86 86),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1205,Z5249,Z1205,Z1205⟩,⟨Z2055,Z6638,Z2055,Z2055⟩,⟨(R u117 Z2847 117),(R Z7483 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z529,Z4366,Z529,Z529⟩,⟨(R u124 Z1430 124),Z5535,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2242,Z6910,Z2242,Z2242⟩,⟨Z3211,Z7743,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z707 15),Z4600,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1760 u106 106),Z5798,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2482,Z7071,Z2482,Z2482⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3827,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5114 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,Z6306,Z1969,Z1969⟩,⟨(R u117 Z2737 117),Z7303,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,(R Z4185 u86 86),Z330,Z330⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5308,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2077,(R (R Z6710 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2908,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z566 4),Z4400,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1495 u125 125),Z5571,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2328 109),Z6940,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5849,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3873,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1141,(R Z5159 u86 86),Z1141,Z1141⟩,⟨Z2007,Z6410,Z2007,Z2007⟩,⟨(R u53 Z2758 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4234,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5453,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u42 Z2145 42),Z6787,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2944 121),(R Z7640 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z4480,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1594,Z5674,Z1594,Z1594⟩,⟨(R u109 Z2377 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3412,(R (R Z7817 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨(R u68 Z1848 68),(R Z5994 u31 31),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,(R Z7193 u31 31),Z2602,Z2602⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3914,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,(R Z5186 u86 86),Z1172,Z1172⟩,⟨Z2029,Z6494,Z2029,Z2029⟩,⟨(R u53 Z2809 53),(R Z7457 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4336,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5498,Z1378,Z1378⟩,⟨Z2213,(R (R Z6868 u64 64) u128 128),Z2213,Z2213⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),Z4517,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5721,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u109 Z2439 109),(R Z7024 u47 47),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3493,(R (R Z7845 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z970,Z4730,Z970,Z970⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6075,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2662,(R (R Z7237 u64 64) u128 128),Z2662,Z2662⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5061 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6094,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2689,(R Z7258 u31 31),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,Z5218,Z1180,Z1180⟩,⟨Z2036,(R (R Z6565 u64 64) u128 128),Z2036,Z2036⟩,⟨(R u53 Z2820 53),Z7464,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,Z4350,Z436,Z436⟩,⟨(R Z1390 u123 123),Z5505,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2222,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3179 u64 64),(R Z7697 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4532,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,(R Z7031 u47 47),Z2465,Z2465⟩,Z3527⟩⟩,⟨⟨⟨Z35,Z3787,Z35,Z35⟩,⟨Z1023,(R Z5098 u86 86),Z1023,Z1023⟩,⟨Z1951,Z6218,Z1951,Z1951⟩,⟨Z2715,(R Z7284 u47 47),Z2715,Z2715⟩⟩,⟨⟨(R u15 Z289 15),(R Z4165 u86 86),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1231 u86 86),Z5266,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2062,(R Z6662 u47 47),Z2062,Z2062⟩,⟨(R Z2880 u64 64),Z7494,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z544 u79 79),Z4376,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1470 u31 31),Z5541,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2273,Z6920,Z2273,Z2273⟩,⟨(R (R Z3237 u31 31) u47 47),Z7759,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4614,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨Z2491,(R (R Z7117 u64 64) u128 128),Z2491,Z2491⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3832,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,(R Z5133 u86 86),Z1093,Z1093⟩,⟨Z1974,Z6326,Z1974,Z1974⟩,⟨(R u117 Z2744 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4198,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2082,(R (R Z6730 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u57 Z2916 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4408,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6958 u64 64) u128 128),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3355,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z885 u26 26),Z4674,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7178,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3878,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1155 u31 31),(R Z5172 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2012,(R (R Z6446 u64 64) u128 128),Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z7429,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4245,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1349,Z5474,Z1349,Z1349⟩,⟨(R u42 Z2154 42),Z6808,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3010 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4491,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5687,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2388,(R Z7005 u31 31),Z2388,Z2388⟩,⟨Z3422,(R Z7827 u47 47),Z3422,Z3422⟩⟩,⟨⟨Z948,Z4704,Z948,Z948⟩,⟨(R u68 Z1859 68),(R Z6018 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2611 u122 122),Z7198,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5067 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1929,(R Z6134 u31 31),Z1929,Z1929⟩,⟨(R u124 Z2694 124),(R (R Z7262 u31 31) u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4133 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,Z5228,Z1186,Z1186⟩,⟨Z2044,(R Z6577 u31 31),Z2044,Z2044⟩,⟨(R u117 Z2834 117),(R Z7471 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z4355,Z493,Z493⟩,⟨(R u32 Z1399 32),Z5525,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2230,(R Z6892 u31 31),Z2230,Z2230⟩,⟨Z3183,(R (R Z7726 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z699 78),Z4540,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R (R Z2475 u47 47) u64 64),Z7037,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3797,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5104 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1961,Z6254,Z1961,Z1961⟩,⟨(R u53 Z2724 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4170 u86 86),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨Z2067,(R Z6678 u47 47),Z2067,Z2067⟩,⟨Z2895,(R Z7522 u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),Z4385,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,Z5555,Z1474,Z1474⟩,⟨(R u124 Z2285 124),Z6926,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z7768 u64 64) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4620,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1779,Z5839,Z1779,Z1779⟩,⟨(R Z2501 u128 128),Z7133,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3839,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1099,(R Z5139 u86 86),Z1099,Z1099⟩,⟨Z1984,Z6342,Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4212,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1319 90),Z5429,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u121 Z2123 121),(R Z6755 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R (R Z7602 u31 31) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4416,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1515 32),Z5654,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2348,Z6975,Z2348,Z2348⟩,⟨Z3373,Z7804,Z3373,Z3373⟩⟩,⟨⟨(R u90 Z899 90),Z4680,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1827 4),Z5868,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2580,Z7184,Z2580,Z2580⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,(R Z5177 u86 86),Z1160,Z1160⟩,⟨Z2021,Z6462,Z2021,Z2021⟩,⟨(R u117 Z2784 117),(R (R Z7443 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,Z4252,Z387,Z387⟩,⟨(R Z1367 u31 31),Z5488,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u42 Z2160 42),(R (R Z6828 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z3014 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4500,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1618 32),Z5692,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u109 Z2428 109),Z7012,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3430,(R Z7834 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z958,Z4714,Z958,Z958⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2634,Z7216,Z2634,Z2634⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R Z5072 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z6170,Z1937,Z1937⟩,⟨(R u124 Z2701 124),(R (R Z7271 u64 64) u128 128),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4142 u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),Z5233,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2050,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2050,Z2050⟩,⟨(R u117 Z2844 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z506 15),Z4363,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u90 Z1423 90),Z5530,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2239 u123 123),Z6907,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z7738 u31 31) u47 47),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u78 Z703 78),Z4552,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1741,Z5752,Z1741,Z1741⟩,⟨(R (R Z2479 u47 47) u64 64),Z7047,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3806,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5110 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1965,Z6294,Z1965,Z1965⟩,⟨(R u53 Z2732 53),(R Z7298 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z323,(R Z4182 u86 86),Z323,Z323⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5301,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2072,(R (R Z6698 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2904,(R (R Z7545 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z561 4),Z4396,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1484,Z5567,Z1484,Z1484⟩,⟨(R u109 Z2323 109),Z6936,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3331,(R (R Z7779 u31 31) u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨(R Z2505 u128 128),Z7148,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z5146 u86 86),Z1129,Z1129⟩,⟨(R Z2002 u47 47),Z6362,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2755 53),Z7388,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4229,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u90 Z1326 90),Z5448,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u42 Z2138 42),Z6781,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2929 57),Z7619,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z611 15),Z4472,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5661,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R u42 Z2365 42),(R (R Z6991 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3380,(R Z7812 u47 47),Z3380,Z3380⟩⟩,⟨⟨Z924,Z4688,Z924,Z924⟩,⟨(R u4 Z1834 4),Z5970,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,Z7190,Z2585,Z2585⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R Z5182 u86 86),Z1165,Z1165⟩,⟨Z2026,(R Z6482 u47 47),Z2026,Z2026⟩,⟨Z2806,(R Z7454 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z4326,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z5494,Z1372,Z1372⟩,⟨Z2198,Z6859,Z2198,Z2198⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z7681 u64 64) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z687 78),Z4508,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5704,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2433,(R Z7019 u47 47),Z2433,Z2433⟩,⟨Z3488,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z967,Z4718,Z967,Z967⟩,⟨(R u53 Z1887 53),Z6058,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2658,Z7233,Z2658,Z2658⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5093 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1944,(R Z6197 u31 31),Z1944,Z1944⟩,⟨(R u124 Z2706 124),Z7279,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4154 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1215,Z5251,Z1215,Z1215⟩,⟨Z2056,(R Z6642 u47 47),Z2056,Z2056⟩,⟨(R u117 Z2848 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z535,Z4367,Z535,Z535⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5536,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u42 Z2243 42),Z6911,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7744,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4604,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1761,Z5800,Z1761,Z1761⟩,⟨Z2484,(R Z7073 u31 31),Z2484,Z2484⟩,Z3547⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3828,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z5127 u86 86),Z1082,Z1082⟩,⟨Z1970,Z6310,Z1970,Z1970⟩,⟨(R u117 Z2738 117),(R Z7304 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4186 u86 86),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1274 121),Z5309,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2078,Z6716,Z2078,Z2078⟩,⟨(R Z2909 u128 128),Z7568,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4402,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1496 u125 125),Z5572,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2332 109),Z6942,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3341,(R (R Z7788 u31 31) u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z849 65),Z4667,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7166 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3874,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1150 u31 31),(R Z5160 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2008,(R Z6414 u31 31),Z2008,Z2008⟩,⟨(R u53 Z2759 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4236,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5457,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u42 Z2147 42),(R Z6790 u47 47),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z7642 u64 64) u128 128),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z633 78),Z4487,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1597,Z5675,Z1597,Z1597⟩,⟨(R u109 (R u78 Z2378 78) 109),(R Z7001 u31 31),(R u109 (R u78 Z2378 78) 109),(R u109 (R u78 Z2378 78) 109)⟩,⟨Z3413,Z7819,Z3413,Z3413⟩⟩,⟨⟨Z935,Z4694,Z935,Z935⟩,⟨(R u68 Z1851 68),Z5998,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2607 u122 122),Z7194,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3926,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5188 u86 86),Z1176,Z1176⟩,⟨Z2030,(R Z6498 u31 31),Z2030,Z2030⟩,⟨(R u53 Z2810 53),(R (R Z7458 u31 31) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4342,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5499,Z1379,Z1379⟩,⟨(R Z2215 u47 47),(R Z6871 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7687 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4520,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1659,Z5723,Z1659,Z1659⟩,⟨(R u109 Z2441 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3495,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z973 4),Z4731,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z6077,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2663 u123 123),(R (R Z7247 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32868 ok32868)
