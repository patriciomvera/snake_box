import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s31598 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506533) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 1008906378532257846) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005647) (lf 1022435873004388378) (lf 6376005647) (lf 6376005647)) (node (lf 1974511) (lf 1044956070835716132) (lf 1974511) (lf 1974511))) (node (node (lf 1138699) (lf 1144013270325116980) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 8855464078357723643962) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 140752723574840) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 999920076709412932) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 138547391594580) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1144046255204073556) (lf 3825655861) (lf 3825655861)) (node (lf 140202699612375) (lf 1153029266142167052) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099733975230)) (node (node (lf 87971266199692) (lf 9297978767246163886132) (lf 87971266199692) (lf 87971266199692)) (node (lf 55531042086981) (lf 1022435872064864268) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7231862349700968775702) (lf 135805189808295) (lf 135805189808295)) (lf 3244331))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 8412724203990356328502) (lf 3825541157) (lf 3825541157)) (node (lf 53331750395921) (lf 138003474546720) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347153) (lf 1153022671488221232) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1171471) (lf 1135007170716205110) (lf 1171471) (lf 1171471)) (node (lf 3825639475) (lf 139646433132620) (lf 3825639475) (lf 3825639475)) (node (lf 15101272279) (lf 1022439174357893188) (lf 15101272279) (lf 15101272279)) (node (lf 17249001689) (lf 140752254009424) (lf 17249001689) (lf 17249001689))) (node (node (lf 5972893719) (lf 1144031962157006934) (lf 5972893719) (lf 5972893719)) (node (lf 3959840795) (lf 9298239994716249522262) (lf 3959840795) (lf 3959840795)) (node (lf 141302345490653) (lf 8191102044336818536462) (lf 141302345490653) (lf 141302345490653)) (lf 3416479)) (node (node (lf 10403111055) (lf 1144013269854945332) (lf 10403111055) (lf 10403111055)) (node (lf 127008023044291) (lf 1130517865209397262) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404873) (lf 999920073622405142) (lf 132506789404873) (lf 132506789404873)) (lf 3375425))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 11879620749) (lf 1026922976333365306) (lf 11879620749) (lf 11879620749)) (node (lf 14430134467) (lf 140754334023716) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1153025970560024632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 1135009369605242938) (lf 10805715087) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 1144037459110920268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439179) (lf 1044959922079203408) (lf 121510733439179) (lf 121510733439179)) (lf 1153056760913395896)) (node (node (lf 14564139161) (lf 1080987064931844192) (lf 14564139161) (lf 14564139161)) (node (lf 8523341879) (lf 9372081016405773746266) (lf 8523341879) (lf 8523341879)) (node (lf 141302345441441) (lf 990900779202691086) (lf 141302345441441) (lf 141302345441441)) (lf 3211535)) (node (node (lf 1318945) (lf 8412724202890844700724) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 1022425976996937748) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 7674593220167616217120) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440975))) (node (node (node (lf 79791760605869320014184452) (lf 98964972666932) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130854635831462) (lf 8486466146488078221370) (lf 130854635831462) (lf 130854635831462)) (node (lf 52232775720983) (lf 1022425978875985968) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 7969930293024530235454) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 138547525812300) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1026940568519524436) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 1044959923018727518) (lf 53332690034775) (lf 53332690034775)) (lf 1153060609606975724)) (node (node (lf 14698373275) (lf 1144040758115811430) (lf 14698373275) (lf 14698373275)) (node (lf 4228259873) (lf 9298240003512342544486) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 6789140490831622602772) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 11208532131) (lf 8412553067204515938358) (lf 11208532131) (lf 11208532131)) (node (lf 6107521091) (lf 1022431474689376278) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 7969930276531855818784) (lf 8389501005) (lf 8389501005)) (lf 3359067)))) (node (node (node (node (lf 286731) (lf 3211625) (lf 286731) (lf 286731)) (node (lf 10847144912192706764806) (lf 1144014369366638646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12322848423588385046542) (lf 140752723329050) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1974385) (lf 7674701309857208188966) (lf 1974385) (lf 1974385))) (node (node (lf 1812062219) (lf 837769595309211702) (lf 1812062219) (lf 1812062219)) (node (lf 3959873587) (lf 9298194943326812946490) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 1022431477373730878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 990906280519008326) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312262) (lf 981902375437156438) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11511025036863824265240) (lf 8855419057754612645974) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1144037465621479638) (lf 1153035863212032012) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002353)) (node (node (lf 120956615032972) (lf 7896044232040197341236) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907571876035) (lf 140752723214348) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 1153018271696814102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 8855464076158700388406) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353681) (lf 140754333990944) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1153030368069730352) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1187857) (lf 102263641702458) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1035945568885194828) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 1022431477910601798) (lf 15101272265) (lf 15101272265)) (node (lf 17248985321) (lf 999920078051590232) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825475609) (lf 1026940570868416602) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998078618) (lf 8855446081551400173658) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025179297) (lf 7674674275065304383502) (lf 123710025179297) (lf 123710025179297)) (lf 3178761)) (node (node (lf 14966546575) (lf 1026919677798547508) (lf 14966546575) (lf 14966546575)) (node (lf 1035945575462789254) (lf 1044959917650018318) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241481) (lf 1153018271965249562) (lf 15638241481) (lf 15638241481)) (lf 3260741))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (node (lf 11812503692) (lf 1144016568389828666) (lf 11812503692) (lf 11812503692)) (node (lf 981902380672499858) (lf 1022424878693253158) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 8191291218610912624696) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 9060384844) (lf 11879456909) (lf 11879456909)) (node (lf 31339772796967) (lf 1080990361923141708) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610245001371) (lf 140754334384208) (lf 122610245001371) (lf 122610245001371)) (lf 1024123)) (node (node (lf 1270046982567772170) (lf 1144037459715145824) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564859) (lf 8855473106447699329120) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005191840) (lf 8191291195521168441358) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195157)) (node (node (lf 1319065) (lf 9371954894725486215220) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 1022439171136667668) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 990888685782564896) (lf 1941707) (lf 1941707)) (lf 3375445))) (node (node (node (lf 1646727) (lf 981883683873701940) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 8265123232001670463546) (lf 1450033) (lf 1450033)) (node (lf 65427317907479) (lf 1044959919931719728) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389566517) (lf 1153035866567475262) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 117656804573268) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 1026943867054456916) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701911) (lf 140754334580840) (lf 69825498701911) (lf 69825498701911)) (lf 2089087)) (node (node (lf 14698111115) (lf 1144046255673950320) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 1022395190134030348) (lf 3825606689) (lf 3825606689)) (node (lf 128108474179749) (lf 7231952420594004721684) (lf 128108474179749) (lf 128108474179749)) (lf 3211553)) (node (node (lf 1351717) (lf 9371783759039157452854) (lf 1351717) (lf 1351717)) (node (lf 119860392116362) (lf 1022439171270885398) (lf 119860392116362) (lf 119860392116362)) (node (lf 16980484325) (lf 1153040262600785952) (lf 16980484325) (lf 16980484325)) (lf 3490139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 9298122883533751631926) (lf 15503646887) (lf 15503646887)) (node (lf 5436448841) (lf 1022418281220735008) (lf 5436448841) (lf 5436448841)) (node (lf 13577312605488510992432) (lf 8191291208715307974694) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403045515) (lf 963870384875814966) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 9372080998813587701818) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1022439173955239998) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 999920076843630662) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 1026938371845161046) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 8855446079352376918102) (lf 12416639129) (lf 12416639129)) (node (lf 53332689952801) (lf 1153002877996924942) (lf 53332689952801) (lf 53332689952801)) (lf 141304358904033)) (node (node (lf 12819112091) (lf 9297996781644673400884) (lf 12819112091) (lf 12819112091)) (node (lf 125357547602052) (lf 1022405085873045518) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227529) (lf 1153025968278323222) (lf 62129454227529) (lf 62129454227529)) (lf 3227961))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 9298194941127789690934) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430928) (lf 1022421580024102948) (lf 131956429430928) (lf 131956429430928)) (node (lf 8892402629997261095088) (lf 999920075367235632) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 981886982408585274) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 1008926169741606988) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844703002698) (lf 1044959921408114758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16443580601) (lf 140753059414120) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805780631) (lf 1135026961791287386) (lf 10805780631) (lf 10805780631)) (node (lf 483381) (lf 8855464095949909688410) (lf 483381) (lf 483381)) (node (lf 123709890961617) (lf 990896381156114446) (lf 123709890961617) (lf 123709890961617)) (lf 3293449)) (node (node (lf 14966841495) (lf 8043744285419708792884) (lf 14966841495) (lf 14966841495)) (node (lf 5436416071) (lf 1022401787740766228) (lf 5436416071) (lf 5436416071)) (node (lf 8855486620552901755048) (lf 8191291202118238208026) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663))) (node (node (node (lf 1630343) (lf 98965106622469) (lf 1630343) (lf 1630343)) (node (lf 15839035532) (lf 1026922976333430842) (lf 15839035532) (lf 15839035532)) (node (lf 12544308436063486623812) (lf 124809335062566) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023635) (lf 8560289150480558047288) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 123154362794060) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 1144046255204073548) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 1044959922616074328) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2072827)) (node (node (lf 10404369013426299748362) (lf 1080989263955099748) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 17114325175) (lf 9372026976508780085344) (lf 17114325175) (lf 17114325175)) (node (lf 1859683) (lf 999920073085534222) (lf 1859683) (lf 1859683)) (lf 3326229)) (node (node (lf 15100813457) (lf 9298239976024551850036) (lf 15100813457) (lf 15100813457)) (node (lf 14564335817) (lf 1022401787874983958) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 990893083829141536) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 1646725) (lf 1026919680147488820) (lf 1646725) (lf 1646725)) (node (lf 1450153) (lf 9298140900131284402234) (lf 1450153) (lf 1450153)) (node (lf 119311441748119) (lf 140754334122032) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072821) (lf 140752253861950) (lf 2072821) (lf 2072821))) (node (node (lf 46732801122323) (lf 119855827861588) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 1144037459110920276) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604059) (lf 1152999579327774732) (lf 8523604059) (lf 8523604059)) (lf 14093884496544365527102)) (node (node (lf 14832378011) (lf 1144052852273938439) (lf 14832378011) (lf 14832378011)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 7674701299961603538964) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 10773348927599102173188) (lf 1008906378532192310) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 100344827885064449117683724) (lf 1022407285701640218) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1153043561135718432) (lf 7584211047) (lf 7584211047)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 8486484158687564480566) (lf 3288670247) (lf 3288670247)) (node (lf 7584096337) (lf 1022431475360464928) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 1153043561538371622) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887797105876965343236) (lf 1035927978779656246) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824099) (lf 125351037141068) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 1022425980218163268) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577781975) (lf 990910679236673616) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9298185951520720978006) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 1153003977508569102) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 17248952545)) (node (node (lf 14966595735) (lf 981883680853688372) (lf 14966595735) (lf 14966595735)) (node (lf 98531217821732469624815622) (lf 1022418280012775438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 990906277297782806) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 102260219150394) (lf 12416589993) (lf 12416589993)) (node (lf 5839167571) (lf 1022435873675477028) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 7305766438277950718008) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 1035930177802911802) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 1144034160575987788) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825607806998102042) (lf 124809335406672) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17248755897)) (node (node (lf 12416393365) (lf 1026943867054456839) (lf 12416393365) (lf 12416393365)) (node (lf 173731159162932) (lf 9298194960918998990938) (lf 173731159162932) (lf 173731159162932)) (node (lf 123709890896033) (lf 990899679691046926) (lf 123709890896033) (lf 123709890896033)) (lf 3260685)) (node (node (lf 999903581619568790) (lf 8265123228703135580212) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5973286981) (lf 1022413882368851988) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 999920073890840602) (lf 909387) (lf 909387)) (lf 3457357))) (node (node (node (lf 204817) (lf 819754097153851444) (lf 204817) (lf 204817)) (node (lf 16040583345) (lf 1144016568389894202) (lf 16040583345) (lf 16040583345)) (node (lf 12544308436063486509076) (lf 140754334040102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056371) (lf 7674737351848366751806) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 126452897726540) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 1080981565829988436) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353243) (lf 138003609256030) (lf 16980353243) (lf 16980353243)) (lf 2072701)) (node (node (lf 1794203) (lf 1144039658738401380) (lf 1794203) (lf 1794203)) (node (lf 516145) (lf 9371981942711529554020) (lf 516145) (lf 516145)) (node (lf 1892579) (lf 1153049057485979662) (lf 1892579) (lf 1892579)) (lf 3277079)) (node (node (lf 2617548835) (lf 837769591886659638) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022413882503069718) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1153025968949411872) (lf 8389533805) (lf 8389533805)) (lf 3227993))) (node (node (node (lf 1384601) (lf 1080962875676033076) (lf 1384601) (lf 1384601)) (node (lf 16174686353) (lf 8855446063959214129210) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 1022431476971077688) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 8191246189211708604484) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981059645284720644) (lf 125351037140999) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 1080990361923141716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 1153018271025725452) (lf 15101321435) (lf 15101321435)) (lf 141304358887615)) (node (node (lf 10805747853) (lf 8264961099116549947444) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 1022418279878557708) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 8191291198819703324692) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407)) (node (node (lf 15369314469) (lf 1135007169977614390) (lf 15369314469) (lf 15369314469)) (node (lf 5436432455) (lf 1022421579353014298) (lf 5436432455) (lf 5436432455)) (node (lf 909415) (lf 990893084097576996) (lf 909415) (lf 909415)) (lf 3375461))))) (node (node (node (node (node (lf 286727) (lf 3359079) (lf 286727) (lf 286727)) (node (lf 10846928731713944436742) (lf 1026920777310175286) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5033746447) (lf 124809334964250) (lf 5033746447) (lf 5033746447)) (node (lf 17114718439) (lf 140752253648932) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 1144013269854748679) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 9298185936127558189114) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 140754334187576) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 140752253911108) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 138547525812308) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 1144052852273938516) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967070935) (lf 7674737324360576057356) (lf 14967070935) (lf 14967070935)) (lf 9445881521099197104318)) (node (node (lf 990879889287708812) (lf 9371765743541136310324) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926090784102505085681668) (lf 124809334849548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 7305658333195195957270) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 9298167919530025418806) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418129) (lf 1022439171941974048) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347121) (lf 990896383437815856) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1215980696489771014) (lf 102259682131973) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3557187605) (lf 981902372551442508) (lf 3557187605) (lf 3557187605)) (node (lf 123709622509721) (lf 1044959921273897028) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249001657) (lf 8560289163674697580624) (lf 17249001657) (lf 17249001657))) (node (node (lf 2214797333) (lf 1008926172224684122) (lf 2214797333) (lf 2214797333)) (node (lf 3959775259) (lf 9372026971011221946454) (lf 3959775259) (lf 3959775259)) (node (lf 123710025212065) (lf 1153012773601722382) (lf 123710025212065) (lf 123710025212065)) (lf 3514795)) (node (node (lf 12819062935) (lf 963869282075836468) (lf 12819062935) (lf 12819062935)) (node (lf 963880284776317062) (lf 1022435872199081998) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257865) (lf 140752253534230) (lf 15638257865) (lf 15638257865)) (lf 3473729))) (node (node (node (lf 122887) (lf 3359103) (lf 122887) (lf 122887)) (node (lf 15906250917) (lf 1035930175722324026) (lf 15906250917) (lf 15906250917)) (node (lf 14430134419) (lf 1022413883576811558) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 990899682509619256) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 1135009369739460666) (lf 11879456911) (lf 11879456911)) (node (lf 1098977826827436180) (lf 1080989262411497548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510733439131) (lf 140751447810128) (lf 121510733439131) (lf 121510733439131)) (lf 1108019664322756792)) (node (node (lf 7969822190145161576596) (lf 1135030260326170720) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 8855464099248444571744) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345375905) (lf 8560181040999756775438) (lf 141302345375905) (lf 141302345375905)) (lf 3244303)) (node (node (lf 6509830169) (lf 8486511179185817124916) (lf 6509830169) (lf 6509830169)) (node (lf 13490512069) (lf 1022431474555158548) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 6789194540624220913696) (lf 1958125) (lf 1958125)) (lf 3457359))) (node (node (node (lf 1187975) (lf 98961684070407) (lf 1187975) (lf 1187975)) (node (lf 130853696225422) (lf 8855401027962940342330) (lf 130853696225422) (lf 130853696225422)) (node (lf 48934106488855) (lf 1022431476434206768) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 990906279982137406) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 139646903238732) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1080983764853276756) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338139) (lf 140752723886174) (lf 6510338139) (lf 6510338139)) (lf 1153060609606975708)) (node (node (lf 12550627475) (lf 1144040758250029158) (lf 12550627475) (lf 12550627475)) (node (lf 466993) (lf 9372026979807314968678) (lf 466993) (lf 466993)) (node (lf 107598678076773038304280644) (lf 7231862348601457147924) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315)) (node (node (lf 12013838499) (lf 8486340043499488362550) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 1130517865746268182) (lf 6107521035) (lf 6107521035)) (node (lf 16175177957) (lf 990906277968871456) (lf 16175177957) (lf 16175177957)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 8043744286519220420662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879407054862) (lf 1022407286104293408) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 62129856913489) (lf 1153025969352065062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885804043) (lf 100064484229174) (lf 2885804043) (lf 2885804043)) (node (lf 12282405043) (lf 9371981919621785370682) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 1130517868430622782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089207) (lf 8191291226307494019142) (lf 2089207) (lf 2089207))) (node (node (lf 10256777044238822162438) (lf 981902375571374166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107974297) (lf 9298140915524447191126) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 999920072951316492) (lf 1843297) (lf 1843297)) (lf 141304359002337)) (node (node (lf 120957017686156) (lf 8043618184630142189620) (lf 120957017686156) (lf 120957017686156)) (node (lf 109964384813188) (lf 140754333827084) (lf 109964384813188) (lf 109964384813188)) (node (lf 1908841) (lf 7674674279463350894614) (lf 1908841) (lf 1908841)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 9298185933928534933558) (lf 11342766245) (lf 11342766245)) (node (lf 131956429430984) (lf 1022408385884373028) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419117745) (lf 990906279042613296) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1140973581) (lf 102263507550266) (lf 1140973581) (lf 1140973581)) (node (lf 3557072917) (lf 1080981565829988428) (lf 3557072917) (lf 3557072917)) (node (lf 15101272217) (lf 1022435875957178438) (lf 15101272217) (lf 15101272217)) (node (lf 17248985305) (lf 140752254074968) (lf 17248985305) (lf 17248985305))) (node (node (lf 5972959257) (lf 1035947770123173978) (lf 5972959257) (lf 5972959257)) (node (lf 137451705688218) (lf 9298167939321234718810) (lf 137451705688218) (lf 137451705688218)) (node (lf 141302345490641) (lf 8191183109130111352846) (lf 141302345490641) (lf 141302345490641)) (lf 3211529)) (node (node (lf 14966841499) (lf 1080962874132299828) (lf 14966841499) (lf 14966841499)) (node (lf 1035945575395639430) (lf 140752723230734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 1153025968546758682) (lf 15638241449) (lf 15638241449)) (lf 3342661))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 15839133860) (lf 963872580610719802) (lf 15839133860) (lf 15839133860)) (node (lf 48933972369477) (lf 1022425978204897318) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 999920075904106552) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 117656670355532) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 1135033558256894028) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 124809335472216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1040507)) (node (node (lf 1270064574753816586) (lf 1035953267547095140) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 9298194964217533874272) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005126304) (lf 1153035863346249742) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227925)) (node (node (lf 1319057) (lf 9298185932829023305780) (lf 1319057) (lf 1319057)) (node (lf 14027399365) (lf 1044959918052671508) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 1153018272367902752) (lf 1958115) (lf 1958115)) (lf 3424597))) (node (node (node (lf 1187973) (lf 1008905281637974068) (lf 1187973) (lf 1187973)) (node (lf 7583703081) (lf 8412697184591615311930) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151174) (lf 140749300326448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 990910678028714046) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 119852807913477) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1035951066443415636) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620447) (lf 7305550241306580729868) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529118)) (node (node (lf 14698373275) (lf 1144046255808168048) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969377509408) (lf 1022398488668962828) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074085041039229124) (lf 7674674278363839266836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244321)) (node (node (lf 10773132748219717271556) (lf 100061195894838) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 1044959918186889238) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 999920074293493792) (lf 1941733) (lf 1941733)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 9371909859828724056118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223437) (lf 1022421579755667488) (lf 6510223437) (lf 6510223437)) (node (lf 13577312605488510795824) (lf 1153035864956862502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 909811796654784651) (lf 981884783385329718) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 12550856883) (lf 117653516222540) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 1044959920871243838) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 140752253927494) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429642899) (lf 1035945570965700694) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9298167937122211463254) (lf 12416622761) (lf 12416622761)) (node (lf 53332287299617) (lf 7305586271203111387150) (lf 53332287299617) (lf 53332287299617)) (lf 17249050865)) (node (node (lf 14966595739) (lf 9371783757939645825076) (lf 14966595739) (lf 14966595739)) (node (lf 125357748953220) (lf 1022407284896333838) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454227497) (lf 990900779739562006) (lf 62129454227497) (lf 62129454227497)) (lf 3277113))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 9298239977124063477814) (lf 11879653541) (lf 11879653541)) (node (lf 1080987069898621072) (lf 1022424878559035428) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107209818288) (lf 140752253747248) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214731789) (lf 1008908580172857402) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 1026940568519524428) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844703002650) (lf 140752723689542) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16443449529)) (node (node (lf 12416393367) (lf 1135026961925505114) (lf 12416393367) (lf 12416393367)) (node (lf 1024059) (lf 9298185953719744233562) (lf 1024059) (lf 1024059)) (node (lf 141302345474265) (lf 1153025967741452302) (lf 141302345474265) (lf 141302345474265)) (lf 3178765)) (node (node (lf 14966841487) (lf 8265105214304626065460) (lf 14966841487) (lf 14966841487)) (node (lf 5973286983) (lf 1022405086275698708) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 8560226083593100328986) (lf 909421) (lf 909421)) (lf 3375437))) (node (node (node (lf 139271) (lf 100064618266629) (lf 139271) (lf 139271)) (node (lf 12819243175) (lf 1035930175722389562) (lf 12819243175) (lf 12819243175)) (node (lf 12544182333624451366932) (lf 1022439172344627238) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023603) (lf 1153043562746331192) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 125353251864652) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1144052852273938508) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 140752723837016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2089211)) (node (node (lf 1269907) (lf 1135032459349426276) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 9372081019704308629600) (lf 17114325175) (lf 17114325175)) (node (lf 827491) (lf 140752253468686) (lf 827491) (lf 827491)) (lf 3162391)) (node (node (lf 15100813465) (lf 9372026952319524274228) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 1022405086409916438) (lf 15638077641) (lf 15638077641)) (node (lf 1126030764565872842) (lf 1153022670414479392) (lf 1126030764565872842) (lf 1126030764565872842)) (lf 3473751))) (node (node (node (lf 1253521) (lf 1035926879268028468) (lf 1253521) (lf 1253521)) (node (lf 1450129) (lf 9371927876426256826426) (lf 1450129) (lf 1450129)) (node (lf 122610110881991) (lf 1022421581366280248) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 1153043563148984382) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 123151745449989) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1080989262411497556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604055) (lf 5903624713299868942348) (lf 8523604055) (lf 8523604055)) (lf 115457101795695841518534718)) (node (node (lf 10403094669) (lf 1144052852877934716) (lf 10403094669) (lf 10403094669)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1153025968144105492) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 12148056227) (lf 1026920777310109750) (lf 12148056227) (lf 12148056227)) (node (lf 12249124497688531386380) (lf 1022408385213284378) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523751535) (lf 1153018272636338212) (lf 8523751535) (lf 8523751535)) (lf 3473761)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 8855419040162426601526) (lf 3825541159) (lf 3825541159)) (node (lf 6510223377) (lf 1022435873407041568) (lf 6510223377) (lf 6510223377)) (node (lf 141303419363537) (lf 7010591507102250238000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1207006482650996740) (lf 1035927978913873974) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550824083) (lf 126450682986572) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 1022431477776384068) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781943) (lf 8191327260602071187536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 1135024762768031830) (lf 1677910037) (lf 1677910037)) (node (lf 4228341803) (lf 9371972927815693402198) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401054597152) (lf 1153009475066789902) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1157564759124345056)) (node (node (lf 12819112079) (lf 1008905279020564532) (lf 12819112079) (lf 12819112079)) (node (lf 118210990497987) (lf 1022424877082640398) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404901) (lf 8191291199919214952470) (lf 132506789404901) (lf 132506789404901)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 963872580610654266) (lf 15637815465) (lf 15637815465)) (node (lf 6107603027) (lf 124809335046180) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 7674701319752812838968) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 1035930177937129530) (lf 5436088337) (lf 5436088337)) (node (lf 828761849185206420) (lf 1026943867054456908) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350227) (lf 138003474939984) (lf 122610379350227) (lf 122610379350227)) (lf 15638143161)) (node (node (lf 14563877013) (lf 1026943869403299936) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 9371981937213971415130) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 8191237152325639897102) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 999903581619568782) (lf 8855419039062914973748) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 7047028805) (lf 1022418280415428628) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 140752253567002) (lf 909355) (lf 909355)) (lf 3490125))) (node (node (node (lf 335889) (lf 819754097288069172) (lf 335889) (lf 335889)) (node (lf 16040468623) (lf 8043744288718243676218) (lf 16040468623) (lf 16040468623)) (node (lf 1761367) (lf 1022418282294476848) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 7969885257028256448574) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 131950321729612) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 1135024762163740756) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980386013) (lf 127558584336488) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756268)) (node (node (lf 12550627475) (lf 1080990363332509798) (lf 12550627475) (lf 12550627475)) (node (lf 516129) (lf 9298240002412830916708) (lf 516129) (lf 516129)) (node (lf 1859779) (lf 1153003977911222292) (lf 1859779) (lf 1859779)) (lf 3293463)) (node (node (lf 2885984291) (lf 7896044233139708969014) (lf 2885984291) (lf 2885984291)) (node (lf 630859) (lf 1022418280549646358) (lf 630859) (lf 630859)) (node (lf 7584194637) (lf 990899680899006496) (lf 7584194637) (lf 7584194637)) (lf 3277145))) (node (node (node (lf 1646745) (lf 1135006071070359604) (lf 1646745) (lf 1646745)) (node (lf 16174686377) (lf 9298167921729048674362) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631447) (lf 1022435875017654328) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547829) (lf 8560181070686570725444) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 125353386082388) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 1135033558256894036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 990893082486964236) (lf 140202833862871) (lf 140202833862871)) (lf 141304358756543)) (node (node (lf 14832378005) (lf 8412535051706494795828) (lf 14832378005) (lf 14832378005)) (node (lf 8338874188302428700867) (lf 1022424876948422668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1153035863748902932) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211559)) (node (node (lf 15369412773) (lf 1144014369366573110) (lf 15369412773) (lf 15369412773)) (node (lf 6376005703) (lf 1022424877887946778) (lf 6376005703) (lf 6376005703)) (node (lf 1040495) (lf 7674701308757696561188) (lf 1040495) (lf 1040495)) (lf 3391845))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 1035927976699134006) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6375923727) (lf 1022439171539320858) (lf 6375923727) (lf 6375923727)) (node (lf 1958119) (lf 1153018272770555942) (lf 1958119) (lf 1958119))) (node (node (lf 1812045835) (lf 1144013270459334708) (lf 1812045835) (lf 1812045835)) (node (lf 3557187619) (lf 9371972912422530613306) (lf 3557187619) (lf 3557187619)) (node (lf 9076798002144061571270) (lf 1022424880303865918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 1153043563551637572) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777027746147745798) (lf 139646903238740) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655849) (lf 8265123247394833252438) (lf 3825655849) (lf 3825655849)) (node (lf 17114587355) (lf 8191246158425383026700) (lf 17114587355) (lf 17114587355)) (lf 9408965512754617893054)) (node (node (lf 120957017735316) (lf 837768491838160948) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926681079912863791333380) (lf 1022439170599796748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 7674593214670058078230) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 9371954895824997842998) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461164236816) (lf 1044959918857977888) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419314385) (lf 1153025970023153712) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187983) (lf 102263507484730) (lf 1187983) (lf 1187983)) (node (lf 3825639461) (lf 1008923970718318668) (lf 3825639461) (lf 3825639461)) (node (lf 14564384969) (lf 140752723673156) (lf 14564384969) (lf 14564384969)) (node (lf 16577798329) (lf 1153043564356943952) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 1008926172358901850) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 9372081014206750490710) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123710025179345) (lf 1153018271159943182) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 14966546583) (lf 981883680853753908) (lf 14966546583) (lf 14966546583)) (node (lf 1035937878814244998) (lf 124809334865934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257833) (lf 1153043560464629782) (lf 15638257833) (lf 15638257833)) (lf 3522881))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 15906250893) (lf 1080966172667117626) (lf 15906250893) (lf 15906250893)) (node (lf 14698569923) (lf 1022418281623388198) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 8191246182614638837816) (lf 2056437) (lf 2056437))) (node (node (lf 14026940559) (lf 1144016568860000314) (lf 14026940559) (lf 14026940559)) (node (lf 1098979476296204436) (lf 1135032458745249868) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245066955) (lf 140752723771472) (lf 122610245066955) (lf 122610245066955)) (lf 1153056760108089528)) (node (node (lf 1269787) (lf 1135030260460388448) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 9298185957018279116896) (lf 12819325111) (lf 12819325111)) (node (lf 9445746397716005191888) (lf 1153030365788028942) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3260687)) (node (node (lf 6509830161) (lf 8855446060660679245876) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 1022435872601735188) (lf 14027399367) (lf 14027399367)) (node (lf 1941731) (lf 7010555469509138186272) (lf 1941731) (lf 1941731)) (lf 3490127))) (node (node (node (lf 1253511) (lf 98965106884660) (lf 1253511) (lf 1253511)) (node (lf 130854635831438) (lf 9298122885732774887482) (lf 130854635831438) (lf 130854635831438)) (node (lf 52232641470487) (lf 1022435874480783408) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566565) (lf 8191291221909447508030) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 139647037456460) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 1135026961187029076) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 140754334498910) (lf 69825498701915) (lf 69825498701915)) (lf 1153060609606910172)) (node (node (lf 14698111123) (lf 1135039056419192944) (lf 14698111123) (lf 14698111123)) (node (lf 466977) (lf 9372081023002843512934) (lf 466977) (lf 466977)) (node (lf 107598678076773038304280612) (lf 7674584206371291693076) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277083)) (node (node (lf 12013854883) (lf 8855274924974350483510) (lf 12013854883) (lf 12013854883)) (node (lf 14698504387) (lf 1022435872735952918) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 8191291205416773091360) (lf 16980517101) (lf 16980517101)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 8412679167994082541622) (lf 12282290339) (lf 12282290339)) (node (lf 12322920488879004368910) (lf 1022408385615937568) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 62129454063665) (lf 8191246172719034187814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 100064618446902) (lf 9597722763) (lf 9597722763)) (node (lf 12550840499) (lf 9298239979323086733370) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 1022435875420307518) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 1153035867104346182) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 1008923973335646294) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 9371927891819419615318) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 140752253452300) (lf 53332690018385) (lf 53332690018385)) (lf 17249067249)) (node (node (lf 10805797015) (lf 8264979113515059462196) (lf 10805797015) (lf 10805797015)) (node (lf 1026930679425286276) (lf 1022398488803180558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 990893083158052886) (lf 62129454243941) (lf 62129454243941)) (lf 3473719))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 9371972910223507357750) (lf 11879653543) (lf 11879653543)) (node (lf 123159329702032) (lf 1022413883442593828) (lf 123159329702032) (lf 123159329702032)) (node (lf 9445818464107210014928) (lf 1153035865627951152) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214731791) (lf 102263641767994) (lf 2214731791) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1135024762163740748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008925627905540248) (lf 124809335324742) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248985273) (lf 1153043564893814872) (lf 17248985273) (lf 17248985273))) (node (node (lf 5973155865) (lf 1080983766262743130) (lf 5973155865) (lf 5973155865)) (node (lf 137451504287898) (lf 9371954915616207143002) (lf 137451504287898) (lf 137451504287898)) (node (lf 123710025113761) (lf 1153022669206519822) (lf 123710025113761) (lf 123710025113761)) (lf 3227913)) (node (node (lf 12819030159) (lf 1135006070466052148) (lf 12819030159) (lf 12819030159)) (node (lf 1646665) (lf 140754333843470) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 7674737332057157451802) (lf 16175145161) (lf 16175145161)) (lf 3162439))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 129754184581260) (lf 981886979388637242) (lf 129754184581260) (lf 129754184581260)) (node (lf 46734814781461) (lf 1022431475763118118) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 1044956072177893432) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 117656804573260) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930775) (lf 1144040757645852748) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 138003475005528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007707)) (node (node (lf 1270064576834265106) (lf 1035953267681312868) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325179) (lf 9371981940512506298464) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397715736690848) (lf 8191327224318187470862) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277077)) (node (node (lf 1843361) (lf 9371972909123995729972) (lf 1843361) (lf 1843361)) (node (lf 14564270277) (lf 140752723279892) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 7010591498306157215776) (lf 2056431) (lf 2056431)) (lf 3473749))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 7583703057) (lf 8486484160886587736122) (lf 7583703057) (lf 7583703057)) (node (lf 103367511432038939215151126) (lf 140752723509296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 1153040264614051902) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 119855693643860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1080987063388209236) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 7674485122781442850828) (lf 6376087639) (lf 6376087639)) (lf 14093884496544902529086)) (node (node (lf 10805797013) (lf 1144052852273938437) (lf 10805797013) (lf 10805797013)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7969822183543728963604) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277089)) (node (node (lf 10773348921001831055364) (lf 963870381587398710) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531386436) (lf 140754333909014) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2072813) (lf 1044956070567280672) (lf 2072813) (lf 2072813)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8265123229802647207990) (lf 1384489) (lf 1384489)) (node (lf 7583965261) (lf 1022424878290599968) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488242360368) (lf 999920074696146982) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1155085) (lf 1008906381149601846) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 119852807913548) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 140752723623998) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783959) (lf 8560289158177139441734) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429905047) (lf 1035945571099918422) (lf 14429905047) (lf 14429905047)) (node (lf 12416622745) (lf 9371954913417183887446) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457315920) (lf 990874390923231246) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17249050849)) (node (node (lf 10805764239) (lf 98961684267060) (lf 10805764239) (lf 10805764239)) (node (lf 1630279) (lf 1022408384407977998) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8191246163922941165590) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309881))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 9372026953419035902006) (lf 12416524453) (lf 12416524453)) (node (lf 1080987069898621072) (lf 1022425978070679588) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464106941382832) (lf 1153043562209460272) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3288473613) (lf 1026922978548154426) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1080983764853276748) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844702937114) (lf 140754334302278) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 17248887001)) (node (node (lf 14563877015) (lf 1144034161046044762) (lf 14563877015) (lf 14563877015)) (node (lf 8389091381) (lf 9371972930014716657754) (lf 8389091381) (lf 8389091381)) (node (lf 123709890961569) (lf 7305793436785970806798) (lf 123709890961569) (lf 123709890961569)) (lf 3195149)) (node (node (lf 855771900466610318) (lf 9298122882434240004148) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7047028807) (lf 1022407285298987028) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1153035864151556122) (lf 893003) (lf 893003)) (lf 3391821))) (node (node (node (lf 204807) (lf 8926167047) (lf 204807) (lf 204807)) (node (lf 11879637135) (lf 1080966172667183162) (lf 11879637135) (lf 11879637135)) (node (lf 12544308436063486623764) (lf 1044959919260631078) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 7674728344649111994430) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 125353386082380) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1008923970718318676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 140754334449752) (lf 139103322218715) (lf 139103322218715)) (lf 2056411)) (node (node (lf 1269899) (lf 1135032459483644004) (lf 1269899) (lf 1269899)) (node (lf 2089151) (lf 8855473108646722584676) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 8560289127390813863950) (lf 843875) (lf 843875)) (lf 3211543)) (node (node (lf 15100813457) (lf 9372080995515052818484) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 1022407285433204758) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 7674701306558673305632) (lf 1941613) (lf 1941613)) (lf 3178841))) (node (node (node (lf 1384593) (lf 1035926879402246196) (lf 1384593) (lf 1384593)) (node (lf 1974449) (lf 8412724206189379584058) (lf 1974449) (lf 1974449)) (node (lf 122610110881943) (lf 1022424879901212728) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007221) (lf 1153049060707205182) (lf 2007221) (lf 2007221))) (node (node (lf 10182981044251920580612) (lf 123151745449991) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 1135032458745249876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195735) (lf 7674512144379207122956) (lf 123710025195735) (lf 123710025195735)) (lf 141304358953183)) (node (node (lf 14832328853) (lf 819754093328646196) (lf 14832328853) (lf 14832328853)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8191246162823429537812) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)) (node (node (lf 125906229436579) (lf 1035927976699068470) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124496039062568972) (lf 1022413882771505178) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 925807) (lf 7231952429390097743908) (lf 925807) (lf 925807)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 9298140897932261146678) (lf 7046766631) (lf 7046766631)) (node (lf 7583965201) (lf 120957017284640) (lf 7583965201) (lf 7583965201)) (node (lf 141303419363505) (lf 7674674293757002055728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155211) (lf 1080963975187660854) (lf 1155211) (lf 1155211)) (node (lf 6863008549520194945170) (lf 131948912214092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 1022435875822960708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577650871) (lf 1153040265822011472) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797335) (lf 1135024762902249558) (lf 2214797335) (lf 2214797335)) (node (lf 4228341787) (lf 8855473100950141190230) (lf 4228341787) (lf 4228341787)) (node (lf 123710025212121) (lf 1153011674090078222) (lf 123710025212121) (lf 123710025212121)) (lf 3195139)) (node (node (lf 14966595727) (lf 1080962874132234292) (lf 14966595727) (lf 14966595727)) (node (lf 127007083520195) (lf 1022425976594284558) (lf 127007083520195) (lf 127007083520195)) (node (lf 15638257893) (lf 1153035863883120662) (lf 15638257893) (lf 15638257893)) (lf 3309885))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 981886979388571706) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 1044959919126413348) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 990896383974686776) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 1080966174076698682) (lf 5436219409) (lf 5436219409)) (node (lf 1098979476296319140) (lf 1080987063388209228) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610379350219) (lf 1022439175163199568) (lf 122610379350219) (lf 122610379350219)) (lf 1153056760913527000)) (node (node (lf 12416458905) (lf 1035951068658057312) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 9298239996915272777818) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 1153029266276384782) (lf 141302345441489) (lf 141302345441489)) (lf 3326221)) (node (node (lf 999903581619536014) (lf 9298140896832749518900) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5973352521) (lf 1022421578950361108) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 7674584212968361459744) (lf 811083) (lf 811083)) (lf 3359055))) (node (node (node (lf 598033) (lf 837768495797583924) (lf 598033) (lf 598033)) (node (lf 12819161231) (lf 8265105217603160948794) (lf 12819161231) (lf 12819161231)) (node (lf 52232775721031) (lf 1022421580829409328) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 990900782423916606) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 131950455947340) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1144031961552699476) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295962) (lf 17181728988) (lf 138553499295962) (lf 138553499295962)) (lf 141304224653533)) (node (node (lf 12550627467) (lf 1080990363466727526) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 9372026978707803340900) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 7674566191972782178324) (lf 1859747) (lf 1859747)) (lf 3326231)) (node (node (lf 2886000675) (lf 8043618185729653817398) (lf 2886000675) (lf 2886000675)) (node (lf 6107537483) (lf 1022424877619511318) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 1153029267484344352) (lf 8389501029) (lf 8389501029)) (lf 3293529))) (node (node (node (lf 1646761) (lf 1135006071204577332) (lf 1646761) (lf 1646761)) (node (lf 16174686353) (lf 9371954898024021098554) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 124809335210040) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8191291225207982391364) (lf 2023543) (lf 2023543))) (node (node (lf 12147957909) (lf 126452897726548) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 1144040757645852756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 8191210129628363997196) (lf 15101321431) (lf 15101321431)) (lf 9445881521099734106334)) (node (node (lf 14832377997) (lf 8486322028001467220020) (lf 14832377997) (lf 14832377997)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 140752253517844) (lf 128108608413863) (lf 128108608413863)) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 963870381587464246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436399631) (lf 1022431474957811738) (lf 5436399631) (lf 5436399631)) (node (lf 16175194343) (lf 1153025969217847332) (lf 16175194343) (lf 16175194343)) (lf 3424613))))) (node (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1135007169977679926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879407054918) (lf 1044959918455324698) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2089199) (lf 7674674288259443916838) (lf 2089199) (lf 2089199))) (node (node (lf 2885787659) (lf 837769595174993974) (lf 2885787659) (lf 2885787659)) (node (lf 3557187603) (lf 8855473085556978401338) (lf 3557187603) (lf 3557187603)) (node (lf 8191327264458147414166) (lf 1022425979815510078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 1153049061109858372) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 139647037456468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8412697199984778100822) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 8191291194421656813580) (lf 17114587351) (lf 17114587351)) (lf 17249067261)) (node (node (lf 120957017735308) (lf 837768492375031860) (lf 120957017735308) (lf 120957017735308)) (node (lf 97926681115941660810297348) (lf 1044959917515800588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 1153012774138593302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 8486529194683838267446) (lf 7046832169) (lf 7046832169)) (node (lf 132506252353737) (lf 140752723378208) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314353) (lf 1153029268558086192) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1171595) (lf 102259682131975) (lf 1171595) (lf 1171595)) (node (lf 3825639445) (lf 1026938369496236108) (lf 3825639445) (lf 3825639445)) (node (lf 14564384921) (lf 140754334285892) (lf 14564384921) (lf 14564384921)) (node (lf 16577667257) (lf 1153049061915164752) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893717) (lf 1026940570734198874) (lf 5972893717) (lf 5972893717)) (node (lf 137451705688242) (lf 8412724223781565628506) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345490649) (lf 7305739393590442262542) (lf 141302345490649) (lf 141302345490649)) (lf 3383707)) (node (node (lf 12819062927) (lf 1008905279020630068) (lf 12819062927) (lf 12819062927)) (node (lf 8486466154191170060422) (lf 1022439170734014478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145189) (lf 8560036932408750424090) (lf 16175145189) (lf 16175145189)) (lf 3547567))) (node (node (node (lf 319495) (lf 3408255) (lf 319495) (lf 319495)) (node (lf 15906152589) (lf 1135009369000869946) (lf 15906152589) (lf 15906152589)) (node (lf 14698569875) (lf 1022421580158320678) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 990906279579484216) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1144016568994218042) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1144039658134208588) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 140751448006736) (lf 122610245066907) (lf 122610245066907)) (lf 1153055660596461752)) (node (node (lf 50031738707979) (lf 1144037459580928096) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 9371972933313251541088) (lf 12819325111) (lf 12819325111)) (node (lf 8302034753247350751392) (lf 990906276760911886) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178773)) (node (node (lf 1297089471455625232) (lf 9298167918430513791028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 124809334915092) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 7674638256163890004000) (lf 2056429) (lf 2056429)) (lf 3244369))) (node (node (node (lf 1384583) (lf 963869285364187188) (lf 1384583) (lf 1384583)) (node (lf 130854635749518) (lf 9371909862027747311674) (lf 130854635749518) (lf 130854635749518)) (node (lf 52232641372183) (lf 124809335144496) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 8560226103384309628990) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 117656670355540) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1144034160575987796) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 140753059471464) (lf 6510338135) (lf 6510338135)) (lf 1139548161054703836)) (node (node (lf 12550627467) (lf 1135039056553410672) (lf 12550627467) (lf 12550627467)) (node (lf 401441) (lf 9372081028500401651824) (lf 401441) (lf 401441)) (node (lf 107598678076771388835266596) (lf 1153018271562596372) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178785)) (node (node (lf 1017911383462019235) (lf 9297996782744185028662) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14698504331) (lf 124809334931478) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 1153035864554209312) (lf 1974509) (lf 1974509)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 15503515811) (lf 8486466144289054965814) (lf 15503515811) (lf 15503515811)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 1153030367398641702) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 100064618512438) (lf 10403029131) (lf 10403029131)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 124809335259198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 8191327255104513048646) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 1026938371710943318) (lf 14429659287) (lf 14429659287)) (node (lf 12416639145) (lf 8412724221582542372950) (lf 12416639145) (lf 12416639145)) (node (lf 53332690018337) (lf 8191020979543525720078) (lf 53332690018337) (lf 53332690018337)) (lf 17249067233)) (node (node (lf 10805797007) (lf 8412553066105004310580) (lf 10805797007) (lf 10805797007)) (node (lf 1026930679425286276) (lf 1022399588314824718) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243913) (lf 7674701301061115166742) (lf 62129454243913) (lf 62129454243913)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 8855473083357955145782) (lf 12416524455) (lf 12416524455)) (node (lf 131955422724240) (lf 1022418281489170468) (lf 131955422724240) (lf 131955422724240)) (node (lf 9445818464107210014896) (lf 1153040263674527792) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3288473615) (lf 963872583899070522) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 1144031961552699468) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1022439174492110918) (lf 1794139) (lf 1794139)) (node (lf 16443580633) (lf 140752388325470) (lf 16443580633) (lf 16443580633))) (node (node (lf 10268893333) (lf 1080983766396960858) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 8486529214475047567450) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 7674701296663068655630) (lf 141302345490593) (lf 141302345490593)) (lf 3260681)) (node (node (lf 14966513807) (lf 1144013269855010868) (lf 14966513807) (lf 14966513807)) (node (lf 4899528773) (lf 1022399588717477908) (lf 4899528773) (lf 4899528773)) (node (lf 16175145129) (lf 990906277566218266) (lf 16175145129) (lf 16175145129)) (lf 3293511))) (node (node (node (lf 1368199) (lf 3539327) (lf 1368199) (lf 1368199)) (node (lf 15839133836) (lf 1008908577555513402) (lf 15839133836) (lf 15839133836)) (node (lf 48933972254741) (lf 1022435873809694758) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 140752253812792) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 119855827861580) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 1135039055815114828) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 1022439175700070488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007675)) (node (node (lf 1270064576834265098) (lf 1080989263820882020) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1564855) (lf 9298240000213807661152) (lf 1564855) (lf 1564855)) (node (lf 9445746396616225063072) (lf 1153040261392826382) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3293461)) (node (node (lf 15100813465) (lf 9298194940028278063156) (lf 15100813465) (lf 15100813465)) (node (lf 15638012101) (lf 140754333892628) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 7674674284960909033504) (lf 1958091) (lf 1958091)) (lf 3490133))) (node (node (node (lf 1384581) (lf 1026919677798285319) (lf 1384581) (lf 1384581)) (node (lf 1369155862660448272) (lf 8855419042361449857082) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103367511432038389123694614) (lf 140749300523056) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852433461) (lf 999920076306759742) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 119852807913479) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1135030259721961556) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451415) (lf 8190993956846249820172) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902398014)) (node (node (lf 10805797005) (lf 1144052852743716988) (lf 10805797005) (lf 10805797005)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 990893083023835156) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178789)) (node (node (lf 88255274414891845003001860) (lf 981884780365316150) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12248998395249496195084) (lf 1022405086678351898) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 140752253616160) (lf 1957999) (lf 1957999)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 8412697182392592056374) (lf 2751782949) (lf 2751782949)) (node (lf 7583965257) (lf 1022425977802244128) (lf 7583965257) (lf 7583965257)) (node (lf 13577312604388730732592) (lf 140752253665318) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1206973497100812292) (lf 1026920779524898870) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 123151745450060) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 140754334236734) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783927) (lf 1153043563685855302) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 1080981567239487574) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 8486529212276024311894) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457315872) (lf 8191029986742780477454) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304224686305)) (node (node (lf 12819112087) (lf 963869282075770932) (lf 12819112087) (lf 12819112087)) (node (lf 6912925767) (lf 1022413881966198798) (lf 6912925767) (lf 6912925767)) (node (lf 13282160193960348811304) (lf 1153030366324899862) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473723))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 9372080996614564446262) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 1022431475628900388) (lf 1728595) (lf 1728595)) (node (lf 9445818463007429755056) (lf 1153049059767681072) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5435957261) (lf 1026922978682372154) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 1135026961187029068) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696388194831515674) (lf 1022435876628267088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17248886969)) (node (node (lf 10805780629) (lf 1144034161180262490) (lf 10805780629) (lf 10805780629)) (node (lf 1024053) (lf 8855473103149164445786) (lf 1024053) (lf 1024053)) (node (lf 141302345474257) (lf 7674728318260832927758) (lf 141302345474257) (lf 141302345474257)) (lf 3244301)) (node (node (lf 999887088542466190) (lf 9371909858729212428340) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5436416069) (lf 1022408384810631188) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 990910675612794906) (lf 909411) (lf 909411)) (lf 3440973))) (node (node (node (lf 598023) (lf 131950455947269) (lf 598023) (lf 598023)) (node (lf 12819243151) (lf 1135009369000935482) (lf 12819243151) (lf 12819243151)) (node (lf 12544308434414017740820) (lf 140752723427366) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 1153029269497610302) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 126452763508812) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1026938369496236116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 124809469722718) (lf 15101305051) (lf 15101305051)) (lf 2056379)) (node (node (lf 1532059) (lf 1144039658604183652) (lf 1532059) (lf 1532059)) (node (lf 516153) (lf 9298194966416557129828) (lf 516153) (lf 516153)) (node (lf 1876195) (lf 1153043559927758862) (lf 1876195) (lf 1876195)) (lf 3227927)) (node (node (lf 1335331) (lf 837769591349788726) (lf 1335331) (lf 1335331)) (node (lf 8560262142083443769540) (lf 1022408384944848918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 990896382364074016) (lf 7584194661) (lf 7584194661)) (lf 3211609))) (node (node (node (lf 1646737) (lf 1080962875541815348) (lf 1646737) (lf 1646737)) (node (lf 16174686377) (lf 8486511182484352008250) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1022425979412856888) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 7674737355146901635140) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840614172431630340) (lf 123154362794068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 1144039658134208596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 8191147079233580695564) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887647)) (node (node (lf 14832328845) (lf 819754093865517108) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 990906277163565076) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 12148088997) (lf 1080963973643862070) (lf 12148088997) (lf 12148088997)) (node (lf 12249124497688531337228) (lf 1022418280818081818) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 7674674287159932289060) (lf 8523735143) (lf 8523735143)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 9371927874227233570870) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 124809335013408) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 990893084902883376) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187981) (lf 1135007170581987382) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 138546787287116) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 124809335308356) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249001705) (lf 999920077514719312) (lf 17249001705) (lf 17249001705))) (node (node (lf 3825410071) (lf 1144031962022789206) (lf 3825410071) (lf 3825410071)) (node (lf 3959840811) (lf 9298194958719975735382) (lf 3959840811) (lf 3959840811)) (node (lf 123710025212113) (lf 7305658328797149446158) (lf 123710025212113) (lf 123710025212113)) (lf 3260675)) (node (node (lf 14966841505) (lf 1135006070465986612) (lf 14966841505) (lf 14966841505)) (node (lf 127008023060679) (lf 1022431474152505358) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145191) (lf 1153040261929697302) (lf 16175145191) (lf 16175145191)) (lf 3350935))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 1342104577679573002) (lf 1008908577555447866) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14698602707) (lf 140752723410980) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8560145035292481929272) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 1080966174210916410) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 1135030259721961548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610379350171) (lf 1130525566220091472) (lf 122610379350171) (lf 122610379350171)) (lf 1153056760913526968)) (node (node (lf 14563942553) (lf 1080987064797626464) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 9372026973210245202010) (lf 8523341883) (lf 8523341883)) (node (lf 123709622460577) (lf 7674737325460087685134) (lf 123709622460577) (lf 123709622460577)) (lf 3162383)) (node (node (lf 999903581216882830) (lf 9371927873127721943092) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7047094345) (lf 1022424877485293588) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 990882088712699936) (lf 614443) (lf 614443)) (lf 3408207))) (node (node (node (lf 598057) (lf 98965106819124) (lf 598057) (lf 598057)) (node (lf 104465417158798) (lf 8412679170193105797178) (lf 104465417158798) (lf 104465417158798)) (node (lf 65427317923927) (lf 1022424879364341808) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 1153030369009254462) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 138547391594572) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1008926169741606996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 17181925596) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 14698111115) (lf 1135033558995271782) (lf 14698111115) (lf 14698111115)) (node (lf 4228325409) (lf 9372081021903331885156) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 990879888884105236) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 3422904355) (lf 8264979114614571089974) (lf 3422904355) (lf 3422904355)) (node (lf 745547) (lf 1022425977131155478) (lf 745547) (lf 745547)) (node (lf 7315693645) (lf 1153030366995988512) (lf 7315693645) (lf 7315693645)) (lf 3342681))) (node (node (node (lf 7379454317793767374980) (lf 1144013269854748677) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 8486529196882861523002) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1044959920468590648) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 8560226106682844512324) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 131950455947348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1135039055815114836) (lf 1515577) (lf 1515577)) (node (lf 17114603743) (lf 1153025967607234572) (lf 17114603743) (lf 17114603743)) (lf 9445881521099734106302)) (node (node (lf 14832279693) (lf 8855256909476329340980) (lf 14832279693) (lf 14832279693)) (node (lf 46734412161093) (lf 1022431474018287628) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1153043560330412052) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 1368103) (lf 981884780365381686) (lf 1368103) (lf 1368103)) (node (lf 7449862225) (lf 1130517866014703642) (lf 7449862225) (lf 7449862225)) (node (lf 17114734831) (lf 1153035864822644772) (lf 17114734831) (lf 17114734831)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p31598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d636b8c7106660d9c45b88b518523ebe067807e9f5b3ea436b8fad066622dc45a8f9a9f5b3ea44a989551f35234e7d4864d0c8a1afc2d785ad19060d941b18c2918e218a44694fab813e093a7d4c64d0dae19147798fa90d82320c09f836518513ea62d383151f522a0c19889ca9f530c542d3898f866e0ccc4c74ef38c9a191435e81410d7d234e2e686331992234c066807f1de6012c7d3ccb507fa2eb27d2c735106a1d527d1c4e5160d3e8666f86d509b9249e494892700fd3e7e03081ed1f3b1dc43954393807e0e4a397c72f01ea205c3a64f11893e018478887da9f3709f403f48d3999200fc01c8ca717160fac4694f998096099a3b9c82f0ee53e5e062807e9f2b050403f4f9384ea3e4630082649f1f3b1c33385b50db53e3621f837707453df636a84cf099a173c7be4f8b9ee6174a7c4c15706553e1e36986930c061bfa7c2c6cf06861fd259bc519166e1f82378c6cd09ca1bc23e8c8310fa13e0e0a082390f4f034403f479b8f4e1e6a403c821100d3e060ac81b88de30cfc3784f7f8c2209a41304f7d8ca21c127bdc43d09c212c27bcc39719653dde41d87f08f7b21143de457b8aaa15ea7bac67f0bee1baa7b9c5d10cb613427b8c3970aed3dbe1e7807e865b1b5c1968ebb05320a6c7a4475f90661d7a7b6cf1100c11e4641787908f2b1fb43ca4f6b821a01fa1a5c5f30695204e2f986ea8b83204c2e04f698bfe1bf27b3c60104c13d1e34a86fc9e831b5c32f829905363d1c26947218e4220e2799c4150c251c9e36683dd0bc23cca1a5c6cd0fc61c9c7a043278dae0d2c30383270ca61c12393c7e10dd61c9c31c88370db53d9642287e09e831b3425a84b30b723d027b1c6cb0de13d862fd86f08e0717fc3814843966e1ef23fac6830ddd1f8e3648843108e1c9c39088370fc63d82391c7230fe93d8625a84b30b6a18ec36d4f258dae0a4c792446d892611b27afc6d705260d1c1944f5d8dae0d241974f5b8d3a045417e448d8fc21c9c40c8612890f123432884869eb31b2c36d8f190ddb1b2c33f85f70dd9203e393880f0b813d5e27e854c9eab179c7a9c27504951fa639187e89ea317847a7c4f10d963d3436d88370e4e1f844218ec09e9b13c41ef85fb0d9618e431d86eb086212c27a5c83b0fc53d261f38f4787ca00b27a2c6eb086310c43f14f43900a21227a0c63f0dd53cfe2ad855d00593cf621f850309a53cee34084f30dd53ce641f87b990421ee279bc611107220ec40d4f359d862062799c8470e421f8c4218727106e1b6c31d84b09e6317cc797c6cb0dd93b3e36b8ece9e5b155c2f58efc9e571a7408a82f69e333c644214f298cbe123a402c8311009204640885c08af70e5c2bd47d3900e20843e94f278b821f9c41088129e4b0d1c1934f23887211aa790c43f0d3a140c08a848e8dd71b2c3754f1f89620fcc78ec7e1108a1eca78dc7e11e33211441b4f178c0a084a78ac0db01fd3c4e3028ee89e23205c3974f0f86de0e92786c03d045607840fe4f0b85c60c5a162c037024e113c07c42bb8576192c1624f098e923c1e41a8768829f10fc266414d829e001c0a640e181c2037c3304f05851a0c9a75bc28b05ed35b634d8eb68547194c32f848485430a8c1508d6c9e0700ec09c807e9df315f41e48ef89e0319d415f438d8aae156c1c64eff845a08ac1254efd8dae174a77cc04f1df13bee027822f00fd3be6109802b074d3bde31284349deb18141314ef380a20f2403f4ef18c1a379a777c3171ddb19d41614eeb82f20b0a3b8c8350ee13ba6115804f03c2084a3d6c8330f593b8e36885e90cee1b82770c3d300fd3b3603984ac902b1eec2e0872310293afe34784a509093ae60b2816900592d8e21f86d509a60f941d24b559da2145259bc8450fdd10c63908846885710ac03b8430963b04540df4af988260f6c1f94ac99d72134a517c4130a311e9608a848882872d8c0a1883710721c9c39087bd0fc2210c3f88af915923afc27586cb07b63b1c59b81590bf6104c378851908160cec0e080a10375050e0a18b6116c61b2c76686db0bc22b220fcc28d0585050e33885ed0da22d8c27586cb0dce1e943f18721108e050c2d986f106760cfc5178a86828717b436886e10dce1e943f087270ff21ecc26c8b3715920f7457c8ee116aa155c771837d0ae215ac0fc86b70d6a16a40a1841307e5050e36585ed0da213ac37387a50fc61c8442387bf0fc21c9c3f784d9166e2b241ee8af912ba256c04a83eb049e145428c82730926070403f8b1d021e050c0ba85fb0de2102c19d80a103693b9e0dc8ee584ae06da771c41307d93b862a983810cd60fd42b38edf812a07a41284edd8da217b433886e09db7124c28a4ed98aae15aa76bc757105e1d0a76ac69d0cc128be3658a2f1d9f055c1944ebf89be3afc59b8ec18d9617ec1ef86eb0c7e12c275fc4df0d96140c58e86811d7d1e9636584d9166e13947608ece8e4b1c943d24ed3879a1af2768cec30fdd3b3e26c8b3715920f742584ecd8cce2be2765c4130a293b2636587e10fc61c9c3908837108e1b6c2d986ea902320ec4084ec78d9a10ec2584ec586de0f0c339838e9d8721144214ec188762be2517c293145e1a0c75fc5fb0dd53af6391884c9d77134432f832c9d731114223802c9d6f156430282110b113ad634b87049d67139c1ed8397080d) (ReplayFast.packedGroup 6 0x1e0411f40618e620182394c72b00c11c7e394806080231c7c008471d8e3a004280dc3810bbe19ac1fa809504a207a42b34f618d963d82192c6cf06491b6e36486da8de71b2c37944b58d9a12d225cc6cd097112c636684b089671b3425944b78d9a12da2b2c5530ac9159e2a985669fcf1b4c7f34bcf8da62f3a08cc6d102313e360288f8c9f131b5c7c447038da61c0a7b4c6d31ed13d1e3698f469e2f013c78b4f1580763c5279dc5fb1e753cf636a8f3c829f1b540a74f058dae3c1277cc2311df1084e0278212874f01441d343ab80a20eaa1d2c05107490e8e02883a2875301441d447018da61c0237fc6d30dfd1bf636986fc8e0b1b4c3824eb58da63ad2267c6d5099d133636a84cc89a71b5426944cb8daa132a268c6d509a11b8e36886e283cf15740f3437b8ab60dea2c4c5590b11045e026811681ff00ec07f456d8aae15b22b7c5570add161e2ac85868b0b15642c245838ab2160a0fec03d03f90e2e01f838a872300fc1c8438f807e0e3a194c6d706510cae36b832a8ae3155c2b846e78da21b9a372c6d10dc91b8636886e08dbf1b4436f50078d92401a6bac03d1ae921762f1885ca033179c6724f738daa3dca1c6c03f07193b1601f8ec4a02f01840798fd70e5540561d3855b06ee1982809c66101da403a808c441088600b27cec127006e3e72807c5d101263cfa010c37907d2008422445798bee15e275ec6cb0bf6102c37987c59d7a1f12806c0c50196098c774824ca017191c32786bc971715641088b8a9fe719cc2ab856d0d7e08d47f950098ce6169c35e50078d9a1b2c5a04ff79fee40160288486a0070f6c209840aa003394c1b48df09fff19fc3408b1e9ffb13f43d24ff186223fc27fdc4eb09e62c4a2b5c6731da615aa363c4eb0d8d3fe634784890c921b026edc10f094e3fe26dfcddb0ac236fa7fbc68f090e3fdc2444ff98d1e121c24483c51fef0ddc1d246c789e22caa362c6c50c861b1a7e8c4a91fa13fd609a81330d813fce35e86bf02820c5a7f8c30f00fd3fbe34885af061e1afa6bac067003a07f2687cd791a1e0ff46ba4fed809a013c17e410d8d220c4408682f69eef3b0c3fc48399eee20e27f5c64908e21b027f4c55917153f9e3458bce9fcb0d0419f88869fc70f7c7634fe1872e32ba7efc03b007a3f6e33a81f89717167c3468b8a9fa7167c2fe862e9f6310f427784b28f8720843e14fa189de1baa7cec44f1fb50a7614e8660990719d46414ce5807200f466ac275049932d6140830105a9320e01d803d0516320a653c43708ad320e18682c09883085c62a432f84ae0cba614c0611fa6026a5e7c5ff0dfd2e2e2fe85848fc31f8442287ef0a29235e78e83ec916b1a3c25086bc90bb155c33985a70ad5046645a8119007a00e442e8b8b007200fc3ec88de90bb046401c803f116a167c42e86d30dae17743328bcf17da1f6446b88a5067e3d625f6c33311892f3e08c8039007a22d45c5c62904991ffe41087fe8fb3332465383eb17151f1e2fb85768e5b20bc39680608e9301847ce81ea884b1ff4418883c823319143268fb1116a16bc2e681190c663e847f0859f0c12332461480bb19ca1b0466a83bd0256144c21283a9190632d4061804900fe3c0c0998bcf1fbe2fb2212ccc919aa0ef432b864d08b612743ec87d7105e20d43e38749084a3104641848b01863c3e099807e98833c3c65383eb1716337c120817f18822f3c15582c499cb33247f184a700fe030c5d68c83080211cc6724fe399921b5436983a9190632d406183fb00fe339425585089f6b3ed424e4fe198b2234c3604fdf81aa118c24e81051fbb1f543a9c8330ea53f46255807e9f4f201c3f348d3827a234a7d0c04b00a2320a413c83b104e1902641cfa71991046642e88b51f623e84326864519061b04314859f0b5e157c6388cd51fa201fc7818119062a04f40998311179e30a45f6803301aa02e40228fdd04263c340158c41071e087c65383b9089e1cbe39780609fbb011463880b90b9a098c13081b319ca11842878fcf1f67071c7d987569fb73f5407a8fd98fae3f5e41a87489f4310a47d04fd58772127a7e9cef30e55320e31486bb1faa033c6418fd318e13f5635d86290b5e320c6388fd100fe04fc7e9c36918513f462e68fc29f9f03540824fc98da63f247e6c4e309e213b458a4fc98daa1b4c7e48b2d1f9713cc5824fc98daa1b4c2758fc789ce2c32783cb53165613bc58947359e0e1cd27e2c42900fd3f0e025804f04c53f0619e8a369f7f19fc3438a369f7b0b5c424878b90621e2a7ddc4dd03153ee63368829906220a43204fb78ece1cfe419873e9f6b1f647d9c82f0ed53ea619f834113cd1f4e342846b0fa615da779c8350e6933a627884f31615316609f88d3819a01fa45ac85d1f62195432685cd0c8a18bc31686bf1de608e406888d318b201fc77d80510b0a22d44af48d391a6316601e803f19d231042b08ca691a70344322864d0d7e08e4779807f1df6173432a864d0b0a014436b88b5066622ea45acce918b215d465a485d9f62195432685cd0c8a3ea445a85a70c5e18b42b586bf0ada08e4068803f00fe234c36b8337066607ec42e48d38dae230c19881fb10f922d67d885cd11a622d411c85af0c5d3ec632685cd0c8a16b43168fad87a21af245acfa90b9a3eb431988b512a6255403f80cb049d)) (q (ReplayFast.packedGroup 6 0x450679a860ea27f199c36d4b4982862d2289ec5af19ca01fa89dc1172273039c0728660a26f18141305135889e035407b5133851e0a5418b513185323d721c1c3af06da03d47cf8382a25f15d4102512d8ea6040a895c0b30062011406a872ea2530ad407f51278cf615c23d8c7b10eb91e0e301870484df01843c1826ea24b144c756458f843a011c01a81d90b1e08143bc876f0e3e16440f6479f87061cf63cf873ca09b0f4c1e8807d00f64132891c0d10869448603e80790959447e081800b040544760ac84cca2370f241d45119823e30a27cfc79f0ea1163e01a858f0b1a3e7a88bc07d00ea10ca88ac23304a13cde2ec8f36a2270ed43965111851643a2794c69d022a3ca47ad510f8d3618141088584a21b1724125510b8bda0bee33c86e685e70bec32982f2a213049c06a8463020d23b627888eca20f007c1c540e981d21982882c1e303f9440e29884aca20303cc87fc007012d0ba6339856c85bf0ba416f8660a1fb1dcc39b8096a1f715a41c750f981ae03d287bc75521eb3f5c07a50f381aa03d43a38753103d1dde3bb874ea1e33bcc3a050c581e6431408250ef81b2052c08287570ec543b632e864f05f143ae11981fc9e6f3cdc36d50e98d220bd27b7c03f1edd439e2b48392963f29841998b1ea1cb10f421c8ae4a1c713a42778b26a1c303640814d63806600dc01a8d62a1bf32ac627857519a143763bb80608b3301843ce8598a1b7404424450d981da00b2759c3c31d65435e0ec81eaa1ab0aac61b8c39181630cc2898f9ca1a72f2c868c2ab18793e8e58d8fa3161d433e3328f58a19b3d8c865ced10a31432621c8454a18f03cc862cfd70ea9430e1348095049d4306140908aa17f104c55550bd84463db285dc5df212d42e62a9866b10510fd61ee83f4a16f048485acf6d0fb6126a84ec691213942ce10882fca16318fc2dc84b0a15f0c0414082d6a15b0c3485150ab909a21047b186ef0b6618e436d50a988262912853c5ed0dc142961498660a0cb1244832509d8cea4272851c28b1e0142863398570a13f19e4370509d861a1b0284dc28b061a0af284cc67b0cc112ce21d84b2a12f0e042b3509583f60b0a4cec413133940d633d9034a1271b6c78c86ee8b7b16f42585091811a00b2847c28d1eb942360fd856ca11715543438828a1131cb43a1508781fa01fa236c43908d92b6621e843b15b1421614682bea10707ec840c5eb0ae141fe3338ffd1e36376a196c161065941f62f686e68a2f1a0424986ef1da2145a83dc28d0cc141e63f4884d0ddd41de42387210db541d62ee86650db541ce0f9824aa0e310ec833506f827a01fa830c68d20c141a63338681092641a428b506d86e60e2a764cec9096216d42dc86db1e321baa835c66f1051419e333883b1d9212c44239066a0d31fc43f787211d861b6c2d986eaa0cf16e437550658b161af2831c58b072a160a830c59d20b9417e3f484b2a0bb18142c1505b86de0e8a7e7cffd08263f3c42050598bbe124c335843920af0e0422883ed20ab1ee43e6505389b61b7a6efcde71bbe0ff468d505182720c5a827cf4b0961413635e8675062d412e3338ffca09317a433b86dea08f0f1c1e486bc8ad716a42b55045904e211a816c5e92059410e1c09036a08308f42d8503f84720c5a81ec06120771dfc101503988d61f443f25001a00238d275dc5df1d7540de78f8ddaa06b07ec15e5033908e3d2c6ed483b9e961c8441d50318702124c21c866b08a140be3a9871ea05b19dc76c502b89b61b8a814c5c90dbd409e303868b0df940961ee880aa047181c7a3502188263a2a80fc563203b1144806c7cf10013ff62f086da9057104c4154fb18bc23ec478d86da9fd71f0c3f34fcf8e4614527d8c43d1f1f0f742584f8b8ce21afa7bdc23b0b613dc61ef84b09e3f1144785c7cb0fc93b0627a843f09953aee1c085628f831f043e8846a9d670dbc1d34ddb87ba3b1a614c03118512d8e36a8f8a95931b3478f48d384e64032422c0651bb51f4e2aa87d290771b247c748358daa2b222b5c5570ad520ce3428f70906301445b1482f8dae3aea416c4f11d8120ae2fc8eb28af315542bc48258d3a3ff2410c6511fd50cbe36b832e903f01147e747c78aaa1f1a40bc23911a520363658fb090171b347bd480382663c2a3fac6cb0fe9158e2a9856281e700cc07945778aaa15da0f6c03503d907be01a81ee83d700d40f54385806e0e121c1c03707050e1e01b8386812f00c404b40998062026204dc0310135041e0228106820b0114082410b808a042a084c0450211040e022810281ef00cc07b40a38086028a102c0470409081e02382068407011c101420b808e082a07cc03301f107c601a81f08413011c10440f5806603d21ccc04907311bbe36586ee8f6b20ec3da47fb90761fea398c8450e611ff642288028023205c00847a9902e1ea23bac8170ee91ce640b87388e8b205c3a247f7905e202a3bec82f0ef91d5e41787568e9720bc3a547cf8fee1f3a3ddc7f70f75170641085c08fdb208440f478790621e1a3e5c8310f951eae41887fc8f3f1e7c3d547df8f3e1f7a3d8c79f0f6108fe3f6823e8f3b1fb440647858fda1e723c1c7ed0f091dfe3f6877e8eef1fb43bb471d906a1c723b0c8350ec11de641987788c8320b4320478190561902398c8250c8108fe3c1823e8e57) (ReplayFast.packedGroup 6 0x1f9a905c365177547ce0768f3ea3df47bc65183b7198131068f98c411879482615590d6a40f04ac0918bc4a40b0d9c5dc5203a402196c32e85570ab21574323804f1dfe084c7868f3f057e0b9c07645818b022522900c03d007209428ffc0b323fb021404b50eb8aae157487551fb817a02bc5cf51f9833a099a8fbc2ab135147d615382a51769466629b9198a3e7088c10e8c2aa1bb43740f851f1806e00d461951ef877e0eec64d51ed83b21d228f5c3eb185147968f28728a3d302cc05d8b7ea3cf1cb4394873722033f5c88051e59fae03e28f1c033006e2efa80bc033202d308e60c8c1707f6308a8e1c2b51fc1464e02885590ab614dc1e283a723320944127803d046a03448c991c300fd47860238043172909be306826ea3bf477c634821918a9477e113821d188546be1e391aea3bb476c60d8c230a1a30628edd1db196e143c65e51db8a26144466751d9978a144c5e151d78c5241028eacbc108c62eba8e9c0d71f39474665c860d18cd473e5de844f190947360558f6ca39702cc04280970e6b1cd40e34fe18aae15747f051c98ac230528e3c11d02091ea63d48758a38b01240228bdea38704cc8e0c64f0cb615642ad83a5091546fe327865d0ab21574109835105ed46f660f91bb9972144c66551b98b7e12da8dbc5570aba08dc0fe501f8bbe0e0480f51b5883e0e0464d51b3994a113c66951b1982a113c60d4be98aae15648208f7b17d146be2ac855b08e60e9a8d6cef3012d46ae6698cc50a26309a42ac03b10a946a6327865d069e0bda8d3cc3d17960aa463f51a58aae156457b8b010b1a2bf28d1c5570ab201a403385b0a343065417b519f985e158463a519d8aae156449e893b0b1a25028ccc0cb0869464e0a0807f047208d4126508d819610b2823c5ad0c593eb6327864707a63eb20b4c64f0c8e411a0b2c16902ca3cfa2c0c64f0cb615640268051127a123c2c0890c9fc308d40fe4fcb8dd23f347e54ef99822302c1548bb297d3309c640836918d92eb66578ccf08c62fa247cc2750c5d218e11e831690ab03740478f3e8d5f155c2ac807b00f216c22c0c4f31fc1120e3038eb488ff0f4c314912286ef19dc37342eb8cf6423207bc4ef09ca2972072ca5b09d229a2002c045000a346202bc5eb1db1015609a8477022d00160728675008e348c00282e71a5a03940248d451e2a344402a8d4f1d8a19cc3578d3d1e1a0bac6ac40559e2a34440238d23000a0b9c69680e500ae113c02a8d3c80af011c6918863055234743398f0c80ab03940248ec51a89001607280491a8a00147628d3c800b16046888483009235141bb84771a9e11fc6ab845b01ca011c691844f10aa01544318057000a157c7868d1d0ac20aa46ac86b11a59015e026850f0a1a346c6a58131019e01fc77d822b1a5a0aa468e4055889e355c22d800100aa015c14f80f70ea21f7c24c850b0a1e143468d8d4b10df033c216458181ca15fe33a8f148afb0dbc1c74483809235141bb84771a9e11fc6ab845b01ca011c691839f07920f141e18ee91ab2352c69e8d1d0a1a1584002844f1a22354c78a817b0cf6153449c4005800a015402b8499070e1ea43ed437781ca011c69180491a8a3be46ac83771a9e15f403d807d022e009c06d8483042515f61bb8d4f009235140238d231df235642be919d022d15f607280491a8a00a401380db074e120e68880491a8a011c691857f0c8619d47628673232634f468e844f0ac223e21bbc0491a8a011c6918ef91ab2039409a811701b619d476286b30ce6344469e8d2d1e1a0bae68e82a90ac221ba072c0471a4601246a28bad1756039409a8477078e0bac08b8029227216041d342eb809a0bc417582e70d7e15f480a40e58906346c0238d23009235141bb9195008e348c0248d45175a2eac8cc8029004e0394109847d00fa0e9a8ccc131008e348c0248d45175a2eac08b847d032e07946998213045a08bc692835d1a590dde0238d23009235145d68bab05e20bac330847d06ee0eac02382111a45120e0248d45175a2eac8cf847d233201246a28047232a348a23ec47d090619828cfc0471a46467c0248d4505d607948ca8212a33f08b41178d2506d234b28cdc7691fae03ca8ccc0471a4601246a2919b1df246648cec1330d89466e17882e70d81466608b8ef9004e1b148cbc22f042546562be85810d793c560978f14a32707f478682370b090a6614c8ecea3231a8c3568660837f013402581be9e83197c7a0518f828a463621e84b8a3170e048b25067887613c483351898d063cba8c3c02703f946162fe859f0c59460e3a28764a3031a0421e8ec88c6f10f48bf46358c6e170c31a48338aaa20ca8bfc6db1e363dc28bec7e11ee13d0626983e71e8145ee21f84849f431a047d051798bd6093a8bbc3db080d45d62c5860ea2e705ac19450a58dae42928b8c4f5029d45be1a08f2ea2db1a642c1516b8b3617f43165169a0da0e2c1b78484a2cf1ffc3f351658ac60fb48b1c7bb10013b4e1c983cf1da5458627b86fca2bf0f3c1c9515d872e3cec279884b0f86101a8adc42b1d414566369869722af0a2c33051558be6176c20f860ea2a7162c1348610a2a3194c15e514f83f617ac12547fb8ff6206a8a6c29101f60afa8a5c6510d854526348830d1d6d451e79a86eaa28b15d47585143827612b2846c5eb2119))) (q (q (ReplayFast.packedGroup 6 0x474022872924933bcc8ff52478d4e1acc07047358e6a0262922cf6d0fb61272921cf6d24831db40e3523f8c1210aa89cc6ab0d4244e291ec3cd071548ee08391098f620e623d4c44f06da44243d48386a1eb126c87a87d6a337466c0e35239879e0e2a91bc17f049d48d602b81fca467020c051509985164262918c36f07860e2a917c3cd095948b605b83eb013148ae0428098a45304747d98104a42b08f403f50f7823643dc90a522585ce48761178316a437169c2f1862e9fcf1c347f35211878e0e8a172c2e505b61982905c6970e01444e0249112a40b005400d807e8027004c00c807e856f0adc1578660a2033bcc880486f87a221ba77bc3d30a6e3bda901c2af03f90ae607f82b10572198287cc12321f111d61e8813508ea12b287dc3cf21f51cbe019872e818f00e4063807ea3eb0f448f9c53d086947961b98390a3b7096c2e951b588c604128cec0d7055203ca103c77f040d466608e80d91f66040a7ecc0f51fb21262766c0771d99464e10b81d903dd43ce08d90f29e13071c78480f4a0b70f0c82d4ee181a23b828bec3d3085d435604480a2a02f118c5f54eff9dfe094c17b8212985f2dfc2898b8098030d941b38c5a975f0d941ad8c728f43024479f45819802144c5fe4551861a3f82162c2c50bda191c37087070e261c5490086e70aae156c26c83910f42154412890eb0b0205d415a80fb175d301e026804f21d92ebe0e085d1175e124435a8bf11e7e01a4026804b00c610d40db84df180e46749084c078aae156c1c88559180e23ec47e88ff083216346604c078aae405c6178c071251405e46e892f0826310e21d917c985f46d44678c07887610648be4bf1814e024a5d7c64f0c8e1b0c8d1900f014e3cfa2c0c1c10cba191c0c082bf0d7225d42c0897982a621922c0c64f0cb601a40288063086a122c28491db0b0125d602680e310cb055479f45518aae156c1c887a12402196c32e864702ee02740bf82411eba0b0c5d788651e7e03b42a882390266301a432c5570ab60e44034886510e221e4435885f233246d22a8d20b0246155c2ad8391009a3cfc06980f30e9a1dd4621855106ca2fc461745518c8e197416185510aae15647bd86b507a625d44bc898d138227244e189a713721b3c1a182890dda1a0c335843b208925e61b2897798f2144c63d49758aae156c1c8897b12ee25fc4ba91b512f1310e02681111e7d2fc663f919f044607c25d7c2412402196c32e85590aba2f0c11c86b7175e013c10982e723e52f0e8fa8c2f05562eea5d7cbaf048247d48f1920118822fc45e58bbf176e2eec5da8561008e076435c81ed240e1dbc3b887790e5244bc05d8bc123262f0a5f8c6470cba0b0c327865b17e24664034807b00fa0f4479f86c301da301e088831697e347d40e082ab17e230bc06b86b921a91e86900864f0cb619742ab855d0c8e093c1258177013a05fc90187a11fc246dc0fe8d750d8601f403c8f3f095a044c0764bb1815a2e7a3d0c65d0c8e0a7c15f86b70d72477c9038baf240a1e8462f8bfb189202e406b8047202d2ebe1d6919923dd1e8690391e3240a1e846008bf317ea113c02380b923c91e8606b83671886319402391d3038a405a162c5ed0c8e1b9c90e817d049e48742f686470dce1b8438a8713244a0a7c38392010cba15640b8817d02f6094415f90ad0d6e1ae477482ff0aae156c1c8826924520b145c38c0717963344042921b01ae0ee4093844f0e8e1d447ce875f0fbe052c0a4849b063a1384649819f19c10b161628bb116de3004093844f01f21d3439c921f08562ff2162c3bb0aae156c1c891e324560b145b58bc5176e011c10e922d0e7e1e8404b80a30e6e2e34396819502422eba3d0c0b70f4148b6399921f0f4310ac5e142c581ae1e843a38733058a03cc5c08059012d48ae32d865d010202240428b69009606548f947a18ebe1cfc06b814b02920c743d08c8d1702066c5d180ab01451e8606b83bb024e113c1628f9d234a1d4427287df09360dac34087a11d861bba914d1e316f62fec5df8ca3193a312406b8085024e0f04023821d01e61d1c3a6875f1eda0524055831d244f2e6c0cd8c84a44b05f4911c25121d6093a910cbb3024e306a90ec5ed0c8e1b84389871524021b9c2ab855b0db20e4460a803724421cdc39d8ef30f0a48740ba817f17de09441278b7121d60a7c15a80fb0672304418e8c1304a63034023821b24461ad461283bb244a1ca408f8bd3009a095c80752258156095c5c85223982200dc32785570ab2191c60d86c3077204b47bd872d07a602dc60c521da4421cdc3a585570ab60e4432e8647176648740bb8251049e43ac14f82bf0d72306c8d8812701f148862ab855b07223054912921d02ee488a90ecbb30aae156c1c88c150cba191c5f7818101ae02749108c0b05860aac9138c110d6e1ae461291b12439489e15585590aba049411080f30e9a1d3c3ba879524120c2460682c71dfe084a910c2412406303c6068047043248847f08363182148865d98bef01ae155c2ad8391182a1974323829f057e1adc35c8c2518360eec0939017017a4882912c17f24472dc490f92218856306290fc3eb016e026a90ec5611351486e6518bcb058a334290cc2a7024a03ca90bc11b242b035408152138c9e19740cd819505f948461b28c7ea41f095c5cd520d8fda) (ReplayFast.packedGroup 6 0xe0423e82ff229a4c2c94e85270bea1054309881d0f563aec2b3858b03d24544361447d92e625bc263827104e63f4423e8b251d8245c651b92af25553b06367828925ed11f636a86750d1e10fc8b884f51d8212240af92a3090a1744938847ca5ef19ac2a9897312de10e497b44c7870219ac2639306a6170f9c1f29271005a07cc15e509b8cea426a843c6a3057141564b9896f053e41545af85ab85d607ec8a786b70b5216ac1399087057541561ee843b0bb625b44b8866b0702415470d87e70fca1ffc3dc87cb1d760fd41f6845708a2164c2c88423024e479a96bd2d50e1e4c14285826925ae14ec26b84db16822b4c1b18359229e2d7c9858a37061a0d3c6e6530b8702154c2ed83dd12da25c43678289096e17d420a92650f660c8c40752d78e2a1c3c13492d5260a25bc4b98ad30bb6453c5af866b07024b5c5a093070b860d8c263833b067a098451b9309841a4aaa983c5db049e092c04a81e90ace10541ed88010f760fc2263c6d5229e2d7c335867512e625bc2e285c91d822c9421c93070d220c34145929d057a19842978247098e061a983d14f16be154c4b9896f0d9e28dc14492f78d124bdc39e52d7a0aa386c96b87e704921ee404a83f4a0ab10ec0a281cd030e061404a80ef07ea415422b53058e2a2a42859c34f216511560778454a6070d3c795530186be37227b5c1bb037202947b552ff869e4bd28b1d16307e94bf622886418f9e190297dc15909f2133297cc43f0cc14bde0ff92a125554bd627e92f3822a06e214bc2970059161e34d8586a5db17d497652f186fa03bc22b52efa01a115a976c4150c1d4bae3fd860ea5d31a1441452e78b160baa950c28f2541158e06e80fe896f0e042eb866b0aa610ec1ee84b70fce1f943ff87b90f9620a42b183ed08a2115c3448593077e108c0939244a5cb02740c34f2787ba3c9a1b9c37325c54b362ab85eb21064b349715239807a00e4124431f863e20a275ac60706a30d4475a456da24e48e42b65099a1060bac84c837324714b8e841923905d54b862ed85d71589425633d909499f7391c1f58cfa9e4f3c9c70d52df82e60ad41244f338bea3cca96ecf411eb94b6e266865f1eb94b560ab92d4a5af07a40fd92d6a5b31fb430952d796be4b3e3358381259e386e21d8e1aa5ab0d2419552d38d1e122280dc7ff0f72406a70dc3dd096d373670d83671b994b4639887f8a59f459c2b352cd86e2174a965c59d25931a342c241f583ea00b2963c37107154b1609d80fea58701441d0802ca583173c26952bf8b1a2d9295ec7fd103144de1089136a1671a6c85952bb809a012c0de52b986f211221bbc4db06ed3e660278f98a56f1b3421d8826a56b0d048c4504f9f4210f4277904f108d4ace2f38632a2a3190c8a852af851607cc9575023a0460cfc19e8a08a04729641a089d889f713ec81152b18c0209d42f3862f0496162c0f492aca55f08340f352ad8bba19942b24f498cbe0a447a484d2a55713e4954c4d725494a9e08081b6a54b4a8c75c84cd099e111c1f3802ca54711141f284caa54307cc0f3529f82ae423a94ed29d0cbe132a94ec4cf0996192422282bd03e63ae294dc70f0d161bfa7bfc605221e08442c58f7ea533179c2e952979ada443c94ac3c907454a4e26b832ca523177c2eb8a9ca51f0564269528d8d8a14fc31a4fc5884e3f1289ec5ad227941de2ec9076a1eb049c87a42b982720ae2784c1231e11145e2748516a02b014480a4ac987ba2b2293ec3c124f948a606c92288f530ecc3d440f7823a071a072c0f701c944ae08e912aa2bb17ec8ae5037887640da821c66b208546262f9918888e304d42384faf809a3eba8cec125233942662ab9098a36b04848da5209842e482289ac121226944be10e912e88f304d423c4569846e15a2901c235240511d6292847490df14fc43750d7842e435a911c5c5244544a609c9128a2230c3488848338bf220ca8b5c5e322d515e633f8578903f046c40f47c78cfe1f1a002c043000915f61e1857c871b0f341c647838d261e0a841c67b210504662e38118a0ef41dc8c45271852249c2944d28915da176c54b5289a5064a227ecc1271fb14a2e13a824ea5132bbc2f08a96a4d71a2c93552878396072403f5285a462160a941c7131db94a0627884b49f2b1a6c2c4478984723e5223cc479022d1cf6413878905a911c61738471022d0ea61e283a8870b1a642c341ed843a15840ec81ec81371a342c1405f80be016c04d873d070949fe2508486a1cf0f3c87345698ad207f293ec229025a1cb293dc5e70c6149e62e1824aa4ef1a3c2475275827604fc0c54ee184763b82939c0cf086949c6147802ca4df0314216526d8bc20f741f64faf82623eba935c70d1ed141ee36b907aa4d3181c1aa86fea4cf3d7477e815d02b7056c79f526587b60fb2931c6490ca21b02410c4870d1e20842424cfd8ab6156432d864f090a33de1e283a499df33f4677825719ed49862aa85f1101d497e2ce910ea4bb19c437143778bd20dda92dc83f0ffe159a747c6430ca60afa6a6cd4d1d360ff474752598bfa160a92bc14b0ebe1d1a87bc0d521ed49560c8819f099d03ae3a887df093d03a607580e88133020c0558098a07740ec3ad525383b2080a928c037076e3db200ac01b002a04ec1e8807ea49f0f1c03f524d8a26071a925c0310176)) (q (ReplayFast.packedGroup 6 0x4e3e1e0872ca71b180413a82608f331e6c42787990fd210f427786f30b7212e29c5c60104c54e262728f8e9d9713ac765538789d64e1620c8514a70717ec27886f2a0531334267864920514e062fd84f30de54dfe2e485cf0c5d1a6634c86050b09090e12185d2a6fb0ad40c5537b846e3f129bcc5a10d3217f42c1c39f0b054bf62a9838125f94dae26b814ea68b055405381baa647054c08981b888ab11540c3840f26d504be09781168cf74d1499141f58cf607d28b6c60522d94da69b486dea6e3006c9b8537787a642329bac17f04914dce2ec86daa6e3019407f536f809a012c0da536d9db248c482e536b812a0fca9b4c64909952c1621d843916094d9e1ed860f20c6101a9b2cffd1e323cea9b1c3d308594d862f99076a37346e4192535f864617027d0c4311f4116f636686eb109216f4423535d90521f94258535b8142099a9acc5e31db109362f3824c82bf057c1f384d2a6af179c12753558506466a9a9c0fd05754d462eb85c087af0e441eb534f957e10545a75343a686266a9a6c1611eb90a5e34e843f022a140c2444295852a0a5a0a7c159029d4d2e05681c6a6930f941f3920100594d1e26c910aa68b173c9a05343882a27120a7c503029d07d62b681f4a68310fc28084d2a67f0404244533da0661bba99dc8411ff94a162fe92849e8b3d146ed43478bd60d1a58ec34f16394a162cd92851db14bbe2ef92ef212d4cae3f48dda931b4cac4c6833714f54ce66be8eab089e3a0a99bc431266b13c47f145bd90523d2c2de533389de41c2406c4ef20f22032998c34f1d6d4cbe2188f70a65b4adc423532b86660cc44e352998c024a62994c3c9090d4c9e244848708820e92992c50506a11c062838700a64714047a34bcf8d2e0d4c5e75173869a45ca990c5e115754b6620c85f525b1454606a811b22a140be8178104a63f0d4c795531da612297298dc28b01fa0c2c15f53198c06160a98bc5ed058a174a1c9c3cd0725205640a9264a62b1fb43f945718826138c3f08dda8adb00fc01e857083eb07d42b65313869a3c12988c1c103014c3e1a68f88a61b138c7f153098d2a141c983c60706aa1c12979c81d0c25410e21d904283bf1c640ef482f89ae13e426686510cbe0734417834f037e4c2417a52f1851640d2949c1e10499449e09c80fe868f07ec89392f12129059e2cd82ea82b7193c14983471ebe059c7f6815a88fb02e4113924283bf11f40ef870f25264bca982cf49260317443305293a6021c3c0ef9292a48b0f04922529392d225ac949530183be1c3c568847d03be1c3c980833713a54c060ef870f08fa199c59f85e10db620dc7b28e1b028a423c979c333151d3d261478f4883bf11f419981dea4c349c433051cf8256472a8cdc6670d923b0621c8ec0a29704040ff82fc994f1a4433a830d0d8523167118e1e905f00e401d818283f312ac250811683bf1c3c0fc81df08fa137c2ec882f09f229ca417c6670db620dc7b28ddb149116ae324914a83f307e40ef852f0a421c3c2d58161105e44c40c38f5d07ce0f9401c829b11ca00b22d5c1f903be137c3878ab908fa199c2ec86db106e3d942598145211e0cdc4d041f983be137c23e86670bb21b6c41b8f651bb614bc290847d0e1e07e40b0908f1eba061414d803b01fe019494941f98cce176436d883f0ffe07e2146c159099d077e387828d14921c3c0ef828d14e61b5446388c508fa199c2ec86db107a1f2c26b92a30b564a923fbc38124c916ae2ae80270046231c4628667066e264c33a927125c607cc54282bd05860e0435180ef194e0ae2146d19b051a077c3878ab8851b077c23e86670bb21b6c41f87ff0e1e466c0fcc1f9066e26fa0fcc935126e19d41468f050b56423c59a8ebb0b1a425c2c58b3b03d21a343028585057a07e412992de83bf1c3c3fb8a490e1e1fdc23e86670bb21b6c41b8f6503be473c0a28ddb09da299c0e6834f25e5473e70d8a488fef3c940ef473ba39e323211fc3b92489077e0ef847d0e1e0cdc52481571eba0a344d041df88fa199c2ec86db107e1c3c0ef84150fda17642fa861283bf0cdc33385d90db620dc7b28e1b028a0f7421d883f0fda1ee4364826b04da105493683f307020dfc8fe808526021cdc39d87f703be16542fa860e83bf20dc41e9261047e3d740ef828d2116260a980c8c5118e264c2d58a84a5ef192c32986c288ab151c0c2849108a94ba694f89bea5cf013c0288588a5b70f741f952d782c2423a711d3011c454af620a89d6a55f181c382519b89ae058496d5171806e00c41fb4fb79f6e071a39ac08501661cd26ebc35d06d2375a8a8d0c70205415606b80f2a01b035c091919a92db4b9c520447d8e321c3c23e896c9e4f20cc95e86109d831554974496d8e2a2d9a23ec71508fa4b543879305101f0cc44ea429d805200ac14e460b881e0fb225bc41524c911f6387847d0a76135c26d8b410e1e2b4c2ed843b12e625bc96a93050b562d7c1c084b70cd642b484d80ef03d2115c8068566896f2b4c5af896d12e21b3c2858a37051212dc19185f50bb60f7421d85530cd60e042638f27101e1f340a287b308ae0fd40778095030111f638a847c898f0e04335855307ba176c3ff87b90b823aec30583ec88fb1c3c569897312de4b5c96a930520aa2d042d58b5f08fa0cf48b8447d8bb619d44b9896f0cd6) (ReplayFast.packedGroup 6 0x504e1e2842ea82313cc757540f87be4f347f5840ca81b1bb47a18578a6830f141d3457b8d0a15ea930c6750daa17441f39260a6031b5498084d2a60b19d436a843f0a021a549829340a81719fc37941f5888a111c2e481f4a0d710ec8355351822a42ca77bc55326a10fde0658ef687df0fdc2da83eea813027c1244425a096109485d5189868646221bac5890b0a0dd494a457b8bf215ea940c3df2501501e047802ca0f341e425a50cf8bba433a97cc6d525f1501633a803d00760b027e3cfcd1f8d07d61f381f49ed31c447b448158aa62052001c00303d5500e02391ec8db7177420986daa5834b04382540187920e92945c5e725154ffe2ee8edaa7f74fec75d53fd86662962251c4fd0c92190c251810f091120c614b8f21078e20c29fdc42520954fe69868fab88623eaa9fbc415153d4fd61a087f4a193124c86450ab87ba4cd480d87e69d8f3b1c3f490aaa297452c23753f38a0a4c1a9f8d075107a1f2c41f87b908760e0483f926d0a1a1142814c711205120561c085df10294fbe38884ff1ed14fb621d838108ad431e06a811b218d4fae2788f60902b104c40a51638702458c85d4f398bae0e0479c904aa7c30ccc1bb48d78bae0e041ee8ddb083e235a999c681266545fe2f98f629db710ec8bf4839883244fc41c8eda9cff163473f4f399e7212da9efc58d1d754ed62c693b4a42b10ec271917ea2c3192497d5141a64a141496050498bb244fa78dce1b1e36412a814c5ff22c13eae2fd84f10dd53e0e1ef93de9d0b13fc824456b8ce615aa545c5a70c692a1e20983db20b115ae2ff868b0ad529fe6ed9167217529de1e383a694db17cc8a0881294c31c9c85586ef0fd218fc9c44a538fe21fbc7a58ec3271218fc377456b8bc6169c90d90090ad618b47c186be8db7199436d88390a31290e2f38faa8f8b0ff46ce444387a648521bbca5314862a1c53b87c50886298438a902914da0f749f0837714fe0e0454587c5150e29dc38a8671088629843458ed309da3a121bbc7c5150e0ddc53b53e1950e29dc2218a6109fe2a2e54593df8bf6413a9eec5f3209d40a65438a7720521f1283bc50524d52a1e521844314c22a1c53690251eca1fbc83b4a879486110c5308a870a0a2a2c79d884d0e4641de5298a898826139c76d4a879486104c2218a6109ce142c3e28a53092614543f78ec31e762a2c383926b08563a921f1cecd27850f862748681102500461f083e300211f165448a530cce1f1441b8ffd14851f1654387c515152f3e20c85d90a2a20e436d4a8795121a2c9ee8a870e1a2f3c93590770baa177453f85a705d63fca9eec5d920ee4abe1aa920b8d164aba83bc44314c2137c2828a6d087a4f7c8bf504986a6482a45cc4ed1f611f1676184431e762982221c8b914fe110c53b868f09421f1483b89e38e32402245dc5e50dbd22e63e2844314ee2a242ee930915163d3c9f047c58ce21f142218a7720a617542f290488f8b110c38a8a7688874f749848a8b09d6110c24887c514da290c1ed84131d961fcc3f787c31d86101c37583950d063c844f147c58886124452985711485110e529868f26122a2c27593dd117222ec3e2865f088210fc2218a6d261a1fa47b2884d0fde3d84375833b0d06278c08a82fd041a00b40538155036a07045178a428f8b1a3c3e293eb14d91f169848a8b09d64f742818297090a290c4f1839507b6104c34184070f8a1baa9f5ca530d1e4c2454584eb27ba0f7c98687e70fd21f0c42686eb0d06278c08a848b072a101c2098a42a7d30a043378826a7cf1a0c9f2c4e51e8940ce8198f62a0ef2a1c54485d920ed45be341916ea09341dc27e84db0d1e1c5433884a12092151435e86c107a6410283bd07715114f8e76192b4a0ef128483b93df8cce294a83bd30915162a1c9ef89e327ba0d0483b53e1a6d629b29efc2971e9e29b29eed3090bf62a2a9edc68b0e0947b610b91eca23f1d5c3be911ea7b3491c07f53d79c5e359c2278e26a7ab0d8472053d39d760e048b153d181fe0602008c0110eca05229e7c5f51e6d4cee3f4933aa79b10f42768f70a7974ab42129074a793066c13153c784ea453a9c0c3dd0b81425e3359096a30313948c052fb89ae4bea98bc681270142ee33590ba8e031a5438052e18da24c5a75dc66b1d75480e2ec92e088e3039c23844d58e1613520f1c1e324054f1619889aea6d3177c9df44d589ee13549e286df26d2190c2e79160a78b13dc2e185c922c21944265502989b6056427c9028a7870f4421653198d264c629dcc07b277119e626d8678a78310ec21c8b0c8bd317a42b653bf870249929dec073085920561ed8814a4cb104c93253bb8fda4eda9dcc073085d4ede2fa84190c1d4ed62f8860ea1df022487753b386fa162c81653b1823643129d7c159036d059e2a985551666059c59c537b8bce4a6480c82751f8618bc319937b2219431606a90c4a75b09d483953ab89fe409a799c5db1e6511560a28454a75309d413153a789b61b929d2c4d9029d4e8e13a927aa74306cc13151f9833e47e247cc5e70c0223e29cfc4190c254e7620f85db0c254e6e2f9860ea2ef10645674a2f89d628ba8a9c41322ed0b66023804505b11b8e1759153229d19e633c86e2a73313ac7b05397a0661bca997d38309e24cba9cac04d2727012c0db53918bda427a76bced721a9)))) (q (q (q (ReplayFast.packedGroup 6 0x19742e28993110a499a7b9d1b31799335624f815b0aa2171466a4c01862244f20adcc01288630040ad8f73093d46a604e82509ee73dcc6128627184d3dce1b28c7f0c4e3202600c49f04ea46a217ac64f0c8e1b0c31286c082b7127c32786470b164afc36186bf28aa18ac0ad8c01288200f41e88c070c9e1974067813f00fe08ac7b982f49803193c2c58647093e1afc3158c00a8b731142ba8c76985b00f42e2824f03ee032c03f415b893e193c323858b257e1afca2a862b2352127c32786470b164afc35f94550c56056c361838d233e47241b48c2d0ac2317a7cdc03d04663e6aa2cc5590ab611dc1d354579856158462454558b9617142c5849f04ea18c20add0ed0aae255c0ad833315094afe95f855128a71714125517b8a0645eaa28c55712b2255c2e585d10cba1714199926715094afe13a849ea3430cdc4e650ed893e25bc4b992bf2342275217bc64f0cba0bdc12990eca393472460551a1861a09d432e8647057e510c8d0914d287305e40b6900ea57f25bc0ad90529ee7065c17c4ce1a57e2d7a5f4c55d0ab63dca24fc5570ab2127c5f490410d761adc1868551079e33846698ca5287217142278cdd179a3de60bf825099c3127c67085590aae2fa435b830d208201c48d18f79289f172c2e8865d0b8a2754933905386622a427bcc5c50c8e414a5f4c49f061a338432786471ef22fa435e871503be51365819439866e26ba5f4c6b917d2339a7bcc64f0cba19542ab85590c8e2d6457b81df201612a425090151ef22c6aa00c2830e61338667092ad858a1c6a793cbb9089e317a670c49f0c9e196c32e86550aae15643238ce12346410435d807107a63c9c8d58cd3198a14346718cdd02e206640ce817d02f6404a793c49f061a2724162833716a5338624f8ce72016155c5f4830d139a0b1419b8b5e97d3154461f8561071a329224fc64f0cba191c670849f17d1316e327865b0cba195432381970322404a24fc2c5093d2bf62ab85590fbb01dc03a85b0893f0b1ca1c8ce11e4e1f7424f8ce11e4e19742e2864706c63004125824f182246dc0bc82be8fbb1c6c2ac81df15f9127e38d849f0f2b077c581449f8ab2155c2e2849f07a616c411b824a893f162c2f885d90c2220743d58c5b0d6a319463183bd025a142c2ab858b03be0cdc24f87dd0f2a0c2411092ad15ed4f3e2ac855b28013c9e2ac855719c2162ca1c864f0c8e09a47bd83d307920f5436082c50e363c9c0ef8aa1082a32e2793c65b0aae15642908ebf279e2d645af85f51636176479353cfa89a2d9433293cea89b175c2f88611103a206c402872120ea20cc5924f739d723dca8d0c64f0cba066c8d0544989c22cd2265c64f0ba2196c32384ca99c3193c2e8865b0c8e0b14265c6bf0d86512438d85330a4e132ca26942f19c151360ef944b95ba13b457354498c9e191ca23c6bf0d86128438d54458c9e197412b825505e9510e600944198220d8c60751a98b960d3c8d4819504c947468e88cdaa87325a4a1c8a8f12d650ce2e585d10cba17149334be9a8661b0417a82f907aa065c5f4543f83be2c02a1ecc3b0ac2327aa1dc5570ab60e42a1cc333058a2d9aa1bd14d013a3cfaa1ac6c107aa3dea3d0c0e30f4150ce32785570ab2191c11886c107aa16c2a18c71b285f077c8d245a187a210ca2c1c5a10b053e5e1e88f96a85b17647a7542b8cfe4fe276acdef1d4214447574ecb9bde3aac2898ea09d2338cc73883611bdd22ee2f5859d05d122de14a8ed48e0716b42d7807e89ab1c0c76588b3116e018c028804b00d212843388715115e22eca1484f309da231c26a88b0917710bc29888ba8e233a7c6a883fd1d211c0e4618711118e1c0c45f88a9116e018c0348415085e50b4a158ea4a85b3d444588ecb116622dc025804d0a824eba388c8c30e0622fc4548ecb1166018c0348711085e1054387942b80a2012ca13cd4b080a3a32388c703117e22a476588b3116e018c0348415085e1c3c75247039d9622cc45b9427118e1c4438154279152509c45b8ecb116650ac27984a1115d50ae02580510e3250a67528e9707fa355aa13c04b116e3b2c459804d0a7a14fc38188c71ea24ebc458470386aa1c0a765c8b709223b2c463926b285222c445f88a9083e138ca1385149d97142c0328069095a22a445b8491285622c427294271d9550ae45b927780a2013421f9276a853142c45b806300a201a4a10926b06ee22fc21984190d2a22bc27383971d151a5634a843f2831509e1ef8051009a1fc43f78f4b1d863dc4405882d086e22bc4638695091d50967a587211f1e18ec7fe542380d2019425648b7916e230ca1186671159507e1ed915c916f22dca0f88b309be01940348491095a22b4a1285150fe23d2c98685031161509620c88bf0e263b8aa11d41f1166137c2488fcf11514eee2ee8f750b1a4eec42548b7916e507c26f806500d2124425688ad0a0622c482188a8a843180c34992e6a83f13fc27e84f9118e22bc7c188b086eb1814108837525c150762cf809aa837506c27484ef1651506e58884e5161132d63418341196950660268051091d4b060ac8f3ca2e705ac8b986530cbe4b02a0bc45d08c63692927c051249d4bf633592fca82b142c273841308563a6a9adc1ff26b53e9e1ef880b1f4e15ea39ec2810cde0c0439e47998d021e6297fc14525fd) (ReplayFast.packedGroup 6 0x46c617382c7242e2f72844c047043a1ca281ec047008a31241738bdc8f1f1adc65242798f1e09e4094811f182a2f747fac04d01b606547fa4279a362422413c821b008e40f41208b7b00621ca438f8ef30ef2080c0048096a07b011c61991f103b240f2844c2790f1e00ec10d80470ba20b3c1658bdd190a013406d8f3f23ae06b40d18093182a2e6c5fd82410252478c86a91f1211109e62ab8559075a32948d483ad194647bc13c80d10c5647ca8f1c0ad241d1e3e17f91b30f1e0b3c5ee8bbf18660aa409291e3008e46c465291ed240b155c2ac83ad240a46a46515205875a09e41da91c9a8b232628d9c65d0c8e0afc875478f977e049410d8c3303b20aa410187790f1e0c228d8c21b236230cc0ec836318be46cc8e48c150ef2475c10151c98f1e47228ebc2cf05962f740cb8c84a39346cc60a91b11866016410d82a506ae0c2464282cf032e2f728ddc25706ae32128d9c35f015a483c64251b1a3620d8c62f51b184822dec1b283570156489c60a51a98476189c2d851a5824603ca8d0c169198231d489ec36918bd43b680a8c98a1b302b405c8b96a1a717148d44ff5807650e27b9c4eb27753d562e58f989e6f0cdc5484f278be23cda673c33313d1338632785570ab2191ca1a86be998315642ae822d0425024601d855d0ab6024406e802c995306b40764c578ab21574442c2310425056e0bf900e8027004c2ab815b18ae006c0328d75110a03fc5e14c5782b60b1462b896f289d315e19b8c5690cb2f5c5f5857517bd132e32e94050c8e50da0adc15b0ab2191c009865d057a3ba42e5855710ca01a40258263058a09d47bd84ca90cb2194009865d280a191c8a68f3f0ba22fc604e8bf090cb004c32e94050c8e0afc06e8864985b01ec03e8316984b3094654473b8e76305a612ccc10aea313239dcc0d0aea3092009d43b002518be2ee866524b641d213cc3bb078232720b4c5590aba465a075cc990ac230d2009c2790c9e191c00986bd0e76470c39d80eb0c5e004c0b485c5185a31a6315824a985b155c7b7817f02f250f460f91bb168d2ed618b823904951cee0758713002605a432e85570c8e1cec161944d185a2ed46198bbf0556275462bc881066646ca5dac561176930b68d08b5e976b30e42278bb48e7703ac13a873a96b32dec5c0844f16d51cee2e280eb049e02543898b590c5e1cec6168af08e77004c0ad873a985b2c0c55085dd20ea20fc3dc8af88e77156477485cb1e4e0d641b3873b04c6066c57e4b598aae51445af462f81d61c6400982792015004e35c814102d203ac13c815b0c9e172c2e285590aba156c316862f209a08e40688213240a004c672802d249e258c62b8575196505a613c8ce70d7230b40ad8b5900f60c5c038806902d209e46688ca301d63d5415a8ce0985b09e42e58239045e31a41b38359184a4f246494b5984f2328c66880eb02d215640ad855d042609e461685c524022d6409c8ce19796113c581943327f92d665ac8316985b172c02593a896b3171490085cb00fe09f493d8c2d049505a613c8ce70e2603ae0b482c51fc20a7c15a827916b2328c5e58ce70e361ae42858cd10772049c22780eb01f12d660b482c5007a15645ac8ce1066651442c6896328660dda670c5570ab233825acc557058a2d648d28b5d07022b425acd431194905a60b48b59285e4ab25acc279194605a42e286b919b633447bc865d0c8e0b0c8698bcb089e26ba57ed1b11765127e6738ca50ac230fa0b4c49f0ab2056c2ae8239042609e42ab855b19ce329461f8c570ac22d642ba8cb302d20e924abd1c91849127e13c815b0c9e172c2ab85c50ab2156c6738ca5187e31b42b0895716ba2d64306900b198a050482688d31df6315c2ba83a5196509e60ad85570ab208f435d86b704f2127c357904107a60c5c57e82b51ede1974323817f1dd6153a7b7c5c504a12bf632386b70b8a1b8411e815b093e1abc2ab91a315fa3dbc35d858b0cba3bbc0f48f7315ee4f2c5814f279e4e31927a9cbcd23a630225fad1d317e9127e13a849e992b06ac7ae449f8d6e09e42e585c50c6610a47e1913d0ab616b435b82790b96196c11e85c50c6610a47e18f030ab2056c2ae821304c2098c327865d0c8e01b47fa81a7014e436213cc6b70ab2056c2ae823d0426171464a89471292127c13c8703062a46dc7a942798b96171413c8263018a18ca24fc23d02b632542ac8b4d16a217c42ab849f168e1adc2ae82130b16172c1628b5321da09a4131819b06ce309a876c6651e6d127e0ad8c95144a1adc11e90ed00f60c5c782849f14f943b62ac815b0aba08f41098557271a41027fbc5570ab243b264ac6b70d7615640ad855d047a084c64a8ff6a1db0f4c8eb4ff78b96099c130864f0cb6197432393cf08fe46ac8fc818f260212149334c958d6e1aec2ac815b0aba08f4109864f0b96196c32e864721da16b464a862904c606cc0d681a71fee4afa64ac6b70d76193c32d865d0c8e46ac0cf8191192a4afa876c6b70d7615640ad855d047a084c32785cb0cb619742ab8647208241348d591f921da064495fd30124cf3f1c67150ed8d6e1aec64a91ab07a647040d88cfc992b193c32d819f032e122224fc33d1929056e0ad849f0c8e1c4c2e286e082b7056c8764cd5866e0ccc4c9415b99aa00e40ad833706660c348d9c5cb0ba2)) (q (ReplayFast.packedGroup 6 0x11742308bde977f32ac2338be496f7013407182be8ebb43c404b408f820a1d743ef849c8003327c0478001177e05ec60a8b7b025632742998ca496f700045df817b182a05fc5bd817517f647fc77987690166023c28581c6986702cc9144bdd8c9e196c399c04d00a2122a06ec0d90209023e04780dd033206c460a835b190903765ee80dd0e662fea06ec08f00022efc01d80dd02aa06ac7aa8f3e8e6700045df873302f6327a399cc150e66327a5cdc04b21211cce08e80d900022efc0bf8b7b010a47fc39b87330eae1dcc3af810302920b1c1988365234231d462491c321ae30ca3a4c3d1095909be3159122844b036c79f408f993e00045df808f02f6305465286b91f5d023e0478ca100022efc64e850f0449023e0008bbf011e32740ba817b02fe2fec60a91cf16f50246025809082b715642ad9340811f023c0008bbf0c9e196c1e8813b095a50641128001177e05fc5bd813b07a212b422d817517f600ec059922917ba036c78a900f1f2e0c4c63a81292395023e6508c9b04de1d2460a80bb011e2fec0ad8bdd23ae48a20adc749182a056c1b3835b2202317a0adc001177e036c01d804d011e056a3a4c00102f62efa137cc9b194200045df8511044b05ec60a42099de647f2047c00102ea2efa000c001011e31d407782250442317c8d98c328003082464d808f18ea04940008bdd01aa43b4079874d04de1dd405e903d18be312417b8cc084df03540228c9b011e31d409280330ab2156c3a3874d0ea63db41d691ef076232641d3845b020e0b1c1678c57189100061048c9b011e31d40928033202a45943a691bb00022e6c02187290ee209bc61982a901e6002c0f542bf8aba156c01c940684df082464d91bb202a023c0008b9b01de197432382bf011e03bc8d98c5f008631d40928033236e09bc6514001a2ca1d34026808f18ea04940008c33007a1e845fd80d7054e03ca000d1650e9a082464d91bb202a023c63a812500660aa4079800100161d228ddc08f18ea02f40588c5f23762e6a8b2c20919361dd48b280bd016240f462f8b9b04aa31228b2c209193640540478c75024a00cc32786471eda012464c9165078e0f2436151658066082464d9015011e31d40928f6d0092326489ec5590ab60e9280ac3ad077a0ec48e48c9c8413023c63a8209182a44f41048c15011e31d48b29015173545961af910184ae321280ac209182a40545fd80d7011e31d409290ed01e61d1c39f8279815a4352104d01517f6035c0478c75024a43b407987470ebe172c88082791892330417b8209288a2e6c0cc811506a202240a58fcd1941440662f808f06c631d2876c08f054e31d280ad0152202305280ac08f1f5f31d41af8369190a317c129827918911e3e2ef9164811f023c3c78c1506ce317a3c7d1010f1d08262a18ca4811f1e3c1048fd71f5e2dec01c808f048230cc155816f182a048c07980d301aa3cfc0268bdc9f5f08247798faf202a478c5cd5015a1da1e3c1048fd7031e305409180f301aa06845ee4faf8f1e02cc0558c15031e2e6a3c7cfaf202a30541048bfb01ae1e3c7eb921301e53ebe1048ef317f63ebc5bd920f23da317a909c12710de3272907c0b523f947b680a8c15053e04f45fd8faf16f608247798239062e47f40558b9b04aa484a80acbfb1f5e2dec92482089f5f2fec9078faf01ae08247eb91ec9f5f04f43c780cb007208243b88127023632745ee83d11df63ebc62482352029483e5fd80d704123f5c60a812323db03cc876c29f1fc20aac619478fa1da317c3c7836718291e3e10487710f1e312481e8ef323da2dec0be8c9ea3db47f45fd910182e2327a876c2090ee21e3c624903d1de644045cd90ed16f6478e0418096a1db090487651a581ae4692880c2090ee21e3c624903d220243b28d8c2ab01e5440602582091de600f47f08241053e2dec88091fd02362fec3d08bdca1db08243b8878f202a312281ecc9b017a02dc62f8b7b048240569048c328f1f47b464d878f017a02c462f825517351e3e3c7816905ce2f7408d903d058e00cc7b68759242d1e3e3c787590e8a405462f8255173648cc5bd83fd0482326461993cf0446328a80ac16905c20d6464242098eaa08243c7d1b102d108263aa80ef0066312402391e304122f7408d878f21da1ca480a8c9b016e483c5bd501584122f7406a90150eaa0f441e292271939483e32e80bd0176317c60a8239048204f4777400fa25e15d40078398a02b08245ee875501aa193c32e86550ab2191c9078c9d23824054913d1b51931483e1048bdd0eaa050440f845b23ae3284902c525095943b65ee85590ab60eb487686bb19460ed464c83a723e3116c40f50ed875a193c32e86550ab2191c64e83b3238243b28f6d1ed193508261048c8523e2317c9138b7b240a483a913d1f118be08e409991e301de19741208eeea40b1d048f9c0ab246547c61048c850b9609a40d68262a3db0ef48f786bb1939082619d85cb04c20cec32785cb0412004c38281af04cd08266528239067604cc8f18c49008e1dec01985590d6e481465183170d72087464e81270e5247b464d8cf71e0a32642ba820906860dda67bc5590ab633da8f6c65d0c8e02ec05b8c1516f6090477551e39892478c3c7c21d0f1e328a8f1c2c70ef615449298c32a3af116c2ac855b08c2119c64e8a771931) (ReplayFast.packedGroup 6 0x54c04880b501560f4423a8433172e33dc09f864f0cb6067438e4433812202ac054815308ea10cc1e8913c893305ec5d2443387a214bc2ca82390866013c6608255011a3c0c1638b8f007a2e345c982ab22a110ce5fd83d1086612642e845958a5e2fec17b8cc110ca16543a485d197522e742ba8b948b2b330432e8557007a50142ca805328b621b418088968b2b1974a02803b007a31548d38c7f059e2162297cbfb07a219742ab85590a5e165417b85d10e9200f401d894b280a226443991a70ef700041be856128ae467c1678bd48e93012c5fd83d10c9e191c62c86bf0c56445a38ec48f0959174617b80010aae15645c78ba9172a2e64167889b144e22642b08c5904662e4a297c0010aae156412a808d175200f4297459587a210cc3158499175514be4a58561172512662e2804b19ca1e2223ac3d102a6024405a80150152303c219862b184d054e048801502a611d429f8531183d11d605b8015183215046624153812202dc00a864f0cb6054c245848919ee14bc60c41538122005423a81530b2a12645e9853917cd165660d85391995126628580b50156005402c805d0002155c2ac85951722303c60b8bfb04aa0db4231873b07322aa458b87ad07021f5424c45958a8614e466e4153812202dc00a815288eb024405b801502b6054e0e68c18812302445be801516e2054c8d7819d16d202c45bf832f82b607b61e291c082a702445be864f0cb615642ad815309120f1c1d241538ab2156c1d5409196da193c32d83950122054c26f848f03da137c1ca801516e2193c2e5865b0cba191c6248b690336063c38281efa6022eb400941ed88ce2dac000801516e20df41fd8b7f0a7e2d648794153802a2dc45c28153033a2da20a9c09116da054c0578b7716d60164862829f055643ac5b9415381622dfc5c2801516e214b422d8463170204fc3a44091802a2dc40bd8b82802b017400080b3015a2f6400a91e916d22fec12a8b8716ea33dc5be836d0aea054c5b6809116de03640f681ef07321ec48e341ef99ee2df422d846708c62e145c0852507a2450a0f6c0150166054c5b6805d23d202b45b48bd904aa2dd45fd8b8719ee2df42ba81ed00020db402580a90cba15643238b6b03de118c5c083d10f1246cc5bc82c105ee2dcc15482cf12f902460008cf716fa0db404881a916d62e1423381efa212207a0a9c0b3002a2f648f48bfb170e02b45b4825516ea33dc5be857503da012c3d0815283db00042ab8559007a252c2b08b7282a7054c01d8225002a02cc05680a716d1054e9888015817600545ec8bb104ae0d6c644401597b2090405680010c9e191c5fd801517522e4c2b08cf702a607b40278cc104a60b1c0f781690d8507be5d18b9d038200045c787a9171a21540da41ed815a005467b8b9d00022f645fd8ba904822e4c2b0805d00b62e542ba859510121dc40f64153815a005467b8b9d00022f645fd8ba90aae09045c98561007202a42ac83d102a62e3c0468b950aea25343c482f717320b3c513415387a20004056801519ee2e741b68bd917f62ea41208b930ac200e402e80a90c9e013409a807f045a2e542ba8153211a10bc23a8f690f5e2e9c00984f30731054e02e805b0f3a1652046c04f19821e2417b4015811a00520a3c2ab218902360258039011a054c79f405380020df4075857528ad00560258039011a3cfc5ec825517f60904029864f0cba156400a8257065e1c7467b8147035e07bc9838c2b186a30c400985751935051e06980010ba2196c32e855917a203b45ea8bd717be21940bf81d906da44bc1bb84d1028e1dea0f7c0010e3a15840468bd9009600e479f82550c9e196c32e85570ab2191c11281af02264c04983815b002607bc5e48bb7165e2f020f7c08d0c9e4c1c00980010ac2012c01c8f3f01a6095415581ee965f13c42ba8b2e83df016402d80f30e8e1d343af8775232607bc5f98c53001213c40a5471d97b2023400a804b00723cfc069825517f6090402c8beb18aa30f41128bcb0e3a03cc3a6877521ad1c765e5824121a1051e00080370aae15640ec85610e3a051c5974bfb87a62fea00acbd9011a012c01c8f3f0cb6197408080ed04ae324c0698bd904aa012c02c80a9238e040c22d815b002a0b4c1678c8718e646d411c81391f2e323200ac0d3188e312c16691b5188a313c11c801499272f6412b804b04aa090402d875b0efe3dec649835b188d324e120803900b602a416982cf186231cc0ec82391fee04e4102807f19260f142ba8c869ef71dfc1ad8c3124a6311a62ed03b02052f6605c865b0cba43647bd804b011a00e479f8bd90202319c0bb817f01d92f665ec835b035a3172876c0d71e1142461d88f6ca07b0ed47b6501786ca31e2620d1df0482310280accd102d247127d7c5570ab20bd42d84225809a08927bdc0b901662dda7aac12b023a2f92668c049008e312a652c12918f531de1b28c7699473edc86a4bb181762ec2650c257175d327e6689017196132762ab85592351326e19f837699330b4c12b8c12990b304c6058255181a034c5d98bd305a644b43a391b098eb08f47814c5f8aba156c025808d005a196c32e8195031e03b2624cb7d080a2e1260ac64f0c8e1b0a5fdc5570ab218a47bd416985ce05a25dfc43908ad0006a1d80008a5f14bc6624bad89d63f2a22ecbad177e))) (q (q (ReplayFast.packedGroup 6 0x1fb49cd40178e760e6401d802f007a00fc00b829f190640648418fdf065e3f94036889f12ca254c4608683256a17cc2eb82891096212442787ff0fda1e2c39292390576237c13482ff212e3aec309836b05aa0b5c2c88423023a500a036c0171fbe40640368333117901b600b839919063f7c39d806d106e3b0c95a8333110d01b68258333114901ae33a87ae802f005c035832f0eed01ae00b856f00da01bc18b86fd00e2212c42387ed00d61ec41cc86830e76154c365803d007e0c049f487d5089a0aac6fa47d58bae00ec01e803f1ac235a42b0861104d248e2038c399256a01ae197889e802f15bc1cc9075106e3b0c80c80170faa4ad44458f390e75005e41b8ec3107e1fb42ee873b073201b4035806f00e2005c7ba880912b6443c2c593fb11b520261cc806f00da01ac03880171eea17cc8bf833b067e3dfc79283768fab0cdc43b46118be618423d8c32f10f512662f284988f5f1c4c2f286e08adf1ebc2b7886c8f5f15bc19b832f12a51ea638a902a8adf00f401f856e8eef320c43d8f25066223023aec68d0b3e1af23a4c6651ff91cee3a4873b11551d261978fdf12020cdc430473b86660cbc480471d86824d82382c3dd209d1bf680c832f12c91b9631f88128ba3154c7dc43a5966e40921ccc3a50d164c241aa9269260e13fc9f98fe70e0e137c2e88399124624fc4a186778cce176476d4399807a00fc1cc892d12ca199c9ff9215129e1754850439988320e64498891b261a17a624987e08733199c2ec8edb073224222e8c90106664b5445545958bb20e621d2c32f074a220419b896e8adf19cc84043a5920a0e940ef832f20321c6a2b6cdbf1bd90e961d2939112dd0e967ef8bec8733139c41c429b872e3c8a01cc08301561d74919401780720a6c03f856d11da137c14d807f002e0d3c2b7811507323c841d183a48adf15b401c829b00fe13cc473456d80720a6c03f84df1d6a241201cc34f053601fc00b84df1d6a00e408a83990ada0e8c1d28f210ade251c27189348adf13c427589228adb137c25083988a5f19ac80f44998e261b921d1d10f04221aec17943998d3a045424493270cbe42ca01cc29b00fe00e446584df1d6a13cc4714039853601fc01c852f007e137c75a83a3123e0e6442e891687330e6448d85e10bf600f401f841509310e8e00b83a3252e137c75a84f312c2139c1cb89470ada10bc4b4841509ae3a222b6c5e322c215b2297c4df1d6a14bc49a84f3121114be27684f1123d00e614d807f0a5e00e448783812032244c487803f085e16c448b84151cfd00e626f8eb5053601fc279803b0072247c276893509ce251c0e684d702b2060a297c017252d1266825883f0ce61fb48ba856e88eb1a7433a828b25f110ce2ec8f58873319dc2f4432f8bda480214dc05109be3ad414d804f009601341a781bd1e52248427381cd12910ca6027804d0cbe194417e42f7809e012c2e782668537012c02684df05360d3c0de84eb09e60734486429b80a2013c02684df0d3a123c32f834f05f9081e8c380fe83df0314a09416382c60a6c7ae41478062010c8e640eb81624942048c5df2315016602c8e7d07fa39e202cc405080239da005c015001601645e9817d17cd023663380af17490166005801500b205e40bf8c1e80b3002c00a805902de05dc60f40598122002c01c801500b202a4000837d0cb61974076815301d62ecc5c880d5016202bc60c8c0f07a209045fd808d1816255c60682ab01e61ddc8c940eb8cb6197407680910016016409f817d01d602c40578cb90a7e0f44256845b18ce09045e38147187503ae0be81531749024600581ef040e0bdc0be8ba50cba002c0f7820705ee05f432382411dd602c465c8ccb001609040f6815b17f62f1c000837d0aae113c0488cb1186a03ac8fb409181aa024217bc01500b2000460d8bb31722113c06a80b101ea30643a381ed02b61d4c8da8c16840f002c120801500b2196c32e815301da05bc12b8c8483df00540f78c0f18362ecc05e80d5183233dc60b809188c602420f7c00b0cb619740be816f01da054c0f782f71746118c10342f788b602c40578c6318ca056c2318c60840f2e5c5ce832f23f507be63380af171a03540488ba282a700e42ae855b1735024602e8001089e43d2005c5c5049e0bdc0f78153012202ac00a800b058e33042198bd317223264606400b83de024405580150002002c12a8b91171e2e8c02d84991719016e22790f680170bdc5fd81ef03da056c0a9801500b2017402d8001065210cc60d8c0d0e76305c1b68463073248ec3d7800b040d10ce5fd900b0c9e172c31582c523f24c1c38d432985ee2fec0f781ed02b6024405580150c9e19742ac8bd3171e21940cd82fd033a117450741ed8c9e196c0f6848a85ef07bc04880b5015602dc00a8c19173e318c12a8c4d196e2f8432785cb0cb619740cd8c8905fa06740c782d3197a1224382832908c2276c19f801283df10cc04880b7016a318c0558b9f04aa3134025801518322f840a9864f0b96196c32e85590c8e07bc03883d5078e309417b819b12f2322417e819d26020b4c35c8cbd091e1bf47e68a1885ef024405b80b518c602ac5cf8255189a2f8400085570ab231e417b82cf144e27d41c08a0483df09542ac855b074a193c2e5865b0cba191c8fc9307031e32f424781ee8867) (ReplayFast.packedGroup 6 0x16dc2de448d883217d42ec8f7106b21232807c43d20724f327abc4a11ead3fde2ed87ed0f720fb49d9860e8ad71c342b546fd8d1a1bf22a2c5490a8a3fc609e80cf08852f860258be09fd703641de808e9fcb00cc8f347ad809e079413985a300fd003e3bc87ad001d3f7e06583cb08593f7628991ce9fa30344314917c9f9b03548e34fc788c6035487a4fc5827e12b228bc33f0a2d3ee68ae860d18693ede30292ca9f6b124c1f084e916a907960f2821293070a0c14489829cab399c6fd85611ca93ec628489651cc9283e341867f0d02283a67aca6709c229ca679cfb119ea02ec6794fb1816e02cc6ae4faf809a013c1794bbf872a4182320c4390c822efa7cbcb5522fd26ce2f98681272d26c64d984e509d226c24d9c9b909de26ca4dbc9c9137e13844db49cd8cd619bc4e64f7ba24a3a927b5c66b0ac93c2e7858dda9ed33d248548a789e93105420c8a3e9e871a3c7a14e9d8a22143c74e4f43a6521af243bc2ab10ed3d062e18f989e7f1a0c16a4bad86fa114a4b2cfcd175a25945964f218ac20eec2cc49e993d20a044c94f1d909a1c8c5174f0f883e432a781c58b25ed3bee2158e628e7b10ec39e4eeb8cea0c3435f4ba987ca2ea2770c68b27e501ce03983169db710ec1ee8381217629fc76888010a1a1eec1f64ed18702407485d4eb994922a143328fb09cff05540c04e7b89d213945854e798e361af273bc59b26b1388e5958f8f157d375e06a92189b7f02ac8fe408f8242023a6cdc4d920f916de2dc85b726b91e7e91683eb0f3d365606c814a9ad332f4272905e9ac332f4272932a9a7713ac7b14d3789ca32f43778f630fd242c269ac89920ca410a62ec28b0579002610c911f0e86028c003800918b9339609d922e998302ac7db91f2997b13944268f6099471a342ce86730d7d326e1e2926e8dfb19c42cf8fd3230a4b9c7c586bd07a2050437e4c99a5061372649c5f7281532262be91e507261212643c3d3086932162f185a70c61320e366938098f31a8460749e38d1e12844f14c73819610ba631c3cb085d31869dc854698bf08d418b44f789ee409a62dc715274d31661a0932e98a7136c24c4c49885209f431a4c47861a4bc261ec341262d0ab6345926883a300d40198301050219bc15641cf839e074403f4c3590663d0c79d4c318e1e3a12612c70f27551f4e2fb839709e61f4a607c0e125890b463e8843923360b442374bf38bda232a5f6c337066626125f5c0d902912fa690482ab0eea1d3446f49798d0a0e5c2fc84ed07be10f43e08406802f005c4bc4225802e08925f0c0171f2d1e8600b87a097bf005c62d4bd9802e50ca5e8c01717d12f0600b8c5e8e07005c3814bb1802e4c125d4c01724c12e9e00b92869747005c92748b7802e22da196c017065915ae00b856a973f005c96e4295802e0a525cdc01725512e6600b930a972f005c9614b95802e3daa5c9c01725492e3e00b8f48971b005c9554b87802e3f125c2c01725392e0600b92708f13005c3c44b7f802e3ae25bec0171dc125d600b897482cb005c0b24b77802e3d025b9c01721b52dbe00b901096db005c8094b6b802e403a5b4c0171fe12d6600b8fd0966f005c62c4817802e205a597c0171e7d20d600b8834962f005c77d402d802e00b203fc01700fd2986774826294a715ec7a19316944f17ec34084e70dd63b4454447a7802e0f443d34a05823e040a31bc4e10c6d26a633593f091b7012446d456f877a15ba4bec6cd20d525be276940e92d300d4a0147f78bbe1fda4b2c50b1f8d258633593fe92b71394529495789ca29824a9c6671db511063339214871b0e34220463b882a18ea075c04301d5253e1e98fae9063140c418494b8cd64fb24a3c5df27a5250e2ef9162927f177c967493589d241a246fc11b11bd24c606b9218874f0f1c1d345838bfa160a496c34d22e5248e33a931a923f19d4842491b8cea41ea48bc6752299244e33a9158857b19d415e46958a021a52487c6450c8e192432182b8921319d477549058b924d22480c5e3250920be0ac882e898f1b3426348ed9bae388a473c719251912de2ed84b691c7005c1ea823b18b1237e06a80f291b702ec84847af87d61eba2b7c50d0add232e33886e6918341fc48348bd90ba25aa455c6430c92122a452c4631a99227e6ca83fd1b3522666ed91671d75225e8128feb10550b0633a82c0911710f49974443802e110a443c4672451220605690ec90f702b465148778ac2113c4d4438786da0ebc1c34873845e04e4158831690db00c405b806090c308d415a9187225121661db8037017604a43944855806202ac38f444182760f3425686a7248e0ae4220838a90730c3c87448098d221b0a3eac69d022a122a3d8c0170ca21af4931823d20dd03a635186ad01d109be1e8826e8f5f02cc91547a9876e0efc73d47778bea1fb43e1841526cd18ee1ed85f5080d116622c8dd906ba374a22cc36927a90b0e01a90bc852319d414882c2820b0484082445388b218ec229473b802e01fc3c4823b0d7d1bf600b80d11dc21e2435f42e98bc6169c174456f824e118424e8fdd103d11de00b804d1e1d0e9e23b805500520e9a226c2cd242d0e662e18250865f4da478e930c80b3016469b8d3b07f634d2038c6710f5101be7da81c680db17f4a0e403f8502174201ec81300773c649b9402f9096)) (q (ReplayFast.packedGroup 6 0x11645f14d958112365280ece4f1c660d761ae8e709fcb39ec5a04fc9a5d61592740ce9f1a160fac7404fa39f46438ca248b469f333cc479a86109bcb39241b28de484e309cc138807e9adf048c6b74e89a28e184a726ce4d1d113dee1ea84ac9e5719c43704eeba03a509ca1440b1816202f46924d5b824604746ad4e4d880a351a159c2b3046e4412723cb811dd938f60a084ac9bc702b40598cf09b271a2c37f4d858072352a37fc6070dfd360e6c18e3696db191c32e865b16d9360e70285751c5135ae3068e74801302bc0044d658d7e038415c4ccd86ca393a4d8c9b119991cee064873a98f3181c94d47a99d4238cc3068eb08f4f0b4c8a841e58d16079493440c381861cea2d2c5a500fd1bde25f84dc8c9b01146c9456d9cc60d5c723429d8cba196c6c1412f81b604ba122c333130d079635093070f4e091409d81730df61bdc3878ecd02f21ad48908ba319ca171c30491f50e0e1ae428281e509ba0a741208de3036a361471d82550ada10643d441e58dee1bec35a870f22423b3409d8ba326321aac35086b90da6141414e8e4d237e31e475b8ee903ca0af214ec13b0e1e508c35c86d301b63c5409784cb0c9a426c95c8246848b1a8498386090e1e3b348fa87070d561a8435c86b50f4e1bec37b824502de1414987829c848b0cac1228505053b13746b58de304820aec71e4245a24202740be819d048a0aec1208264848b14140ce81990da609948fc8241048a46fc2e9802107d20a741638d651c7b18247b48d778662363a6b2cd991aca45446bb4e2b9b920d8c6e847a7a55e149c37d86f50dee448435a86b90e0e38ac2ac865d1c0e488c8d78f991e0204ec3d38e3c9c57149c766860923ea149c715813b0d6a44847668ba326321aac3698c790df61bd438386b90dee38f6795850509ba061c0d281a91d6e3bac71e82669e574c6437b86f50df6066475b819d04ca47e471ecee91db20af2715c5270e0e38ac0c581930311378e6c68de28caf011432b40e3826a038a462c8c511da0d8471e4eeb89ba35ae6b58e1c9c57141426e4d6b91da35ac7234e1d9c56378a6e3ce1d1b8d362e6c68d8a9db308b40f24e9d9e1a0be271fc2450ba538ee20c84151575381e2e2824e9c030d9c6e34df98b92093a6fbc5c3049d2e465c88c1907fa305a6fac4191129091e12385d29ba74c543094d8d86ca0d6c71d4d6b918a18346c64d659ad60a9c1528d649ad737dc1558d6a9b9f48d48828df88caf012432b4d8f8c1210649a14d8d86c20da471f4d8b9baa0d5c6e74d859ba608841148e0085970b2c71d8d8f059e3822165cd8d1b160b2c6c24d8d859a0b4c7034d8381da2cba14ec55b0539360605d8045023a494492047a99b0637d46c087a9025236326c0c037006a36026fac11d0f5200dc01a83651be939361aa82609c5737243068dec9c3b0d941b38e1c9b8f371c1b18dce8f5302ec0e3876b0eda1cb446d87a89b0701146c14df98aba19826c1c049008e360a6e9cdf904463932697ce9d1ef534a605b80ab1a95185e05d86169a2734248f18d4a99bf487c04b80831a791ebe6d48cf90f5e389a66cc04f00fd33366e583651c410c261678308997f19d418986c2801f0ed40074cbb8d223baa645cd2906be34ba610ce310a2238aa5ffc04b017e01fa30bc0ad1a95185630b85b30c292f8e7108dcb06be3892440cd251b96359c4408da8966f0d9c6f349b78c0a4b9a4d8c36706c6374a42cc1e51dd23bb2173c13305ce045a32cc5911fc9195e0218d12820f0354083464d8da6244c89c81168c8b012481e40e381c6045a2e6cfd710b1171e2f585838ce63b6223cc9b1136d052e02280330e3e042e3a991f10959031e063814b021630842888cba818f031c36a86d30a1625940a5c50b19b21b5436884dc82171b54368850b09b9031e23c814b0cae1934a0c850b166e042c2c18be30da617342e386d10e3618c42d780c7049d160e0a586570c9a506436986590b9a191436880cd032e1c6c3818c8b032a045403e84a50b061b0c7778ee904cd042e59b814b0cae1934a0c810b0da61b442858bff0e3605ec64584a519b214346664c8b819a09ec03f4bff97c6195c32694190da617342e386d10e3618c42d78ba697c71b4c2e685c70da22f8c318871a966f337c0a586570c9a5064322817d03962cdc03f8be3094a1af25f1c6570c9a0f541e48484966f171c88a8be288f311e466f85c702fa2cdc1274be38b8e093a59bc47919be05f43268657091e12241e394190b8e445459b44798a16171c3268657091e12241e394190da61734368847897430c741bb414b8cae1934098813f0911042e65f84e31e56322c2858cbf032e2f8c7e4845b20760b1c0c88bff01b2042c3aa876103362e84044814a9e5732fc2858fc92076193432c833b1fda195c2e68f2b022a3d6c09e848f091208bc1e38ba3166e0304132503ba076065c6458cbf0daa1b4c36b84e309d6417e539833d143d40ee32b864d197e142c7e49419091e12241e386d30da217342e3850b199211e635a871b0c6209dc59b42ef85de11e27cfc675056619821c3cf9f070d1e7e5d183d520b9003621d8d68800f3e742278007001a1e7a69cc3eb1a7140e654e8abd261a2ad2815cea11a1a0fac741501f9a4a0ff4714501da85210041fd8d44a03300e457c501387e6404601c840a8b6f) (q (ReplayFast.packedGroup 6 0x15e2c58056a2ef104c8bb518187aa37a27e4c5d71f91321e21e8c869e6b3cd479d517d89e213cc584517587be3ee28b9c1df15cd00fe344803e881b0e5c3e18807081a4d6c2bd496f89da17e44b7416b82d62e7a6dbc60501351c5e34084ef1b6d1b7e2f287170dbd41162aa9044a2cf10547fb51658e2e50fa8b1c68109de4e5a7e0cfa91f81457633a8c210d81456e099913aa2b32d6435e515786822772892c1ff222125be1cb843d1ee225bc3f380a1100e44941334633870218042f3827511f218cc2c5840f0f1d45362c58582a2971fb479951238b3a448c83051478b16171a45dc1fb11751996333866514a145163bb87e6a27b452c2bd513986fa160a897c6530d811dde2ed8776a25b4d8c47c512583fe15ea73cc6911cf1448e82d85c69d7b3af488fc03907e5445e3448289105144563008275256544261b08de6a20306ec40181b682cb196c327865d02ca4c02843c5c90b9e18b275cc6530d7d381e4b28eae9bd3192432886be9ad735ac71240ab9bc602ac68d4d2f9c0e3e7c124475f8ebe34bc75c475f9a5e37a20a8c75f02a142161948b68a0770f2c9634fe58b92173c3184fa18d221b9a790c8cb0e351ac635886a50cc13c1e6fb927a9d7337c42868de69d53035c92b90549d3b0d9c1ad8e2481bf421c06f9190940b18ac38d42cd859a281273dcb8f1e0138ae2ee932097432e846dd4dc59d56368c2318e928d5303648da40e581ca33d234fc6a90d3e1982017c02f22fd2f463918a8891db40ec476498784220bca373c67522ad0c8650786ee85bf083c131416785be2f645e8816705be191c2e286e71e0d059e16f8bd905be191c2e286e717a2261c190855900263ffc60f816706b629c4523933d14ad2f465e882de9b6f17cc7a24c878be63e8425c42df97e60b7a59bd15121911f7619889988b73107c7da431f8fba321a16fc5b9065a0c7c16f871b166e0ccc7b4915a966f2c4c5a98f3b10961fb45a78abf08563ccc20a8b3694bb40ec5a8431f85be1c6c2158eca85bf16e419682df063e297453e8a7b147e3cec42387212096293a18fc333063d17061a78a22863f0b7c4c68b1314f62d4c34086cf067e17ec98b93c7109621245a28abf15de154c33583db0bbe10e418f85c098430c548424a61a5ee0af2462c6490ca21af230cc7030d7916ae03d93bc8993460c6ca42df8b7212bc16f8dc51cd606ac0d881b31d96061c84683c51bde3aac6dd8da31aa63a4c0e18e7a85bf16e416f8b93004e05640c381851b6e03fc03d8139211a09d461083671c550b7e2dc8619098a13242e785e70daa061c0c28275221a16ac3128fdf211a0b7c2c183c510c201b453088c49cf7118c8774b6384463c8230cc5b90bce39ec5b18619030939ee0ac85b89cd737bc755850f1d5d37166f7835b1ce1186630d861d0b550b7e78a867505bd16ae6e285cf0c3249e42688447225216aa6e2c5e70daa2d8c93d84c5221a1a7c35485a705661982530c1b314c24bdc3488ca71d390b7e09782df1011370e6e2835906ae370a6e2cdcd06c63712314c9b10c521b126dbc5e7275916e696a85b89ad33d348c04a5f8d220be24c9c4931a99262681287e9197916e64c485b914e229947838a9122021c6c523902507ba1fa48278cbd0bee3ea45c583768b733c1c4c48167064339ec4c98b2482cf401c2dc8b0b16820cc419f8681137a4404377871b10922b948728167278e124c5998ea91cd619ac0d58829064236da2dec691201116e62dc8b25067e2b6c6b08aac8b73440438d83310b7227549e38b0316be124c8218ad28b7310f4198833f0d0232f46b487e90642202c81285b90b7a267c54f866b278e2b124c9c4e11fc92626783898786660cdc880871b130e296c539898b09d21a049e38a6b0cca1774849835b06ae0d046e8830d13b9261e19991010e360cdc4c38a6719ea264c9e38eb8930f0cdc072898713124f1c52f9075106e3b0c7ba93f5163e2e2c4ed4987866e46049998665130e4f1c5284987a666261a880cdef1d56143c2848eae9e0f3c1c8808a5d14fa29ec5349333149d44061998b1316562d4c21e8681067e1bbc4238f4b1c4543de43d8d529e0f43dc1998f06a1ef039453e50db8c36436a878c5c90b9e18ca876c4f114d123b62098ad0918b23b44628dd0a1d313c450a45b789ca10ec2db50e394f20cfc5a850db8c42174a610cc211b9143661ea83d10c6132c600083bb075e32c2868c69d26612d0e5a18381157923de47b893b07022342865c4bf24ed4316763883b0b72211c7b150bd84a6079a859c35f1ce142c674991451c2d42a613d827d00fd1c063f49334869b0d3438050a186fa217262cc68318b13fce2d38ff2a08b1b2c33f90451ee9425e30080a504c942467618f60935329244d48a84a10b0c4c03f4f1f88763c7c98650819d8620b283dc59d0b8d41be08a834f229120562fd8814a0d72a341a18a32a0d3026487891f28187012c061503b883240ea1a5c5d90695310e12c85d297bf138c6214bb181b2471a4f4c19b17bd260e4c189e88dfb179437e485580862152083c11b020d09be29e826e925b1a545d847a180961e8234dc50512590dd634d8374a0cb01ec9ec503d8c024dea5cac34f17292e6633a8b98a07710545604d6b9ad639a2326c0490c993d1e2838f468297046c0a54be39c4a36241668e2088b3) (ReplayFast.packedGroup 6 0x1a4031842c81db0d9c63640d3830a0b14029800709ba03b45fd900b01a62812076c65d0c8e196c32793010b9615642ae94530aa2465c5ed40d38e1a10aa029c007191a014c8de80ed17f200042ab88f7057e034c5de8cca81db46ec029c053000e03b48ee82c50ded03b602980070002155c2ae855b11ee2dfc030c2c509b9014e0768239043e060412082c50cba06048d586b7191a434c029804d02662cbc0888eee80a719745db8007000200dc327864700160a74020804f00a201945ee81531882327c77780611fda0d4c3ce8e790c12165c0298598846300048fe921f17f908966178b70843f03b4003865d1eba06041208eed058a26320b4c0d7089e1cba076c18118ca514a003c65d000e03b40b48c15129e01e411b821f057a158a10fc169000e191c32786c10a6e03b410f8b7b0315087e0b48c15000e253c323864f0d8214dc11882150a16002c0f691c902b60804112418382e63dba0b4c0ed0b96060c0d181690f42099a0c1c183000e03b4295821e844b2edc5ce421f83da056c22e8153002d060e003864f0c8e1af47d685570ab241042148bfb0b8a172c12591b71f8630820a9c0010aae23344748381122103b60038153000e060c29b818703061adc00385370a5603b48e1850b21a608940f6815b19624e4c4ba80fb165d060e00380ed0c9e191c35e8bfb2386514a076c00701da054e60a83d305ea253c03a842e81db001c32785cb0aae156432380ed062a0c4c0a981830a6e1af47d68bfb20823f0c5c3415381da19746328eec81db2edc00080070a1600dc32785570b8a15642ae86471fc203b40c1851f0a6e1af47d68bfb047a41042148cf708ee4054005845d2202012c6009197043e08fc66940ed800e03b429b818481db001c0658fe10cb6142c327865d0c8e1af47d68bfb047a11dc0768cf702a6405410084cb0a3e06da265c1b5163e087c1708c56840332ac00040078402191c32780070d821c6460a91a3002d0806323864f000e1b043878c150e32468c32e85c51eba0804265824f122e2dac12b9445175e46c46094201800e30548db8f6f000e30548db8b750cba191c32786c10e321abc0968c8d0a1617142ac855d02fe3c5407f800b01a6510c64e8eff079233445ce8201176631dc0e387670ea62ed48da821718712dd632e86470c9e001c3608c150a16000478091b728a632741e481850a42308c1b28bbb18f6474c5fb4007800e470c5ba8f6e9773470c7b74bb5989646d46274bb397aa085c5eb4b75800e323428585590aba05fc0b985470a9e1adc4ba830d01f6465c0a98c4123c22c7c27e812e963f002c5e98b9c92eb470c09c85c51e2a2ed42e2897505c206d412a824a92eb2f4c0058c411949080660582171819001e646850b00020df4327865b0caa155c2ac855d0c8e2edc5d980071772402c38a8f6f046a373c2a8829f232e2dd40c581810a4225d40ab820100a2005a100c65b0c9e12240238001006e156422e8b1f21be219411f821d040245445e54bb98a162ecc35b8b8897672edc646850b0ab215745fa8bb316f6002c5dc8551232e31048e4817717392ee65d98bf5176e142c0bb8c4d16f631045dc8051057e034c5f78c39178a2f945f48c4e97df00045decf9d178d2ee66658c2b19b52ece5fa8001191a142c63294531772306c5d991d317dd2ee65db801517720d6c5de4bb984a6095c62091e1177131962e5865b0cba15642ae85510482465c13182611952054a5fac6b70a9e05dc28586b700023d4c6694bb9800200dc39492430ee22ecc60692091815087e000821f18ca2fd45dc4cf385c2099265bcc0d04363042652d1c917392f4e7aa8bd2973b000401b9243183d04b60968ca51835012602480431739323600083b7077232da5edcbdb04c131360278016976f481c9104007800200546798c1b1832001c5b84b7580022dd46278c4d000e2eda5fcc001199632e45e3800717052e260008cd3077200046698cc5179a001c5c44afd80020df457e4bbd800232345de91d317f13f5611b82bc9857000401b91c50772002c7b687db1faa30ac92245458a861af42a286c0825b04b40958c1097a7306c0908bd2a393011c0228bd69857113c8ea421f843e08646154eb780d2018c21a4bdb8b964e82094c1291822047c5e94129823a04a45ed46e78d3a1b9c23d8eb69bf339a42898e6c8903120409741fd9bee09246fc8f2d03f932ae1d783b91955470634e82f88f631a3c24391bf091201447a187b08c8b08743224c95992a3b3a6b7ce731cda14347344d5fa03e38b2092c125025235ba092cdd1024a357a8d8d1b11b152dce243805116e546fe3218649091146ee0008bc71806474c6654e4d822a043c18b4d419c9a0fec2008d409e270994789825ea363408c0ef833f06824af44f251af8b4a4b2285ec241217946a61139244a34f129c252807ea34316742c14fbd86821a0c7de916e8b4b168c2d2519f83be26ba8cdc68327f1363e1628d8e9fd708bc78b4a5d8a263faa476c8ed14b9462e0cc848a933b26749a14d8f8bda37dc6fc85d2933b142c6c7899c80e701d4039518588262ad28c1ca89108620aa78ecf1d1e750e96270841f0749420620c85190fe21fbc7a5908085371a1414d4dd39ba6146289ec65f086e0e5c34287d1100a44f2787c4e91e1e0f8285fc419217d1bf638985fd0df9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4001886f000d002e29f842c8003001c2ab85590026000400a8c148003012400980070996001c0018017027a033c221800b000215642ae9453238608d42a88189174e465c5e083ad23be47846658c03178e023409381688093001c001864f0c8e1af47f886c08027002c00380030c9e191c2968544801703b40018007019e171409e800b07a201fc40b82350495002e00180070a72070400085cb0c8e2f640b8817b02fa27a40248cf719fa4f6c0b28201002625946678c91179232bc602831d024e113c06b90f5149e3c741c14007800600041be864f0cba17142ac855d000e04fc02980c3019a238c8f7806101a646cc12082331fea2e8c00591c51dfe060c65c8c7d17062f9c1f5911881a7000c00380c311c6018402985c511962f6432e82bd00020df42ab8c7d19b630eca1e82a5131e272a061c05301e6018602980070d723372029c003000e19740b8817b02fa030c00185350b8a191c35c86e101a5001e32785c50c8e01843608c1500a62f640798627000e3c8465c801706aa3da4601831d191d03ce63e836318cd03b6001865d02f605f4061cf0124450186001805300c21adc0618ccb19b6005c0768bb9031103b6000865d0aae09040bc8909187621dc5e340c38d6e17142e58631000e3c846658cb923a2319c06183590a1a323c37d8cd680c33374029c0030c8e014c29d817102f605f4024816500c1014e00185c50c8e1b84029817102f605f4069c04902ca1372029c0030a1605ec0be8b888093193c32a819d03322db2003c1cd0007000c076804904de03b4003865d024a0af4120800300921ad4029804f030601446588001006e0104026800b02521ca47eb80d300962e44096817501e504b60008037001604a43948ef304620d945bc412581da001c00180490d6a014c027818300a232c400080370082013400581290e523f5c9b880d3980e0144027804d0cba155c2ac91b305822f0c42d887110ea1dec4328c7f1bae2f2a029c053000e04b2029c053000e05d40bf80d3122e04945b54183830608a410e8c44830731fc10d8c54824b03b40038257043d034e029817f2445014e001804901da09bc00380ed23662f0c32e800300921ad4000837d0c9e17142ac855d23de014c0c2818b16f63bfc61d812518a2002c4b44053800e03b48d98bc30cba0b040c180d32506267480b805281a7060c26e80d30cba191c32d864f0aba156c5bf9301000e07b40d8821f975e304c1ab8c1083db027414e4183800603b425584a904e1012607680070c9e191c35f8bfb009201440258cc519660ff45d5404981da193c32380070d7e000c1ea8ce10306012466e41838cba3c0415e813b1f35012607690eb0306193c32380070d7e2fec2e286e1000615642ae855b03da129c09d84dd14ee2dfc02441ed81da193c32380070d7e000c1ea90a919c1060e076864f0c8e001c35f800307aa33840adc4ab2151001e00186b919ba087c076865d03063bb4120818b0006001c298815a800f001c0adc5c50c8e000c35c86e101da19740c18eed048207b40ad8e3c83db01a4069400780061ae407686470282193c254851d000d060e0768003028240fc87586b90d763c942e286470dc200041be8557179a30fc24f898f0556272a076c00301da1ae4a21415b89ba034c865818081db03b461340d38aba156c26e8b7f0301030e57680010aae2d0a029c65d0582034a003c0c3000d01260248001184e331461f8bcd1812320411085cd2339001e6628ce308022eaa001c053025a001c0ba8002800f014c60a800702b646f45fd944282b7014c60a865d1e0246dc00181771edd001e00180070002155c47b80168007000c029812d983e03ce1b28c7c8007014c60a80070aae1564001801585ea0c7a001c00300a630542c586470c9e1b040ad8627193a468c1e4801501e601241128001191a04b41628f6f03d2060c60c8c17016e0fac1b68c2900be4f2c8bb4183a44603ec6508b6a8093012412a8cd0802b014c001815b02fe3054323864f0d82189c8d1922301f62dac12a8015194232da00ac053182a191c32786c102b632741e486272346000c0bf922301f62dac12a8cd1191a04b4000801518322dc405b91ea802b014c60a86470c9e1b040ad8c9d0792189c8d1800302fe488c07d8b6b04aa33440008c8d025a00dc00a924282b7014ca2140f382fe000e0298c150c8e193c360800307ee0602001c0532886191c32780530d82305431382690cba3c048db8bc31eba162c0968007058a060c0018afd048a26b2001cc8d000200dc00a91d90b02056c06b80f30e9a3f5c3ba8003044225da001c0030e51060e2ab85591382270c4d389c5138e19ac79340d398323be44ce405380a6470c0c1823f030e07b4029800701a6470c2cb423f80a6087e0bf8bb883db07b45dc805283db087c0f68c1e843f323402991c3000e000401b8557002a034c35b81ed237a332c61d8cdb0256088c2b08939248507b60bf805282b730e42898c3681a7014c0bf8cdc80a7087c60f821f0316087c5db805301a608fc00a86b7000200dc1be864f0cb619542ab85590aba191c5bd81ed02b6405410086af046a373c2a88241053e465c8ef82be8d5f001c029823f0b2f514c265c62b08550afe3948fd70002332c5e3913517cd08fe66e821f858a001c02980d30aba156c26e8b7f0223) (ReplayFast.packedGroup 6 0x278c20787f716bd00fe38c89d5146e43045b2859f1fd21a343ae86c5243a40242518b5f007e2c921a3c20109b60d1c50384d703de0fa433a8ae50e321d7462c90e515b613f47ab83f7916a10a4422870287d3080426d8347140e135c4d683410d062b9462c9383086e43944248adb0f1613f4347933f215d0d1e10081ef09ae136c1a38a1d0e3217ec27893350fd221341f486750eba28c4649833b1e0a3ea21f4c71913f20fa41fb833b1f110fde38c9163192628441fb8a3087d33ea464985c514610d1e26d8201068e4b541f443f78eba167c7f484a3243a1b121f4c43b0d063ea49974347840207bc26b84db156e4b5438c8119068229c419889bd0cea1d7459c8347109630f46498b0b09be445442283f6868f0f6c2f393c720362cca190cf511471080610081ef25aa1c6447c91150b5a16bc2148b8719aa457461080fd1d1d080619081ef25aa1c6408c84d711f244541c185ad0b5e167c28f842900fe21141f4833b068e080434f43e9a68a4e341f4802b04250d1e21d8a0f265d0c8626b92d503de191c3338719023223e41c185a707b20c84319833314790c861998a6a840313c410042d7867e455a100c727064107be61284d709b6401c0f792d504022d0459e8ae5156e29c42f985db08660cfc1a7864f161610e43408f31109621243ff87ed0f960cc47bf82d7137a2ce431e827f068e4f7c599443389ae136c55b85db16822b9450e92b510961ee43f68415096e4bb43fb837d0b16171c59942d788720cc44de86e321722cca100d2d503de136c1008b6715fe2a3416b833f0866193c590443388761a0499742d789b607bc1008aff08764b545b38a3320d61a0c9974201a5aa07bc26b84db05ae1b9c2f9864f040210cc327871714ca0cfc67486308dcf0b5c96a81ef09b62a443ca909d101d0b5e26d92d503de135c80382d70dce10ec3858c5913f11c2e37384db09ae401c0f792d505ae3ea427886308dcf136c26b900703de4b5416b8fa9153e281c1ee85db0d064ad442587b927ee13c475e42d795222c0c5698795146e3f0421d83dd051210543738b250d1e3d5c9dc870b0f2e1f9c8dc814505ae18e47df8b650c0a16745af83810f1e162c45a86c50b0a19d490e42d78f1a0b5c33186730f02154c5af42d79eae1a3c27e88b50d820bfc22182d7018a4a9a385c68f082a176c3dc87f707da2d7c1be8673116a1b0484188628dcf10542fa85db07ba10ec9e684ed0cfb1f9c56487c3202110ce7c18aac84032a7c3828ada83df135c10081ef167e087c26b8ae3156a412c41b8ec308663c9450d44338bf645ba0f7c20109ae10cc33e81ef0c7e193e27e88250cbe1a7408a834f268a1b9a31fc3330c9e4dcc41b8ec31e76296a0f7ca7315722b9c8b9863f161a13f40f7854c8c7f199c9b9883d213a18fc4df9355167519f679284338402135c96a86610be6193c9b988371d86191c370833f231210cc79789ef0cfa28642ce8f39142d1b8695a89dc8cc30ccc53942018dc20804110465d866628ea100d42d0401196e1998a4a84031b84100866083df0d3c08a81ee84031b8432e93fd0cb60d3c78d814525ea06ec052904b106e3d9441f87ed0bb24f34100854d1e724bb4631914716351b9e5b7820d05f91b86792865da5aa0884a16865c8b3b19cc2ce85eb26d91ac6333871c8cbb197496a81df27f9197632e92d504430884357c333148908862f0833304411976a16865c8d3f0ccc51c465d89b6135c96a900727fa1974330c33314911976333843b20fe4dcc26f883f0a9a1ee4207926d0702339c2079373107e1ee4936837d107a19744c1908b06662a1483d83768cbb0ccc8418a848cb7137c83f4655860a087479f464f8cce191e1998a4c8c7f497c8878b350b164fea318cddb0fd221348bf45d38d1e2dbc18f45cd986633e22e5c5db0bbe2bca2e2c59f11f107be24381ef0379000600086e68b2f00048ad458180021ac22bcc0011f3d15760008fa08ab7000434f4559800238fa2abc00121b51546000919081bf000406f45458002310a29cc0011ac9132e000913a848f0004123449f8002303a074c00101d1090e000824288eb000423a448d800222da22ec00125f110c6000906487ef000481e438380024a6218fc00112350c2600091da856f000415b42e580020b9215cc00105710bd6000924685bf000485242d18002244a070c00101c10b160008efc858300042e942bf80021982152c4f11fc60a7621893ea84df13c47d58fe2847f1bb42bc833b224908ce78c917e846318049d1422d85d607ec35b82ba804b009401583e51069089678c8ffc84433d3c547421f866629ba100c1df15b907b6325912e830713bc64340d385ba034a0b4c70b22c902ae04a80aa82cb09d484b4153822a4342029c07b00a5005e08f801680271294009412d8c0a0b7a094c2dd10e5049639388130c720f7431f933b096103ce271848c81db1a24168406f825601ba069c22d0f59030e01a8b62811b19ac76d406184d23802029c07d0f3d0126276900e802f086c184401587663f1a009d1bf1e85002e3358ed0800f1a14445400381a20f443c440018002004c0318069000e002c001401380260004028804b195a2e941fe8cb88027000c00380010a6a013c034864f0b96196c7e291f92831001e0008051009a000c5ee815308ba013c2e591f88003)) (q (ReplayFast.packedGroup 6 0xede1de83b1076e11ce7178e291c4e11cc82d478f9a52344c6948cde8ef7227c68b4727854e454231ec21b043a394231ccdb91b5e14ac6dd460f867618f22f1c069220d16be2f185a710ba19cc38c90091fe648f47f7801f18922d622a6c4a10d1e1c642a688b50c921ccc36281cd0b5e18d4213842916d213f41fc45af89421c642a688b50cea1b1411c8e4d0e32153445a864909421a3c27e84888a9b13f42f885ad0b5e167c2508719039e15344228b868be3128427e830683c30164687844f1a99026e77481e11e2e026a2bbc31d17d5107640e87ab1ed5105e69182cf1a310fe601f8548860f0134802430587ba406a15ecf2124b901ae03592d5149d01ae15e8a01060a2bc40358aed256a212c3f688070d0617cc19889a725120ccc57784170dc618145748aeb0b1a15dc9cd83f9060d105e97083d9060f0cc44d382bd14020c14578806b15da4ad49a38adf10961f0c3dc85f3251213c439343058662269c33a877b060a1a2c31c86bc860b1dec98483050d2618e4934430595aa162c15e8a0100d62bb494488f311ea2bac2f88355067a1a2c93486b722360e5c4198e391cb620141828307103a183c20e84171e211dee0358aed0ebb4c240f242bd857a162c0358aed0eba2ba42c6877a8ebb0af42c5833105d6269a15ec331134e0a2c18682bd06a64c7c08686398e0e1d7215ecaf10662269c186828b00d63c0415e8269069e054c2b2871b0219159688585ed246d0af619889a705160af40f4806b15da0cfc94486111f32207431c87ab0aca40d4574478d997642b484e85ad228501ae1998331134e01ac577477ba21e2baa3aec33315dd1c2e347845c8dcf293c21d8a688d3f13f434f85030a0e137c38586e70bf61d74576833f20662af23aec33f22fe211c7a5875d15d2376c55d475d8bae17ec19f917f108e212c3e187b907be1c74393ca97082a404a38ecf4b26691b9e27e85030d3e2ca419f84df22fe212c283870b164e17ec3e187b90bae2b7c55883db082a0e04373470b8bf61c2c594833f22fe212c594833316562ac41ed91668e170cfc2fd871d0e162bb499b8f628e1717ec7b1884b108e3d2c1ef8fe30e151c7638e833f22fe211c7a583df0e4e4cd45774727867e3b1c0928a968e3b0c648718b4f07be3b1c576470ba2ce2a5a373d01107e11a7e27e850709be140c596833316a62bc41ef8fe30fce1ee4560928316a223b42fa87f70d3d1ac619889c88d3f3fdc5a346798bb64bb21d1c115052e0e8c418464f89420734327465d822a452232dc43f17523cf231fc4eb261a1fa48408361197918de1a182890aa619ac41488491e6116d679289ea88db4b5431f865b08da4d1c941865b221618dc2e98681156a13bc37788471e96136c81c446d8ba618dc31f865b0d023cc4885934709b611b47c18a9488db11b47c18ab088db211c7a5884b0fda17cc304829f1f6a11b410f880b0b6a1b8c71d446d90921f44274868108da10e43e588470d96154c335882705122cda32dc3310ba619c43408d9b132a01c44cc93f9133518fe03886370ba61a0451f84e90dde21243e88a3909263c8c1ca9283148a18fc1cb83768c7f1bbc42587ed0c0a418404d8a410b16175c9db463d828a003231bc33f25aa174c31b8071147e18f492e463780e20cfc96a85d3147e18dc31ec68109b228e49fc8a3c8c6f0cfc96a86370e26291231bc6e90c1217b479045d38b8a2ab4251871525aa171455684a30ba60cc451d4633984a128a2e9c679132d171696a865c834b06948a444a38ba62a943198aaf0c6e2ab494f85c51476128c1a79283215a444455581ff04222aa4a06858b0b1a329c5538ce5205918de199929f147518ce3198a3b0c520ccc5564633a626174e4cb85d3066e2ab22e9c997154a4b5451d8629155e128c19f834f0ba62a8c26c8499217e3bea314c7070559174e96a8a3b050619c48538a930e0e19bc21d8aaf094613941ba9045155117161a0833f13da3c9451d44a393da2a4c1998aad0ce2128c6cd8aa289470ccc556928315564ad4240c8471e964c32219cf7516910436145909d197604347bd43f783e6174a1a3c41917bd0bc62ec863684430bc4240421f88324612061c11d018507e60a2818282b7056c0f785330a3a14c40fc84d71e4a1284742834f043e088433083471542512c20a8ea4868f0d3c3339373107e20dc3f68f65279a2abc20a8f33221239a2110d42d0c7d087e10f8b3f16022c8c1a38ad0843f45f46f8835b1ce507e60ad81ef0a3a087c1fb816303f1087e61284d702b607bc250821f044210cc9fe84a1086619843338333149222e453344338be61ac4323869f0e0a196a110c4a1044228244fd8a13143e0d1e33388b8844312842f982210666277499989da844327ac4ff870513f9087e110821e82b70d1c254815b0e320d1c29886350d7626c21fbc157069206e21f4c39700910d1e38c803f068e1534214842716d21c641a386290a99091619b8244868f147c88a42c58bce0b1201fc1ef007e080634593ee807f136c26b8201068e2d0480381ef007e19d45698b030e321d741f48ddb279a137c59283f70a990fa638c86750eba2d94581843b146e0fa494f8a9087d31f94144908b0cd64f1c5af403f89b608041a38b0313aa19bc26b8b4108762b4c80381ef0e3200fc3db87e51bb64f3426f8b250a9a) (ReplayFast.packedGroup 6 0x41439f87411de602b402180c110f619d415a8df3006a47f409486bb19f238dc05182230e3d04a603e8dcb1c5e46d471485131c5a46541d440db820a01f46e582790e7e1d9c638812d026206c471a80991c4204a406d8e2f025604ca06dc0db121e11c417782be8267143c9a54131825a041403e8145014206ec22c822101b631c409482e708f615fc15f412d820a01f46e582790e861d2c6b3812320aa0a7c096845902664892096c07d1b9609e46b381230e861d2c82a829f020a015417688031c4246746f98f0d19463ba2082c07d1b9609e43a087610e861d2c04481051ace048c06b905506620522082c0a104be0d3c702807d1b9609e43a1877301323884060829f056a435c6f94103876601ba04cc07d0131030609c8055062d02c608e90e080fb01f471a819d033e097c060845b0262362403e8e35033a349402e80b1005604b41d58e2908c638bc0828fc48163013c02a8ba7018204c46c4807d1c6a064c6d480d9033a34940cf8045028e38bc09084631c520f141e483c31c5a38dc71380b1006e43543a1875724fa040c71082c71fd609920a3c07d1c6a06740d7410587a20ff471640c18262362403e8e35032636a406c80c11c5e04143ac8745033a34948f981d8818301f471a819f033a015409f81af0182033c0a340c180fa38d40ce81af00aa03040288ba6818301f471a819d1abd01f602a807d1c5e04fc0d08d2501822f845d18e2d040b0fec71441a1814201f471781a1035f0f441e38d5e834301545d380510b9901f603e8da902da07240d0407d8262362423080d9020a1d5477987610f5a33e403e819b1b7e34920d0c191031e34940988d8900aa359c2b78e2d019e1aa40a3ccd904bd01560d7813100a901d67d98fcc80ab362403a8da900aa0bfc0c8816d17c61c9c6b3407580aa01d404cc1a11b9501d602a81310f42362403a8d250336389416687551fae1d8403e8cf902f224c46b3407d9c4a04c46c480850aed01d602a81311b12047c3d0821500ea01f402e87ad19f2081471a819f1c4a0b343aa87591de6051c2168099082238b2102c1311b1238cc0bd8d670112047c15393b109da3aa20ecc7ad19f106860e081a0835f01540d0c2ff1361015671084651b9601540d08e2d047a028c11a8df300ea01f403c8b171c0a38cc10a81af024605fc6b341af817600d402387290ee205fc9048d668343015403e805d2119052e0b98da8814738dc02e83bf077638b47ef8e2680ab38842328dcb047a38dc67c80a300aa38d40d881ab1b1236a40a583c107760ed4239414b842a01d403e805d249610b471640559c4208f471b805507760ed47138e2906de01f41c54055842a388411e8e3700ea01f403c8b171c0a011c11a8df3006a11946e58cf90166068471780a300aa01743948ef31c660e9c6d481a302ea36240a58d6680ab372c08e812b024636247178d6703620b8c0d680db1c6a01542e68d24834304ac1e0850f2485028e71284651b9633e405982351be600d403a807d00f22c5c70281d9008e08f471b821500ba31c40518d89023a0b4c10187790efe1c7c3ad83c10776485c7178e27071a359a051c21500ea01f403c8b17047a08d46f98e0503b200d42328dcb19f238940518d25034236a40d7812b024638bc6b380db074e1cdc3be8203040a0b1c02a8d82874f47fc67c41af842a01d403e8079162e08f411a8df31c0a076401a84651b9638940518d25035e38d40598e3700ba0e9c3b581c70a1e144471793c31c590e9e023877d0e5a444c1018205078238a41638573074e38ba051c0b31c0a011c71b808301461d0c3be8203040a0b1c16985731b0636241d38e2f02564e3a232c1311b1208d46f9807500fa01e458b8e0508ca2fa46b347ad82fa38ca3d0c1311b12036406a87a11b511aa61e285cd880a38a2234c68f0d823b144104131832e065469284651ace04c4712818d033236a471a80d70112072c18e81490ec61d2c4988e21080210147168e29078a2c5c12f446582f638ca047c7650e8a435202ece3300ba07346e5405d80ba36240478303835a3a72047c1c100ba36240268d25011e36a418184651c5a147c29881bb007e0b8c4d8446582fe119428e84011c69119667c8fdd1c5d0c0e692808f0382142c44083031c5a100480f8e35246214749eb430380ba3624026851f0a6238d401f93d7080a04543cf408f80ba36240d18e9c80bb073471983031c5a14c4717851f1c6a11846e5811d0a1611946b380d51f9a1d4c3b381c700ba023a232c17502fe17346d44303860638cc0bf8cf9060607346e580bb023a38cc28581c70ece1da43a98ef308d248b471392311c521aa471a888708c91aa671981750a3a36a43548e2e88d338cc042846582ea36a2181c1cd1b9602ec719811d0a1631bc6358d6701aa0c0c67c81c71e121d9c3b4873f0ea63bcc7eb91c7242e237c21c82c70d120a0433787310f9247cc692804b007e124490f84508607359c06a81cd1b9602ec719850b18de31ac3db8e2f0a3a38d4402900d2452221c8cc8f0908ca11a471482810cde0f1c39887c908a2360410a83031c4205045ff87ac900b201471947b7839a372c719850b0f6e20160bb8da88f6f12446b380d5017648a4784845b08c61e7c9eb47ad880234923d0c16d1acd1e7e82d8e288217042c3b3479d813637ca3cbc25d1c09))) (q (q (ReplayFast.packedGroup 6 0xe5424882a3090a190c38541059dc23354058898d17da03dc3338244820717d41ed8415081503de2f085fb09d63ff441f80f58f721f0c57c80db8072400a060ccd520a502ce66a89d48163135c27c81cd25f605640c38185088e03fc962807b0a92151c38c8c72815b26344ea8083132202b40a789b4815b13ac2fd833f1ec6212c3e19153072a104ca0f806d139d02ae4ea85fb13220cfc04a808309ae26b44c684eb08263d8c42587b926d20fbc85089ca813326d451389ac81072fb44cf407d867e358203ac43b07ba415a02fc4e50fce212c37284b080bb07bc2a340558d3a1ccc24640318fce212c416401da1060bac1e786b522d100160028d1b003a05f46a9401d800a346c05680551a5a01446a2804f1a46013468c8065003a34445f48d1d006201746ba85691dc635642ba8c5f0b0e21d419b895e80bb007c034838f1a22013468c804f1a462fa468e80551a5a0abc84a4031800a346c018829f00b900c60268d19009e348c5f48d1d006235d202ec0511a8a34f41d7804d1a32046c67888df0e9a1d4439c87df0f1e21bc6a78463089e126a018cd3d009a346408d80d500aa34b40288d450abe01d41c380f4800b01446a2804f1a460704002805d1a3a35d42af807d19e24dc4688818b0bc634f41b68083043a086402f8d5900860fac6a5803108fe14c46a7408380a2351469e83af009a346402a8d2d225601d603a85c680fb017468e824106ce010a02ec05d1a2200149b8405d809e348c0268be91a3100160278d23009a346403e8d11000a378c05c804304822fa468e4005853e013468c807d1a22237c3a687391fae00cc08e81c100a235140278d23003e00143228d5901323474041872921f6013c69182190086015469680511a8a0904678878f00620172041c0511a8a007c1d7808281330a7c0268d1900fa344446f874d0eea013c86b8d2280fb0a7c0268d19023a015469680511a8a013c691801f00d20ad468e807d12d20ebc1c58d3c80fb378c0bf8d5280ab013c0268d19082e01f404c80ab00aa3442055c0ab015b05ec6a940ab86ca346a051c363008501f603e8099853e4dc41538d10810743ec69e407d80fa020c0268d19009e348c03e80990f26005a04cc0511a8a352c1d8804f009a105c4298d1908ce355c2318d4f1a46086c08f800511b63db468d8529112a108444640839a9601446a2804d009e0bfc1798d1908ce355c691821b023e1a4400b82f90f260a2c42888db033e346a03ec0511a8a013468c84631a9e01a4032845b08ce48146ab4055a18e041a018c3d3042a0ecc0188219042e34b40218d1d01a211dc68c846300aa113c8738d3c80ab0f4c06884771a32035468d80551fb100c61d98d1b024602ac018800504361ca43b8807d089e34f48738d1d0552464c2af915e80fb00140558d1b024600c43948ef321fe1cba03ac44f00bb1aec6a740558a16144c23f8d4a808701740218d25013238b464d80551c5e020c6c480431a4a01d46d481a91c6a118403e8dcb0a1e028c67c80b3020638a203ac0431a4a0264716807d1b96028c67c80551c5e020c6c4805d193638a423180751865026605180991de6015471780831b1201f46e580ad1b521ebc52e845b08c61e7a056c0551c5e0ef403e8dcb0a26028c67c80b3010636240218d25035238d4230806e8147028c0218d2500aa38bc0418d8908c238d40d980b081470154717807d1b96020c6c4811d015a1d4c3b380a30086349405f805d225a10aa056c0831b1201f40608dca8133020c6c4807d1b961d5404c80ad0183207c5d8814b1acd02b60418d890ed20154717807d1b9604740218d2500ba118c7148c9b014738b405d924c813301f46e58cf901661da402a8e2f0106362408e80431a4a071c03ac50f0145015603e8dcb0086349403a80551c5a1444051405580fa010c692805517c204ec0a08e2108b2359c0218d2500ba06cc71a8c9b010636247148467054e4ec203ac0831b12010c692805500ea38b45f0813b0282359c7108099089a485c71282cf0f2d02660418d891ace035471087551fae486203ac07d1b96020c6c4811d017602646b380750106362404c8d6700fa372c05d80431a4a03040d38e2506be38840a080ad1c6a047402e84671c52071c1e3810a818302b471a80831b1202646b3807d1b9602ec02e8da9201a466444392291c52116c1e38e3d06023882056c0831b1201f46e580bb023a01140218d2500aa01740d481b3076e36a471280f706be4664914876d1c420b1c169845b0d763b340a08e051c6e2e8c161879c813301f46e580431a4a0264051ce3503663a7204cc0431a4a01f46e580991b52069c74e4099827601f46e580831b12047402e809919f230cc39a845b07d6339471340998086349402a80bf17460812041c07d1b96010c1818d24808701f46e580431b5202c40d18d89035638d405180ad00ba38cc0ba81771ace33e404184011c5a0f4404c8e3d08b63f348d68754816301f474e8dca8147010c6d4807d1b96028c71a81ab1d39028e03e8dcb1c5e04ac28780431b5238cc0bb8cc119f1010e0a2807d1b9602846378c6b04f21d0c3a0874b0eae1d8408281ff01b636240da811d176202c419d86890086359c87c90550e7a3652021c04301330264710404380fa372c13c87430eae036c6c480b1058e2ec422d80d9023a) (ReplayFast.packedGroup 6 0x24ba092c95d083224f202ac1d9072e1a2420c81bb0091006600c801f06520152083c107024a1c1c0d380150ce241f446e896b1282007c03484d90dba24bc47f838b065e4fe44a8867f23422d220d3c0150e0e069c33881bf082a23420dfc9490be623441ed85ed1b3601ac49290ab00623fdc49d41a78e0e106400384df034e06fc2fa867109be366c0f088c9119e120437841e18ce241f46cd85ed0bb607e412785f504d24e740e388190fda3b0c0188f75125506fe2fa867109be06fc2ed907d1b3607e40f08269273a4b543f68031116107e61ed809502ee05f41f9936f0f660cec84841e18bda093a0dfc46d1152140c79288c9119e466c44641a78ce223941ed85f51b36241c49b930d11ae1f9c7fb8958824b041c00a800712ce2514092942112be141449981a70a0e24744bc84931205069e20f88e0824b005438d4107802a001c389870d120625cc4a284df00a201b44af8f7510961ee400f806911c20e2c42e936912a90056003801500b2137c38a8719020e259c09284f9125d04967ba8847107623fa083c10709be13e449985f70cfe23847a28902820f176426f8f75108e1c8442587ed003e041c976812525c641d446a4125866e217a083c58d0b16137c19b85d9020e069c27a81af05d6217c0928868835f0194031806700d223ec4a98926834f0cdc43382eb1221041e2c6858b1eea0cdc42587c3072e18ec42f82eb11a9016638781a6802b001c0e387150e32257c4ae85d909be23f44a984f91255001e003870f000e01440268015037e016427381af090e041c48541af837e139c935875d035d0166003801500b206fc0f081f9083208140f28695261e085610d8932840b0144745804b1a9201343bd84871a9a0484231890b21de05646d841f980ca01440258069125e1a5425681bb1a9907863868006837f2494083c159037d0056003801509c613b4984890c802b001ca10805900a2012c0f080151a9a041c20c8e8b17be1ad447e82150409041e93589670d6a23fc333895312c23c7c2ea913912a1005602c800703f20784028804d0922121c00a870d12310056028804b00b201342488487123a041c0039421122a1dec20c85d91d16254c10a8015040a343c35b817b1bc907e60f0804b00a201343bd845b03f210640f288a51d1507e60f0843d08b650849e687e50fa21c344ae83970d0a06ec23541e1928a49ac0ecc06b0cee25020dfc355037d001e02c81e1000e07640fc82171ad24ccc035421789da252422d806500a2012c03484ad1326241a0fcc1d900b2078400381f91292248427183070922241c33389611e3e2f3c4ac837d117907e602c81e1000e07e4028942d123223a403690670cfe24520fcc1e100b2001c2788051009e01341838f4d0d6a1a3c35c8385283210dc32f8ec905f21a0c33f889a83b301640f0800700a201340ec927f12423d442e241d983c2069c27683df0096013479d88471e9607348c781b6800f0f7c025804d12e6001c10b891d0e32259c0e681f9036d001e4818973128a001c98693f9123a1a3c3f48683283232f40ec88a0800f25cc27883df00a23cec21e88471e9612e40a281bf06761c6c003806d12bd078602c8221126601440258903043225140f081068443088411e927711e108f6110823d00d60864478423d8a160194028804b009a01a448388e9095a13ac6a6877b1192118c810422180ca014402580690cce0884285810703c224dc275823d121612b44c9423d80a2013c02683070d1e1ad435c9419070a081421b865f125647048228215112638341648e4483c3007c034838b24ee078427584e71241078603480650a1612b4028804b009a07840bd8175036d08861108949124a49dc4868f3b108e1c8482588d08443012c0268219039a06dc0ab821b866622c210cc04b009a07349d7421780a2013493f41d986760ca202cc71500b21c4c0ec4215809e012c2ba8d2107fa3842102c05100963a546aa83fd1d450766028804f0e0e25244b58419038e258c0ec8e111d160e5c2ba89211d461ad418341d989ce138c49093a5126d071e34689b6835f246434a892e80b31c543898051009e007c025804d00d219c40d781c724ee1a3c183941909221ad435c84370cbe0be41c58059205a23dc0ec888f18b223c20ecc1d9119e0e0449441d98ae2316444641c780960144026877b00ca01a42568d4d038e06ec20c8d491d16118c20188e91b36242c251805f0c7e452a0e3c06b121a366c340826f124906ee48c849311fd06be27584f309e2243493b8924834f077c48341a1861a297a0a5c051009e17f47ca41478bea4e7a098c4e31ee1041e6a087108163188c16040ad86e6420a055c67517020afa04cc66f1d81023e04780b11319023e770850b013210ac0474099820a041c198887d135a267c05589b501322a1c4ea856b139502ae0828503029e49ac055408f820a04b4083850b095e13ac0988159015a1c6c6da8ea5063a39a40d881b3033e36746a58de71b2a185c04740ad820a041c2858331015a02ae055928a826744142ad4099866202644cf41318826041c1988082825b03044ea41298f861ddc41583768247124c52b410b9512295a083c1050162263452381071dc22a42083c15914ae13ac2fd83db0826289c5328503020e3d8419d83a31f51041e21f884b109a1f0c39184070a2a)) (q (ReplayFast.packedGroup 6 0x2e1a03fc005170901d60028b8080d300143c44067800a2dfa031c00516f901660028b7680ab00145b74051800a2da2026c00516b1012e0028816805b00140164041800a01fa00fc5f31d11006608e812b1b3d003627486e907c210ca003c5d727690016003800d00aa0014006800700320144020891d11d2007c025804d09be14b427c81b512160cec86240518be2001a020c007001a0014020804b009a150c29581b6808301442f2804080a34e9c0034019800a001c02885250a56147c00c4051801a012c02681b7003e13cc00380050a7e150c028804d1d5a505c74b4055839a4e52027cb550dd501060318069085d0036006804109f2003400280410a3e013c0ab81071161013e002800d0082147c29581ab02ae13f400f8055003e0cfc738404182ae05640068145003e013c02c821509be019c461834b0fc6010445f93f506ee052c4444067867e32f43f4928080b322cc1998944809f0164002400d801a05c4027819100a2012c7378e5d080a34c2027c01f02b2055c19d8051009e0d0419f888911623ca402acf83115d003600f8051009a4aec0ac81570676003426a88b1090e22bc340888a801b4aec0ac8145000a015400684db00b34a0c75b400d8676007c0028051009a022c0068531090e019c02c4055a5760cec00f807500aa0444006808a8223015400f8051009a022c93f879900b1015602a800480eb4aec19d801f000a018c027804b009a01a40838075001a044492e81251c2a36846a88deb023a0024718862b08690496278801e8223007c3418289064a16fc2789078801b0cec1998945001a240a083c33110d2442c045c333126501d603a801f09e23aba03ac01f000a0144026853d090e019c02c83312216219a033c68110190166199891c803f007c02c8006803f001c9d58007034e0014003801f0a4a147c27e80191241007e4b9801f120e001c025804d043206dc49b81451e36239202ac06300d21264217401f839a001a00dc5df00e90066028804d1b89001e088800580a2012c003805500ce006400d801f12923bac20c80050a0601447468921072e071c4b14005800e015403380510096007c77584df0036252400c8419020e001449b850908b600e468488e50bb62b24750843b02fe43cc6bd401f800e007c09288e10bda3cac470401f803e001c02a8067003250b409288ce803f001c02a80670032049400f805100963bac00d800511a210646618e8d0806022c75084d9097e238446485951e7a1712045c4df0be6012c002804f0b9e12f4131925d04d223842ec808b0c250496003805500ce00642ed804b000a0144775801f07b6105426f8cc301160494799408b8be61b2c40d881910223b0c04581dd256a45fc7ba820b067e1df43954125800e01440258eeb009e09a412f819f06ce377a032c58f1bfd006e003805500ce006400d8065039a4b542a7833309a9019626b812500a2012c4728907126e019483f412589ae0ccca1692d51161006e00c801b09b6135c4b988e1120624cc0928269035d0496027804b1dea257c33f826e80370064025800500a2013c092925d11c2176c0d782691dea097c4af833b0dda10544258e8d0fda006c97641af8be601440258eeb1e66137c40c8ec322de3dd44508d6d12bd049692e8972803304944b38019034f136c92e4019928204944b386d112d6014402585fb09d63bac0d3892f0a1219c446e88ff1e8a15c46b0868309220cec00c889c834f136492e4125866622fc19b8157211e21e2033c007024a0144025800506aa019a092c33b0da60bdc7a086070581041e025800500a201343e28d9680cf39a41fe8e5e80cb137c7754055800e445200fc04b000a01440278e0f07fa384a00dc3fd0aea384a00ac3fd1d41001e032806300a2007c0338069000e137c00a81070db2006c38d806d00aa0cec0d381af1ec2211c1c5872110ba41d4092892712ae23520d7c4df126e230447241a786760144036801f00d20e2c42e812509be140c0d781a7122a23f446c8a87129906be490890711ca2a1c4ac41a79eea433c42688fb11aa2f444884125929224f40358e2b0cce3d6202ac007002a041c00d80550db21c6c0e0805100da137c00f8069024a140c1c5885d034e252447286db12b1069e0d3806b11d23c7446441a78cce069c49e88d1044a3dd20d3c93509461b6c488412580a201b426f8125034e0ccc7c488c6834f19fc1998f89116241c4456412586663e241bb405580a21b6438d806d26de05640ab93e1028a137c0208333118d01061998f750fc622c200dc0070a0a1c3400386f50df650843698107002a137c03280670a0e049435b81a7058e0c5c02a801b1282257449780411231006e00d801f00d217642fa8449056e0e2c2e381af20ea395441f87ed06b2184a0d3c00709be005408386fb0e1a141c09286ad0dea018c0268069034e224c8a4908505be21a419a88b0834f508402681a712ba245449e889b05e245243348874834f01340d3889122920cdc43341a780c601340348041112a452484282df10d60cd44594041872e1a142fc83df00823e9c9e680490fce1fa424b84950f86201c4208407106641d420c841b043a215c2cc4125a84201447d78125113a224444d8895112637d41cb843d01e63962092d421009e01341658055824a069c02a8919083224320d3c9250832) (q (ReplayFast.packedGroup 6 0xb8c008821f1dba1c5410483df001a4ad44238f4b10960a2419f85f30bda02d421d84b1066213944cd8ff7060a270205ac5f3209e1a0c95a88490f160b6442587ed0f7203cc03585db22e20fb41f984e51f2e43348aa939d077602d4095865521690826008828505c60a1a017ccbd1f2e4334104802e850f0cfc10f8edd0e2a00342f986e9050e11b44b283dd0c62413c19889a2850f0cfc006845b050e03cc03583dd0bb6256c2728cbd005e145428c82098fd21eec09583c10936071425a92db04121f5a143c00d067e0a1c14ec70119790a1e304842b067e1a7c143834f13e243a43184287867e13c4732428580223b7438a8d770019087e3ee85ed001a17cc2ed821f0506212c3dc87ed273a09a4127809515f10a0e2f9822d867e34ea10fcedd0e2a0cc44dc401185c6004476e871514d2003451e841f0be608b41ed821e845b28f4534841f0c121fcc42586e1069e10ac2758a2f1eea36341bb86b7221d087e135800d0bda406c7fb8a6a802317b476e8715001a17cc00880f300d60f742ed841f0287017c3dc87ed07e603d6861939c802313c476e8715001a17cc0088377087617cc1ef8f4909623d2c3df826f0816101c341839501ea35b44eb40f58bb600e456440118876155433f8f751e8a212442388a3114e26144be8f4b050a0a1c259801109610036038800d250618a417692d516522af45a88aed21c613c414e8dda813305fc945400da5060032027d3c514b1003631486d105de0bdc027800d01e62c0407a8cbd0fd24e2421b8ad90132172c771868f25aa295419889ab045a420c971817f01fa34bc1c4821881eb0cec19f8f8914a9026658085fb01ea00c2006c04f05ee142c176800d1bb640e2006c00d009e1fa404c8ad1043e32f204cc7e70bda0c12006c04f05ee026422d800d1e160bc204cc04f01321b440a18b230d1e4b5454782a1009e1a3c04c850b0b3a0a0c5a442a1a1320cc44e942838aaa0bbc027809905ee2b446ed87e525aa2a3c76e8a3505121a1c4be89d303f608b484192e302fe0dc41cc92e08287013c04c82f70a160bb40a1821f197a1fa481c421f86760cfc7c48a448287376c6b087e906760d0419f884d1f123dd44f2925f028502665ae8ac31ac20cec19f8f891501003602782f708b60bc46ed87e9109a116c285809916ba4fd400683751451026676e8ddb0fd22134249845b0a1617b4169809913a64fd4006837512fd02666ed87e509261b34285866f206e43241be80ef20f6160c5a486b50d6e0a8404c404f85ee142c176826b167e087c1418b311dc6013c58484930d021bbc42487cb060e0b4e116908301de2eb2141c50b05da2cfc10f8ab504d60bdc2f682e70d96205210fc33b067e3e24537404f8a160bb417b842b043e3b74181868f0ce217b4368859d0d1e2cfc2fd821f0a1609ac5a48f750cfe212c426804f100e1c8c24882d30a320c7421b865f015a26ec3378c95208a0a0c537431d967e17ec3ea82bf0916286c13f810106ca3ef2181c68f06060074183c9bb06624b545374303956a09ac5988c89070239f217bc4eb05ed0be61c087ff0f7242ec76f83ee85ef142c17684e3167d0bc62368ad085df142c15e42ed89b20af2173c5bb0b7e3d8c80d884a857b17b415e42e38ce2366a16fc68d0b3903ce1778a9f05ce03cc550860905c60b7c9488a9925aa28e417685a9066226549c8914f03f61adc9a9821885c70b9c0798aa10be620641718ec305ee28e216fd2d501e62a841778a9f05ce28e416f939b00e2106403542ef85e20bba17bd16f0b690bc619982f081e703cc3148a9e81e70b9c36c930915261824612806b085610641aa833314721a6c13584dd087a03cc73142f382b20b0a173ca9d25aa0b9c51c42f1a53e28e2177c33713290b8e19f88191d8645fc177807105c50bbe275806a85db17b462d806b067e2a743388d9b04d634dc42587ed05be0cc44ca82eb15324a449db42df8b160b7c54d82e7153a163454c82eb06622652173c33325062a7a16fc2df153a1bf417142df85be0b8e1998a9e85bf1a342c5833f0ce21814887858513d607fc1449189109221343c587231e7e0bfc7c586c30e2a12449c3806a85a70e54918914d0f8d09ae135826d17e62b92135c26b04da01c4572426da5aa191a135cc9905a62b9c571806b152a107c96a8a4d066226942f9833f04d627fc275834f061a43342158d8c84d7176c20f92d5149a0cc44d285f311d623bc8c48289109621343f68723273a4554371836704d609b41b18ae10a363c3c7de8591216d0b4e96a8a4d0c520ccc57242cd8a4214dc29d853300b902ae0709126800b0014055405d800a0172165c00507f10b26002864e8587001432d41ef800a07ba01fc005007d0b0600283f682b700140ad4025800a0092154c0051cf5000e0028002854f00148ae4295800a3fc2138c005235d091600285a4847b00148d34225800a45620b5c00502d508860028618843b00146104167800a059a10dc005215108660028270842f001439d4215800a391a0e7c005039d082e00288e2840b001422141f9800a31d20fac0050e0507860028ba883bb00145d341d9800a07d20e3c005065906fe002856a837700145cf41b5800a0a520d7c0051209069e0028b9a82e300145cc414b800a2e52092c005172504460028b8e820f00145c6408b800a) (ReplayFast.packedGroup 6 0xddc8c489f48043175c30488ed00ea129434786c30b161074308400f8bb64e7440d8f4b02ee0b6459a8fa31bb5002e31485ed00220bec26d9347001a42b4007891f057607a40fd800b004211b4017807d1f9603e203ec5db083e013c7da90bb011a1fe45058a5b1d864622027c41f0be609ac1ee80b500bd00be23685f31f4603e4017826b0e0a2b5a017c41f0be63ed458393e7141900860058011001e3c0413f82bb03f600342f682fb09b618a48569347004200bc59a8af7168e2c6c7d19025083e17a2017c00d002217b417d93470c52182426d90ad001e0aec0f481fb1e0209fc00580210bb6247c169841f05b209ac56e84e1074a070421585091bc9008626d80f3155e0af44fd8ac71572124c34485530cd6138495b87f12709002e008800f057607ec0f48f01001a18242f682fb09b618a49a3800b01e600845638ab9158219ac47685f517be3f242488f028043004400580f3001e3c0413f82bb03f600342f682fb09b642b49a385f30042154c335802f13e22ac4341932d22dd00be008800b01e64d1c2f682fb09b60034856800f123e3c0415d81fb0042175c13f81e9005e27bc018863f25b100be33585d70aa61b2c34185b7147a46244258849109a1ffc41487230ace112c9c3402181e62aec4f9919b1565002e008800f057607ec48f800d0bda0bec26d90ad268e002c0278093004209ac5018a5107ba0d0c017402180224d1c2f682fb09b642b4007891f057607ec005804f012600844f0807d142d00860068011268e17b417d84db0c1242b4007891f1e020aec0fd800b0be6013c049841f05421a0c9f28a6b2312212c3f6939d004210ac030409380d62884593868304dd013e006800b0be6004400782bb03f607a448f85ed05f6136c8569347009e01ac17390bb067e1fe47618f63231243a2027c5f30bb6107c027826b07ba050a027c41f0be642ec1c088010f561eec40e80f507dd002e0068011001e0aec0fd81e91e02247c30485ed05f6136c31490ad05424d1c005841f009e09ac010842b1b16371c27182411bca06ac0c0404f801a17b4008934705f6136c31482a1215a003c48f8f01057607a40fd800b009e2cd485d88010f764da2027c41f0bb609fc0f48609011a28b4542833d0042013c0a28181048210ac6e3404f87ba386c3f387eb0f360c942dd80b48043197c32981dd094a4bdc1e4918b0545002e13f806b14fa2cb4512804f168e1b3c21d8305128605142a9866b00161e0404a818109221a1c0ee92f70b462d32007c00d002217b484f82fb09b618a485693470da20bfc00781e903f607cc0f1802102ba024c160855100aa0274176826905c601ac53e8b2d144a013c5a3833d060a05143d1818103820daa171c09d0bb6107c17782e304d50bbe20f809d05de287c5398b3505f20cf43d1836b038239fa177c41f013a176c171c155030217d427182e285db027412742c1801a17cc2f6801105f6136c84f93470da2154421b8055013a093c13482c1273a207440d88190f563d2c761938904d61b8485d9189142d0b0603582e705821a0c50a8a2121d229fa173c5f314ea29a44ef8305109645ba160c33f1e62452c4254093801a00442f6909f05f6136c007802102ba07ec0f181f3215a4d1c36880f305ce1b2c2a8843700aa0274127809313e228fc55d86830c6d024e07980930d06275c4f7821f867e0a72049c6cb01e6024c4f78a3d0c6e2aca049c09d09ca204c4238f4b043e12c40a283d90612024a0aed08f02ba0b02173c6d1002217b484f8629001a0bec26d800f03e607ec0f18021268e2ae456084e3158e175c2a88055013a093c134809d158218240aa88ed030217d4171c1c11ba50b669e0808d0016124c58642d38aa601ac53e8a25162a2c1485d866b0d9e1a2414492d082ef09ac8128adc81f301ac15e81770bb60b4c1ee8a7f01f10b4e5968b27142a19ac2b38f7727e905de03582bd070205dc59342bd88da2b020bbc38107ba03e65a393dd161d00862f68011213e0bec26d86b9001e07ec0f18629268e0a7c00686090db21b4421589650a1201d46bc8e9b024e05dc13580f301f2176c3a7878506720c648568551204610dc0108fb1159202542a2824e82ef14244b2844f1cfa47942a840758c1223b420a846c801f18a42f6801105f6136c84f9347053e003477682911fb60a2c35c86b7062a092c1288219013a05f40bb8075001e3d2415e860907360a8c20c869e801f182400782bd07360a8c34f8a7d14d21b9c62c89de801f003c15ec1170a123b9a007c65f0ca6182422d839b20ba0a8c2458ed9036210ac15e800f06b63572007c2d3001e0d6c6de42d386b63702007d0d70ede1dd43a6800f20aa46940938de0801f36cc0078dac857b35c47048e671cc237ec6ea8127038a163a150c01103ee0a8418982ba854300442f682fb03ee3de210fc4b3096a0f740794011a5aa0042027c06b168e24fc56040118c52013c008821f09b6497483e916122e5087e0278011001a182415e84d914e60cc44df404f8c523b7438a8011009e1ac410f404f8c5200440278a4906622682027c04f0bda0034143c41f07ba17d498680b50fcd013e3148011009d0a16986920d028d087e2f6862914b229f40ef93a6805f176c2f9904f09ca107c6b0802e8413443c35b8986816b1fb43dc85db07e6430c3094011850a))))) (q (q (q (ReplayFast.packedGroup 6 0x40c2758a9119aa412c3a492cd14a1030606d881b0bea107c6618cc70bb6030473483db0636204206dc2691e65030620f8cc904d2095c12c8d4b012600e42ac83d90182206c2fa939c8183107c2ed87b507e502d6018800b04ea10ac134860726120d5477080b501822adc5678aad07be138c21e85f50832036c0a386150baa480c2c58f710fce103434585831596416c82e40db956e206c7a593cc8183181c134841307b603045908b3d09ce225c812843d16c21f9c7b286931f0e1ee43e187ef0a32036c2d98ac9007210241ca93190b121adc12a8c8a81b70f6c2099003080e00e41ca83f320c2177c5ad40c18826176c2fa81471036206441187b50f7a1c8c06084e301b64b6a060cb0b15122b9205ad2d5016a02cc9848633016f165407940b58d5e02ce1998020806309d496a803125aa002c13a842b04d22afc5a78a7b269e3ccc2ed86cf0bea0f6c40d8f4b016a330c408831b01660d5473440b58e364c247708b13279a2caa059d2d5001609d413480b300622afc5a78a7b16a63ccc2f9833f103239a4761916f0b8100c61998a79147e00c403540b384ea3da4199934e81273614684409187b617d42ed87b90f86036c1f9408d8c0a08446b6935104ce0e8405381b4810f1a3ca2340858942017203ec4470059018613a834f049a3c349c6405f818202ca00dc061010a006c336807d08760e0402f808d08a2124419780871bb6137c70d81451eba0a4c0488092812f0734165409380162d4c0e6879505950246042807d003610ec336838100be023422b82ab0c5d023600583810bbe0f7421d858b0cda154c36687cd0f921f2c3ff87b920363d9441e90bb07ea170c2f38e1b03d202540a282491eba0cac13f865305261cc41298585011a16343438a34811b412c5b240858036002c0428f36810f0e0433687e70fca1ffc3e590bb0556115a042c00b00360c6419a812c80bf017c03ec01b00fa4b54524407d80160cd4569405f80be018203ac2030efe21b2030c01b00160cdc581405f8876006c33685530d9a0f744a388991d7614bc04887f910020ef42868f650f9e386c4a5807d010a03c402f87db0eca127422f94010291017e05b805e8037157c4d089af07ba273400d89471d76024405b87f910023d943e78e1b129601f404290550e9a017e39c80968037268402f89af00c2157c4e6883f0bbe412c00d89d480c326bc2ef838107ba1ffc3dc90bb07da0fd411180b700ea021c87e806080eb26bc1c085df0f720f741f680750aa60ffc641407d88760e044a5812708a101d62ef89af07020f7443f88830aa6376c44c904314fe1f9c3f287e90b16088c1e087b90f9621041f683f51296103c05b81270e521dc40308c83098e17bc4e9807520ea275203ac1690bca18b2030c1db03d5017e4d089af065e272200dc9af07020f7426d919f039a006c26f8ddb20861f9c24887b90c16153a00dc5490a961244207801a80af017c156404f883219fc2758a6c8043008402780570c524c24532806102462a340f2941514c9018615680210c12017a02bc021055a015c02fc70d0e0e2a3202bc2ad0dea137c02780210c0e015c280862914ca04a43f9810a80af0ab4383802114e2015c9848a6480af013c15686fb0dea137c30390250fce1ddc4b78376809f008461282ad0e0e29ea018c5e120963ce441f8a750f721fb433984b725da0df402b4021984a00c4010931c80630ab4386868b0062137c98340318d164c1c01080312612298a018c2ad0df64c2401086070bea3b8452d94250f7e206c801939d014209a4132402f887e057c002402180423094156860706aa1c3477093db1ed210ac26f86d909ba398c2b6835b0d72146474c87f1092650941364021984a0ab43868a790d16181c1aa8ee1260e29a426f896f279a45141bb4011854e01ec110400f882620ac4218514801b17e4206400b8bda003400882fb268e136c314800b02f6003c623802101e60c340178ac71572175c5608609085623b40308284805f003c008802120de11b2010c00f001a18242f6801105f6136c3148c47005e002c0bd80ef0da210ac186804f004200c45a3404f95e200c620f834f1b1500be00685f30bb617b400882fb0016136c9a3802f04d601ac1ee841f00be1fb430982690ac900be00780110da2157421b802f001a17cc2ed85ed05f6002c0bf8175211e136c9a3824f1c7609a4309881b10321fb47a58ec3009e00c4593404fa7120a0c535402f801e004400580ef0da200861c0866b213615740f4843725dd003e2f6801105f6002c0bf8175211e05ec07e862909b64d1c33a800d0da2093c128826904e608640f481fb056a01d42ed802f001e17cc02790bb00421eac979404f809e01aa007c1fb03d21824476807d04d62bc41ee85f509c602d400787e70d1e3e3c21b857880fb42ec40087bb0fed00be00680110cea4d1c2f682fb09b618a400580fd02f605d4847817f049e09cc10c825103d207ec15a8075005e2d1c59a828715ed00be00885ed05f6002c0bf825103f6003426d8e3b0cea4d1c31480fd02f605d4847824f04e608640f482b500ea176c13486d10be600bc309868f103620642bc8f4b1d8610dc8b78a212712285a03ac0f300ea27cc5598ac723362aea03ac0f304d2182421585d70cd600846c5825904a609c42fa86131f9220642c68ec3159a) (ReplayFast.packedGroup 6 0x2c5b042ef80162602173c00b13a90b9600589b485c7002c4de42dd8016273a16dc00b09b90b660058ace85af002c55b42d3801627e2161c00b133d0b060058a46857b002c56542b380162cca155c00b15890a8e0058a828543002c503429b80162bd214cc00b15fd0a4e0058ada84c3002c4d640ab8016295a028cee100161ab435186d501560144074871b02b207340c2408f8016023a12fc39b22f5014602886b70461014638c826100a201cc216405184c218ac3568051018a0a4c38582dd05b6097a149c26100a2033c06280cb0622186c31587190e1a1b5435686b902ce0a4c1728cf304bd0a4e22384c327a1098638c870d001630b438d83cb10ba186c31582931e1a0982149c62118d104b694588f9025a445204cc30d0132428a100c379088e0802127c5091c0d026604c8923049e12b413a85e70c024362127c30d0f1a1c3434885e70cea1b0c0b3862702f2093a143c70f09f50a16999902284c30d3c130428382f605b42684155811a0dda02ac34f1eb6083402a8155014e2c72116c3011c9101ee116807a84e33a7c37d8e6284db13040f041c7826a132a093c4390cd6049a0b0c2d720bd01660e3934d02c212f402c40078b1a3aec3fd800684cf153405a425b99f6390a00fc68109e6007a12cc69922da083c5cb42578e32057212ac68507d109461ee84551e35093634782c2846f0554972422d85fe0d946e1407b9b860d6c6e6407783b2133a016c5a300f601dc3028db704e20e74107802c8457033c9b14221a04a13843f0420589c629ca100c3e7005901c61158a29040a28ac1008a0d00e228b42ff87091e8d08161108a2d040228341158a290a9a0812110c20126122832102c22114410806501800b1456199c1008493040a3f3c4f9420589ce08065108205142e08ac514822d040228b2116c22b145208b46298a2a845b4ccc5014205944208ac51484d725f627cc32486510dbe40a45158a2d040a4d92115c071145a08ac3148a2a845708ac0388a2d0a0e283427f8a210b2a280a115c071255e28b2038c071001628ac199929f13c101c60388a210442002c515407192f60cdc0388a2a844327cc07b82058cce280a05ac4a1016907e602081f91fa9080e33a909d0c4a20220fec1f50c69062621c882b072e124c3e0416b8e3205dc362405d869201720b1ce3106c6392a07cc13d18bd017607c805c82af368470a82cf1c9503e60b7832a80bb05ac02e80f90956058c0c4854102ae061a0c4c05d01f212ac0b18f2522f209240fe818881f301741019275064e4d5c07c82031e4a45e412481fd0e3606260ab8f5d03120acc094420381f213720fed29f18bd058e29a816302ae4a7c9e841e38a6a056a074c2cd0e350286102804280bb45e412480e903c63b3c7ae819122f2092407481e31eba02849ab80f900ba05844308fba81d34d5c05080e903fa017419380f90e3626c2074c24905323c140748ece83fb06441249131211e3d74074c1fd046e4bda050c32726ae03e405080e904061b142a1871a840709248bc80e903c63b3c0c88f5c82671a3477440e9814203a497b822081d34d5c8bc82490dae078c7ae8133040603a4894818a840715242154133a2f209240f18f5d26ae03e40f7820281434d5c215824926ae45e411b83d30b621a3405081ef0a9204cc32f822182ae3d72099c2370dae0c7c09940a187a608dc050420586c6394a101c16109b904e609c856283db139c2718b0883d707bc2a741db87560f5a0e2d08f068a40fa0bbc719039a0574214842700a200fc0bb82ca836b179c12841a989f2152a0bbc601043a05dc11c822f04c606cc7b34177a0a206140d481ab1f2505a6629853502b61474935853109221c642a6817709ae05a45a08b0315a62c9421d8f8f20861f945af87d122d60a6c5b241698a9a1c6424884ab095214c429a815b02ee135c0b481b504362a2a0b4c49121ca1a040b4826b01e63e3c3f287d108d60e5403683e915f505a6872849104362a2c31a858b0b3e1f4c0b441b59616174c56d9043163105de0bb853502b6153426b8ce882ef14d40ad851d24d6153459284d709da2d020bacde909a505a659c8b5720862b2a0aec15d0a9d02d60e684fd0169057e291851d0a3e14840aed11503dd05262c492950b09051e1c0837f21b9050e222837a825b032c10241298c963ae2008c6750021049e3679116805f1b54017412386821952085c3191f8102361a7808c810b153404241058db2041204dc22b013503e636b8d8e80a701dc02940f58ca244f2078c1810dee062a00dcb5f00362d0206dc1ed0c96194c10586be81830bd4894406f81760ef403740b583de1522050c1cf24e5024e1e8853f1f8901961e8910280030c34000403184ea10ac00592d5006202d438d80650142024c5478a8d01ee199c52a4093801609d41998b6709d6104c19f8ea51cd2094c12b819f0356384c6a580931bce36d412082791bfe1d0c198877321ad028600586af159d019696a800b04d20284032883f106e1fb476180c1148e17640a340c1866617d41168ad280cb028496a800b04ea09a406d80c10bea2b4c19f84eb22ee39a47b18ea504a6095c0cf884b1c26024c6f387ed0482070c0e280650c29036e52380c1a09203ca050c0db103620643de80c10e421ed420f8cc90bb6028480c8d4a81434b5400580a104b6)) (q (ReplayFast.packedGroup 6 0x28f4049cc25147e0b042ec844101e501d603a84f7147d01d68138501016e174a039c6c3005a1af2037c6d525f605643248651088e06e40e38c61022d016e17b866125d20cdc17b403781320e3a011c0151d55005e00b81d51d99005e0e680311f8a0f5409b817b19ca05e404980170382008c01b819d00de016c35c81fd2056174c0798ad1157a24d416c406f8c120e3c037804280b73e441c7901c806f005c09b80231f8a0f540bd8ce502f2024c0b6805b00ea00dc7f284cf00e500de1c78037014240aca0d8ad080eb3f141ea80930c120e3c3d4405b99ca1ae40fe804300b601be1ac8d6a80b740ac1248abd018e0302011c179049205e48908137004637dc9ed8199033a452478940238d161b4c24f80ff0ce6461a00bcce502f605e402d806f041602bc05c829f01263f141d683c704a609a40c8819b033e065c19d80bd095e495409290870046075c0628075019641a48f9825b0e861d0439f87910ec2035c08f80171b2a21541148da681af10046cc40cb88021014681407580ea33ac1fd8cec80eb195c68a80750ba634e46a3407588ce349c6a18d3f1a3e047c1148074818b195c74080c51a5633bc68b8d211a92047c31e8075859e01d2062d0691a0e0ff468240bd92ca342c6a88e8120d102e6037805b026e05e4672827b036a217410340af80b6067c935406f80b6067c935806e811311e41da833101c901be09b817b00b601bc0cf807392ca024c0fe86b902c501be92a85c90b9e43647e2405b82f6066c0cf805b254610ac9088355071e3baa02dc17902f6067c0cb8ce500b60e3c35c86f903ca0d442d0806f1d02058c4fb825302ad01be0f68b2909da2c4202dc19b033e04dc890804117460f447754037899a46047e240158a161a3c037810108b6048400a81c11d9639ac04486c50d7a19d44558ec5078a10b474180c501a201cc01b82c70272016c6be408980de116c23f804301724d8c0628d5306c239c40d580ca802b02246f7850b00de040405780cd04761ec40ce847f03ba0f2474980151aa502be037812108b6010c05782951d42143405e8eaf033a064c6a980cb9b763b5c06e40af80de04047fc8e4f033e0d72044c06f02021a3c22d86c50d7a192c33a88ab237e19cc7628def033a064c0cf8089006f04840228eb11d06354c6dd8043078200dc05780d9044e40ba044c13d02420404025903f078a0b1c17e8e7102123c343aa87590ec202247588e831aa6380c11180ea811336bc6a380890aed01be03780f11b46043c0898def0196393c07f90b31b46116c0d881a308d2035a065c0f11bde3aac095806f1b460454087845b18be487481f88631c06385c0218eb1006a011c05c91a91cd606c4748406f81e21a3c6d18115021e19d435e8eab1bde04ac03780df00c6032c06280431a1a354c1b08e71036239ac660406f9bde3aac22d8ecb00de3a82078cda30226043c08a8199031a06540788eaf1aa6100475040f18d1e116c06780df01fe03843248673090a15f406bceab1b7635f406b8e8326720ee487a40e18d820a5435e40df8cea0a9c82686c080fb0be41448304807f124c1a3402f86ea0bd416c8307112e0bc2016c6ad0d460144017803f005a1ae403e850502ce0384385818b030a0a3c04f806704be087203ec051005e00fc01686d50d4609b425d82b701be03c40ed838f0bce079c125402f805a014418686d50d461ab4017807d04da0bcc2cb81870cbe130c90586f91dca0a3415a824703010a369ba8eec830f1a8c028802f005a01f4136928e80fb0c4c18a812500fa44cc0f992a11dda0a340c390bd1ef90a360b9825307324f6a017c03f005a014435186b9051a4a8c0178166851b014401f86a3071e1b54136838283cf18742ac40a784ba029c0f3800481c31b5407082b9087e059a0edc6a327e500fe02886b9005a0c3401f84f90d5a1a8c36a81d926d6165c9508f8104ba4eba03ec125226607cc8868eed25be133a002c6d500fa00120ecc4f9024902c61d78612805b0f3c058828d1dc201441e780b1024a008c2e490728047014435183cf01624a8c36a8125004600140ec86ad062a0c4c899845d004e1ae435b804b077a00b40ed43bd8a860ef2058c0510d4602c426281e0816313e4282838f033a067c36a80b11f210f3e02886a304da14ec1eb86a300a209b41e786d51dc203a4058c61d01610f5e36a855708550f3e35b83cf02fa3c1a1e7c53b1dc20e3a041c31303b9002e005808281d3002c07440878016021a00dc00b003503c600580f080bf002c02f43cb801645da1e1c00b0f29042e005810a877b002c50243b780164d3a1dac00b13190ece0058e228763002c9fb43af8016480a1d4c00b1ffd0e9e00586c6874b002c80343a180163fea1cec00b1f510e6e0058ce8871f002c38d438d80162d121c5c00b12e10e1e0058b5e870b002c518437f8016279a1bdc00b14390de60058a1086eb002c5a7437380162caa1b8c00b14c90dbe005899086db002c538435f80162c2a1a5c00b16710d1600589d08673002c58143358016288a197c00b138d0cb60058b4a8653002c5a94327801628da192c00b14f50c7e0058b12863b002c55f431b80162c92188c00b15210c260058b64860f002c5904305801628ca181c00b16b50bfe0058ad285f7002c5b342f980162a3217bc00b16810bd60058b3c85e3) (ReplayFast.packedGroup 6 0xd61199048806301ac8628a68802b006400280b30666005401890ec802b006400280b300ae0ccc02d8a5914fa33d4333843b006a0e3c5479049107a1f2c00a9083135100561be845109220b6c00a403594b24f1c4d4403189d6081200cc057016600a40188005009a0ccc18a830d009e006435b82eb0cca00f40ef803509e2431201ac9dd26c229ba00cc0350a1639c40e6815d059637bc20784df036206ac0d9801921ee18e2026c31303c612a402681cf013e4df41398248809f1c64096403d94b227649b08a5480630014059833300622964190826a8063073401a803103be199c01a81cd0052001402b8333007617847fe80311eb220fc41e88370e320ddc3dc87cb1d8622ec02790c509be00f2027ca6f14d602bc370403d8bc2199c21d8250806b07340ad4031999a37ba014c35706b20d6c00280b300ae00a40188043071e00d416d8dc8806b179c19d81c9039607d401a830d043a4e34118824b078a026a01ac2db1c3d00c6014803080671a342d180530d7900a61ab835b000a02cc02b8333039a056c11b8def1ba21c640e6815b06760c3435b816120460bac0ef8341050a37b44f2807113b6163427e932304b20dda002c0b300ae00141ac802900664dac01a8075213500d626b833b09f20734037403380520e3c015c031008500a636a802b005a245c014402b84ea010a002c0b300ae0ccc002802b006600d453e81df009d00d61998057016600140158033278e2a142ee913f107e1ee49df803a806700ac33380050daa015c33a8333007617847ac837700da1a342cf8073078e3e340f08382805700140598057066629649e3802b00d6199407b803a80574f1c528936b007a292a014c1710705001605980570666001405e86d50cea01fc18a830d02b209342cb8117025e194434686a500520a4497d83771dd20eac2158f691c263a342ba8ea6800b0ccc02b8337018201fc1898315061a00ac0ac80330cbe1944222803503e608045f88004806b029c01a904d00820864a04403582b212bc01a8f6909ae07340d440359b6a352c0a680390eca34243a2890904f2379a019c159095e4bec2158f69006236746da8043029a0d9c3b18de70e96067c46f84cd02f635ea015c05701660ccc060807f061a1b5419b8d91006a019c7368121006603ec15882b5057216046fe868d05d639d41bb8665078202048cb802b0722395c2b08a8100e24d8454240818daa0ac42c08e75056a37f407d92a11c1606bc4b48575050602a472f8dd9043a02ec1e28e68806739b4090830d0daa19d46b9803311be03547eb8081055e0adc38585810d1a39d41bb8ee90782382c2ba90891cbe02a4759821d1cae0f1401d8f9d084239a2040cd73061a0c5433a8eed1bfa194c1478be90d7a382c8cb80d328120912033c6750d761a9c17585391cea0adc6b98dfd11be088c3a6877503e215847698e56806b011402b833300fe0cdc21f844500ce0ad40628dfd002e48f435d803b015a00d46ec8e571cea3a7408e82230ac2000c5408a511cd2108c0a34067888a194432f84af1dda35cc0f988df01aa019c00287471b5602040a840c58ca2015c33a86bd061a0c5419980b3007602b48f28665018a376474e80631bf207ac53e8a7926c2277a062c29502f605e4815407f8cea245c0b8807f1c820d941b18dd90086036c3858f010506005c931407f922e05c403f8159018a4a3c0888f3d0552498c6f480fd1d9a0f540fc40c5833e00c44d8407f922e05c426b807e818302cc02b80bd81d20e3c016891702e201fe27c807e81670ccc059803a80af0ccc19b8057007600847a8805e8173154c09340b78ce6046442e82e90b4e40241e686bf0b5e41b415b40af98ba07a421240a181221fca049c6031f0e1adc9644057820a262a027c5e711f209d488a928b0b5a41cc083908c807b3cec304803b108e3d2c01e80570622013c1b683dd087a13bc258404f807a21243e5803b009e182402b8311064a13e438c84d72821013e81880aa807b211c39087490077013c01d8a45007a275c1608bed08ea426c04c807583e6041a027ca3d01e60b0401e89d700ea29245f69333061a054c2e9403b81e60b0403a8a49009e174c333803b1e75013e160866700ea29249b988410e4620dc7b2803d13ae4cd451e829709224e1c9b58a3e807b01d452486830582013c5208093147e03cc01e8a45278e2fb2049c0f30142024c1bb807514923dd4425880710921a0c1609067147a4dac2e9839701da15ea050c075149213c427980a0809f0b045f682c10bba024c1bb80751492013c51f84eb1eea211c390913f01e5013e03a8a490d06024c1bb804f148a0b042a685d31e76212c3ff87192561013e03a8a490582013c2c68a3f186a03cc2e9906726d628f2027c2c10bb201d45248f7312da013a050ca3d26d6174a049c075149217ec1608093148a02848b788470e424f1c05740a197da0b02049c07514920b0434180f320ce28f401e8a3f0126023a01ec66709d600f2049c68d0cea01d452482c10d0603cc8338a3d0daa199c30286c926d6135c2e984391e76212416f8a410aa620a413f82bf088a052410781d880eb4c242e98093147a0b0483b8a4500ea1c3c0798595147d024e16093090ba610f405084ff147e04c43f48841012629140df80afa0ea2902050c09324d6291203ac2c100ea))) (q (q (ReplayFast.packedGroup 6 0x379c6a58d9d1b6a132413c412f820208ac06e412d86fa031201cc03925b500de23a803682473b3c3078f5c823b176c34183411e6221243c5884b0fda17cc1b3811d0c263e641df84230246490a095c2e306020dea000d38b0001013e0278000806300c400040298052000205bc0b70001026604c8000824f04b4000412582ee0002090c2570001047e0fe8000823705ac000406980d2000208cc169000104562de8000810f1824043401180220002089cc8500010186030800082230b14000410f8a9a0002084c6090d3d041630493b88203445400040fba4b2000207cd087000103de878800081eb18241db40f184360002076c165000103ae73b800081d34dfc00040e5a6f2000206fc1f50001037647c800081b74a2c00040d9a78e000206bd38d00010356480800081a70e0c000408b81160002067d21b000103368238000819745ac00040c797160002062c85d000103067f38000817b3f4c00040b59fd20002059c119000102be2cd8000815b169c00040a78c120e3a052c59f0001028e386800081371c6400040978c3e0002049c601000102262fe80008107179c00040818b5a000203fc275000101f6214800080ef09dc00040758c6a0002037c4e7031101b61a783a280d30c3410140678e1e0f0a028c54d00cd01261f28142807b31e41a9870f09fe025a007c4e7001d00d634e87a4805f0564126402586a61972000c00500020cec0248375005e0bd403482fb0532358416c4001807a0be40248375006a00bc17a802506620d1403482fb071e0cfc7398c97000201441824069a612009201ec0251e4a0c140248375005e0bd401e850705f6014634193f9053100f60128049007a4c241c7403d804a3c941828035069a00f417d404980a20be401280490e1e0bec166803509fa3c941a48305068239ba028c02500921c3c17d833f006a00bc17a82c9060a1fd44238f4b00a1015627e81cd00370d3c00d405185b2376c14c4049816a009201ec341069239ca01ac02f05ea009427884e305f60a1c1ba402f804a10fc2818035005e0dd40ac82d90856104c01e892d0cf645041a28051045a0c1201ec0250a0600d4017837505b2104c215803c806b009498482fb005e13ac1ba402fa6d6009601283051e4a00bc0a2830705f200d417a84ed07be46343f287e9109a012417d805506620d1202ac025060a0d4c017830705a203d417881a50f05012634085fb067e1bca01ac159005f0094182803505f600bc6188374805f00bc1788299060e139c342818905b100be01782f5004a0c1401a82fb0c064c92017c025060a00d417d869724d2142c257803505f600941828353009200bc1e5842b0422024c6c54049806a0bec01283051d6a142c257835303320824017403580aa0c1c34085fb09e61bcc03488490fa201b417c8035009101b60128f5f06090156012833f00a901a60ff8307004a0c14529821105e101260128305060e0cc41a2828b053210e42378101034100d60128305060e0e541cb8d6d05e1009696a8307004a0bec16c803506ea13a4024884b0f8617ec1e583db1056101c14c905900d1012617d837509d23e1417c403585b2009418382fb09e60be41a1868906620d1401a82f5267a0a6201ac34309ae056401a829906064c5c05c8848804b30941ba8307004a124c14c4025804a0dd417c830705ea0f7c34482991016095402487e505e20e5405c906106050096183837509ce0be436782c700fa1a240ac85050532009416c83cb085610e424992fd03123a6c18182f124224182034c303177e0bc2033c4a103dd0176173826105c626cc16140578b1a0e3202ac3051ebe0be2029c325067e0ca200dc28b02a6045434e8f5b00aa08bc18581bd091e12240528ba2802f010c00d8cff002e3a746ec80091cda015c7398053032a063c6c88dab08c204849078fa501b9015e67f819d00a700e4699401b9d3a37640be8e70802f028c72040138ce6006a004c1cd0012033c2d0800907a2033c09f8b170006014a004c013094a005c09f80090d72004c252804b0106010c62f824902fa0d647384017861e0772009c0170ba6004c004813f0382448407980690076015c002851705fd015e002831c802f002409f912100d21ae40098057027e3b347e283cd0012019c02e912117461a9c35980170d76017c14f830d0066216403687d9038e23b46bd8d9d0f4e384a036c17d02de42c45d0406780ae1ae4004813f22423f141e6806700d33c14792831680cf0174002833f05f20c941b885b90155017672b8e711cd205f41f58cfe80af179c35d86b90c6a03340348601208d004e35c86a70dfe002635c80090336072c0cf821d07a20f1c77540098d72002409f834f207e010a004c1cb04d2066c09f819f032e004c00b805d011e015c163835305c202246bf8d571b4a386408d800880af03e490e805680bb09a402e4013833e065c09f819b002608f458b823500af49e413140539ece066c9c5400b80160cc401d404f8e32393c02183691bde074c0ea81f511cd0136304803d871e3a9201ac4f900ee4bea018c7190d2202da014c27d148500661388ea0800b4b5400240158b520e242c140058166015c19980050052006400a803100b6296483f803a806300c401a826b12ae00ea01ac667218a00d453793c714d61774867909306ee1a0c7f4821113b9) (ReplayFast.packedGroup 6 0x212495a8027002e0e7419a80ff27d60dea00bc005001a09a494f8027069e00ec0538053002d00ee002929f003200cc42485f301fe00ec02a868107361baa019c033253e09a4013800d000a00f40538053069e005a01ec269006607341a7830d00f500ee07f929f003e001402a835f06e20e6c01cc00b067e18c2019c7ab253e09a4013801f000a453c00c839d006601c4017868308764cba019c00504d2002c8a78675004e003400f83811d7642ec2c5860d03d2092404a809f0072073448480a700ae00cc0944039a53e001400c839d229e0ebc0058675004e003401c80a700ae26c4019c033043900e607f83db07e21ecc76192b522fe00de278837a805f0e3407f82b280530dc438b800a804f001401383190032009c19f84eb1ec2212c27584190122002a013c00d0a16029c00f800525aa0c440148027001648fc20f8ea109d612f47524029801a001496a8311003e0db421d93f9007e316433f837102aa0dfa013c1591e7a002c2dc8370801b0014987800c804b0e6c18d84ed00b5007e002801f0047098496a83310155007e002929f003e008c006826b05420ce495a84f110961ee43e1826b07be002c1d885db223e040a011c005253e02ac00f82a1067a03fc07a806b247e003400c84eb009a029c0118098803f001494f80ab004a09ac07f847501ea48fc005800d00320a4c1d0804d0bb600dc19f801f0132041c0cf83671de100962fa8005253e02ac25783df004a0ce419f93eb10960c34145929f01561b3c81a829b1dee0c8c0c19303052500963698c2506a60b44012830d2136364c8a4814701ce4ae43038199048601ea011c159095e06cc0d8819f026100869cb800a801f142c01083e300160c6c01084910032008c19c800f150e0c2406583868047124400c86a10d56002c19c800f150e0c2406a838680430c6c005841300320ce42498a870052003c1c38309015e19cc0394019801a0064010831b09ce002c20f833901422a22009c675002500860108019001a008c21f850b014e0c442818297247e042c3af92d3032e35ba011c00d0032142c05380210a160b6c01140218042006400681c10922002c20f85db0672146c3f987b90fda009c932867906fa451a010c0210032003428580a680430034010833900321294253849100160e2c02f829f005e1aec10e82eb0152027c1c38393004e0e043e68ddd1a023a1c22981c30b261962017c2191361008600680190a16029c01040298016088417b402180420064285800d00be248c7bd8cba804f1ee49b48386804300340058019064e0c6c344833900de2a1c1849123070d00662fa800d065203fc17b800b0bb6006418d843d082a13b419c800b07ba19f46ed401980ce099a006c021004e4c241a98eb509be141400c8373063e10f400583db0d2e181c00687e7076500360068777065900660059309004e008407a8eb50a0a137c014800b0bb64edc2c58f3304d2181c28284df247e03d40a682db00320d8470e40298bb6206c40c8f4b0f6a1ef431d8103072a35b4014803906bd00a6812882b06950086770802700420dcc984835f09ce002c20f837b00520db2010c0272612008427684e3063d0086984802106e20de4013800b063e107c014c33d0031008600583dd004e176c0108335204a181c3f3868b06aa25bc0a283848043002c0108027067a03d400c4027a612079401e400b8016001417f80272612174a013c005004e0c7400582ff005200bc28282d7007e03ca017c005004e0c7400582ff0052139c91f80f508b6079474d849301e500a6002800b05fe028c002800b055a0bfa013c0050016309417f401582e2034a005c00500164a7c00a800b010e0b4c1a086830076036415580270dde212400085d3017203ca000c08300fe092c0fb907305da00a4347823d005e084c06b8001036606b45b9402f8cea039405a80a5043a04ca013c027063a1394274802e80174b540054015802a4b5401d4099a47e03d473440879e4a00ec04383310585021e013828b063a03cc04382d70246087c01d408788ea4b5c0438098804f03f42e980ff05ae10f4013803b0d020cfc9974027804e3c9416940fd804e0b24169402781fe0b5c1a08683004e4e0a043c0150075009e423871d01e5005618c80050016009c04385eb03f64b8c00a914f043203f418a82ba810f0b4c95a884710921a0c14480f30556154c33580b9256e00be2e9802f05ad009e18c800b01e619d419f80050dd2426c18681e903f60ebc15581530b16329c65d8087014e149c2e980270d0209bc16b415381e63dac3fc8ec30ffa08fc79882bd0d0202342e94151a5aa02aa039c68d00e505360ce819f04c9052e9d080d682671b0c0998a6082930c3414593030131051e24180a681eb106407a411781f205d2083c0f305263cd433c40ff89f2009e0e6936b034e009c26b81070daa056497d81b9036e1924328825d022e4a8407f849f0a8e052c2a4411782b2135c0c241078daa041c26b815925f6192432f8651028e045c2a38149038d045e08380270292045c0a5c10501350526016882e828f152c2a483d1038e0d3c0a5820d1071006616d923f0031015e02b832c828b10642fa87c30fda101c83193b682870e7c82e413f83a6037c08d413d82b20b6a023c047008a361a003c071070a0b4c00382a0826f0db438b803a8263)) (q (ReplayFast.packedGroup 6 0x96152800e8043003c1b6829d0155007e003833b01da009a00ed2d50049006e003801b0292000200dc01b0027001c0048503003a004c00f806102024ddc06e401f800e1a4433980ad003e0452009c01300110076004801d213a004a00ec0090a063b34014801d033e06c40d98159095e002c9e18020803b0024281810d0027001c0418093020201fc06e814b07a6423405e929311090046002800f800e003c062809300fe0364089903b1e5a0102007d2d50082001c009929f0022019c0148001001d004601e8039003a004400380dd01b6002c2c58095128d0076003929f016600e4019801d0ca6197c0f080d2803b001c01e802b0cd6004c01b82890d9e19d42a9870b006a1a2432080ef1e020c54093401b80760022009c039000e002c009801b006a00c40149183005e022400e800e806303fc009401b80260564036401380360c64020801320de00d200dcf250065004e00d802908b600640038067002200c43488013001634d401e401b802200fc003849308b6198c335803d0d22006c12a802e807f001c00884e10926002c8219037025a00f2012c39d007e00ca004c00700fe002200cc0190049003e00c800e8027006400940418032017a01fc019021500f600c838680770064284403980320ce201bc019064d00d600c831a80670064188402f80320c22008c01905ed0026014803300221d7c00380090102423404b80a501264d8c46980070126033c3af806900c100260038011001203a44628034802300440ac802f049a06ec047402f800e0f8c0ac8003022e00cc76680df026a4ebc09d802e806b4a3c16d4033800e04ba008c2db0013001c01980090b56004421681cb01a2049c4d840118032001c04083c507a2231475f824e80130064019800700523b540e481cb023e037c00480371d5e1b144b2804b0d1e00d40088c2c806f00a476a80070392072c08f8033006e01dc11e40378032093a004cde900122312019c007005205640a7911d099e192432885c90b9e00cc0668ed501ee03e411d81dc806700a41f180e11cd500be0c080bf004f009c06e402b8702002a014c007005200ac83780008057001400c92d50652014c18f802b066a4c5c00392d5064a00a40358849017203641c6402b80320c7c00392d500a60ca4014834f018e444419681ff14a500a696a83b4804f4d8c080401f80061afa00ec0590221006e05780eb20b603ea00cc0070031000e35c801b000e050435d801d000601d411c801f02323b345d18027000e006c35d800300ea007c08c82db000e046471e80b30d661a9c00486bb030210c429c830d0976165c773402785b605fc1208027038a0caa013c049011e027410a4021882604c200fc0070d76000c03a8239003a02cc35986a700360504004800b2056032410b824117460614218830d0b2e3a847588e831bde380c6d1864d0176030a001c01d000e02cc35986a70282002435d83d100ca000c25680430a16022c1878313045e08d47588e831bde165c24f801e8037001c0a080090d76007400d83d100ca000c25680430a16022c1878313045e08d47588e831bde038c09c801f808e358c1dd8d5b08f9006e00e80070032006c08c813c803b1a9c0038141079a12b405b83928037001c35d807504721acc3538141001640ac064809d048205cc1128ba325aa093c0248215011d00661aa80c0802f075409f400d810212a408d400780324b540108027001a00140038017065e0dbc17280ff067e01341714017800e005c013801f000a006c00e8017001a029c015401d867e03fc00e835f00161a04798884b0ffe21242ed8f990b160bac01790bb017207a484d837a803b0cfc07f839b0075006e192837101fe04da003c021004e007c0028029000e0dbc1b68325039a13f401e801b0739001e002801f004e0084014833f000e00f41714007806607340138109010a0414003840f00a2099c3478005004200a42f98017003a02c471888191d864ad48378036800f034420784a10d1e17cc00b800500c60bac6538cbf008202c40a1881927c6001a019c027067e001400f802100520dcc1d3803a805303fc21f92c1065e1a3c0f04021853e0084792808f00423c94002802906620db2014c0211e4a007c0138005006600fc1cd8039000a007c01380211e4a00cc014803f803e10ec0108f25066205541ef84f1039a3dd44238f4b25fe12e2019c33106490086010800525aa0cc41bf40218be6005c013801f256a0d0418082811092213c7de87870e4a01140e8836b023a002a00bc019001a00cc07f83a500424b5400b801f000a00fc1bf836d06de4ad43418281087619bc424908b0f1617441bb8cb5054607fc7db403fa5aa0014010839d006603fc00b800d066201541b3803e80ab0b8c172804d89de017201fc017000a008419882ef256a211c7a5884b003e00cc07f82e30be600341d281cd00a2002c2ed83dd1c3630749af403d89e200ee318800a80674b5400b80270769008696a8027001a00141a78021014e014c04c402181fe09a41a7913725aa00140108019067e0db41bb83df1f720b241b84019a5aa001400c4021a5aa001400c80ff04d20d3c89b92d5002e0014010803306620db48ba837680670b8c8ba82dc80430014134834f226e00cc07f85f5003e0b241af839b004100ce16483a8802f001494f80190066) (q (ReplayFast.packedGroup 3 0x73c0ad4001a5aa0004004906f00090006003800500020022002c011001e0cfc002800b0026009413040138662003a005c0050016003e0148005011e0084002808f06da00240088029003a02341bb942b0155002e0478026801300140058009002200a4007835f0526358419f92d506e1003e0058009002200a4007826b13120cfc0a8400f802200a4513800a8013003c004802d000e1b5448b8014801f4b540474009800a007c00d801300520024015800f005200bc011400f800e003c171812b06f64e64341828110921e2c16a81ff0126001c03f814a805f0a74007402b9e4a0084013802506620982013c33105c5) (ReplayFast.packedGroup 2 0xe00040878001000e0014006800900060464078804e8013001c000811b001201f406f40098002001c00b8120800b000425580070002074c03c809b021e0484092811b001603fc7e8815f000a0022005c001000e0484092811b1fa2013a004c019200100160038001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31598 : (runProg 6 (evenMask 217) (s31598,get4 s31598 0) p31598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s31598 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5466 u106 106),Z926,Z926⟩,⟨(R u39 Z1986 39),Z6274,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7562 u46 46),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z175,Z4310,Z175,Z175⟩,⟨(R u57 Z1239 57),Z5573,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R Z6530 u64 64),Z2234,Z2234⟩,⟨(R u57 Z3011 57),(R Z7812 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,(R Z4582 u106 106),Z493,Z493⟩,⟨(R u32 Z1395 32),(R Z5785 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2439,(R Z6862 u64 64),Z2439,Z2439⟩,Z3260⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5325,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1729,Z6010,Z1729,Z1729⟩,⟨Z2659,Z7207,Z2659,Z2659⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),Z5488,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2045,(R Z6336 u46 46),Z2045,Z2045⟩,⟨Z2899,(R Z7642 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z281,Z4364,Z281,Z281⟩,⟨(R u30 Z1289 30),(R (R Z5671 u102 102) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u124 Z2274 124),Z6618,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3084 124),(R (R Z7839 u46 46) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4620,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u30 Z1453 30),Z5812,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2483,Z6968,Z2483,Z2483⟩,Z3331⟩,⟨⟨(R u79 Z742 79),(R Z5362 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1805,Z6080,Z1805,Z1805⟩,⟨Z2698,(R Z7287 u46 46),Z2698,Z2698⟩,Z3614⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u86 Z1114 86),(R Z5526 u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u121 Z2123 121),(R Z6400 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),(R Z7704 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4414,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1338,(R Z5692 u102 102),Z1338,Z1338⟩,⟨Z2326,Z6666,Z2326,Z2326⟩,(R u124 Z3101 124)⟩,⟨⟨(R u68 Z592 68),Z4660,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1560 32),Z5837,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2499,(R Z7018 u46 46),Z2499,Z2499⟩,Z3384⟩,⟨⟨Z758,Z5397,Z758,Z758⟩,⟨(R u4 Z1838 4),Z6142,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),Z7417,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4274 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5554,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2196,Z6466,Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z7782,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4508 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5762 u106 106),Z1372,Z1372⟩,⟨Z2402,Z6702,Z2402,Z2402⟩,(R Z3206 u94 94)⟩,⟨⟨(R u78 Z635 78),Z4706,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1614 32),Z5864,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,Z7084,Z2576,Z2576⟩,Z3443⟩,⟨⟨(R u65 Z840 65),Z5425,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1888 53),Z6210,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z7474,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z942 u23 23),(R Z5472 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u39 Z1999 39),(R Z6290 u64 64),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2859,Z7599,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z186 1),Z4316,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1248 57),Z5579,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z6578,Z2238,Z2238⟩,⟨(R u57 Z3015 57),(R Z7819 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4590,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1418 u60 60),Z5792,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2448 u103 103),(R Z6873 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3292⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5331,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1741,(R Z6026 u64 64),Z1741,Z1741⟩,⟨Z2665,(R Z7237 u64 64),Z2665,Z2665⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),Z5495,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2076,(R Z6348 u64 64),Z2076,Z2076⟩,⟨Z2904,(R Z7672 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z334,(R Z4376 u102 102),Z334,Z334⟩,⟨Z1302,(R Z5675 u102 102),Z1302,Z1302⟩,⟨(R u124 Z2285 124),Z6630,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3089 124),(R Z7843 u46 46),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4628,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1496 u94 94),Z5819,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2487,Z6986,Z2487,Z2487⟩,Z3351⟩,⟨⟨(R u79 Z746 79),(R Z5376 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1816 u103 103),Z6094,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u124 Z2706 124),(R Z7342 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R u86 (R Z1123 u85 85) 86) u94 94),(R Z5531 u102 102),(R (R u86 (R Z1123 u85 85) 86) u94 94),(R (R u86 (R Z1123 u85 85) 86) u94 94)⟩,⟨(R Z2131 u106 106),Z6418,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z7720,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4476 u102 102) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1343,(R Z5698 u102 102),Z1343,Z1343⟩,⟨Z2336,(R Z6672 u64 64),Z2336,Z2336⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4672,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5843,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2503,Z7024,Z2503,Z2503⟩,Z3413⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5402,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1854 68),Z6158,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),(R Z7430 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4284,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,Z5559,Z1182,Z1182⟩,⟨Z2208,Z6486,Z2208,Z2208⟩,⟨(R u57 Z2953 57),(R Z7786 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4556 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5768 u106 106),Z1377,Z1377⟩,⟨Z2407,(R Z6712 u64 64),Z2407,Z2407⟩,Z3211⟩,⟨⟨(R u79 Z640 79),Z4718,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1623 32),Z5954,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2602,Z7120,Z2602,Z2602⟩,Z3470⟩,⟨⟨Z864,Z5430,Z864,Z864⟩,⟨(R (R Z1919 u102 102) u103 103),Z6222,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2784 117),(R Z7482 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),Z5479,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u39 Z2031 39),Z6306,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2881 u64 64),Z7620,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4336,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6590,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7827 u46 46),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),Z4600,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u124 Z1430 124),Z5798,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2463,(R Z6900 u64 64),Z2463,Z2463⟩,Z3298⟩,⟨⟨(R u79 Z734 79),Z5338,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6042,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2678,(R Z7264 u64 64),Z2678,Z2678⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z5501,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2080 u102 102) u103 103),Z6366,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2908,(R Z7682 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),Z4392,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R Z5680 u102 102),Z1317,Z1317⟩,⟨(R Z2316 u46 46),Z6646,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u124 Z3093 124),(R (R Z7851 u46 46) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4642,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5824,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2491,(R Z7005 u46 46),Z2491,Z2491⟩,Z3357⟩,⟨⟨(R u79 Z750 79),Z5382,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1825 4),Z6106,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2715,Z7385,Z2715,Z2715⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3910,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 (R Z1127 u85 85) 86) u94 94),(R Z5545 u106 106),(R (R u86 (R Z1127 u85 85) 86) u94 94),(R (R u86 (R Z1127 u85 85) 86) u94 94)⟩,⟨(R Z2157 u46 46),(R Z6434 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2937 121),Z7730,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4488 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1355,(R Z5704 u102 102),Z1355,Z1355⟩,⟨Z2346,Z6682,Z2346,Z2346⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z624 u14 14),Z4680,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u87 Z1597 87),Z5849,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2507,(R Z7031 u46 46),Z2507,Z2507⟩,Z3420⟩,⟨⟨(R u79 Z793 79),Z5413,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u68 Z1862 68),Z6170,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7440 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4292,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5564,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2219,(R Z6492 u64 64),Z2219,Z2219⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7793 u46 46) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z450,(R Z4560 u106 106),Z450,Z450⟩,⟨Z1387,(R Z5773 u106 106),Z1387,Z1387⟩,⟨(R u39 Z2415 39),(R Z6730 u64 64),(R u39 Z2415 39),(R u39 Z2415 39)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z682 78),Z4731,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z7139,Z2611,Z2611⟩,Z3489⟩,⟨⟨(R Z890 u22 22),(R Z5447 u102 102),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1947,Z6238,Z1947,Z1947⟩,⟨(R u53 Z2807 53),(R Z7487 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),Z5483,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u39 Z2038 39),Z6326,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2890,(R Z7631 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z250 u14 14),Z4350,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5666 u102 102) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,Z6602,Z2264,Z2264⟩,⟨(R u121 Z3039 121),(R Z7833 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,Z4608,Z546,Z546⟩,⟨Z1447,Z5805,Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6916 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u79 Z738 79),(R Z5355 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R Z2692 u60 60),(R Z7279 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5522 u102 102) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2086 57),Z6382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2914 57),Z7698,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4402,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,(R Z5686 u102 102),Z1330,Z1330⟩,⟨Z2321,(R Z6658 u46 46),Z2321,Z2321⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z586 68),Z4651,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),Z5830,(R u30 (R (R Z1525 u14 14) u22 22) 30),(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩,⟨Z2495,(R Z7012 u46 46),Z2495,Z2495⟩,Z3376⟩,⟨⟨(R u79 Z754 79),Z5390,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1833 4),Z6122,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z7392 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4254,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1164 87),(R Z5550 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2162 u46 46),(R Z6448 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2941 121),Z7776,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4496 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R Z5757 u106 106),Z1367,Z1367⟩,⟨(R u78 Z2384 78),(R Z6692 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3158⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4692,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5856,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7036 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩,⟨⟨(R u1 Z814 1),(R Z5421 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6186,Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R Z7460 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4300,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1218 87),Z5568,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2225,Z6510,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7800,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4567 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1391,(R Z5779 u106 106),Z1391,Z1391⟩,⟨(R u79 Z2431 79),(R Z6828 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3246⟩,⟨⟨(R u78 Z689 78),Z5320,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),Z5986,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z7160,Z2635,Z2635⟩,Z3498⟩,⟨⟨(R u86 Z903 86),(R Z5452 u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u39 Z1978 39),Z6258,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R Z7518 u46 46),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z938 u23 23),(R Z5467 u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u39 Z1990 39),(R Z6278 u46 46),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u117 Z2843 117),(R (R Z7563 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4311,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z5575,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z6532 u64 64),Z2235,Z2235⟩,⟨(R u57 Z3012 57),(R (R Z7814 u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4584 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1396,(R Z5788 u106 106),Z1396,Z1396⟩,⟨(R u79 Z2440 79),Z6863,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3261⟩,⟨⟨(R u78 Z700 78),Z5326,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1734,(R Z6014 u46 46),Z1734,Z1734⟩,⟨Z2660,Z7220,Z2660,Z2660⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),Z5492,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2046,Z6338,Z2046,Z2046⟩,⟨Z2900,(R Z7656 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4373 u102 102),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u30 Z1294 30),(R Z5672 u102 102),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2275,Z6622,Z2275,Z2275⟩,⟨(R u124 Z3085 124),Z7840,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4622,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u30 Z1455 30),Z5813,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2484,(R Z6970 u64 64),Z2484,Z2484⟩,Z3337⟩,⟨⟨(R u79 Z743 79),(R Z5373 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1813 u103 103),Z6082,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2700 124),(R (R Z7289 u46 46) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1115 86),(R Z5527 u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u121 Z2125 121),Z6402,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z7708 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4416,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),(R Z5694 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2328,(R Z6669 u64 64),Z2328,Z2328⟩,(R u124 Z3102 124)⟩,⟨⟨Z595,Z4666,Z595,Z595⟩,⟨Z1566,Z5839,Z1566,Z1566⟩,⟨Z2500,Z7020,Z2500,Z2500⟩,Z3385⟩,⟨⟨(R u32 Z777 32),Z5398,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1848 68),Z6146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z7423,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4275 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5555,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2198,Z6470,Z2198,Z2198⟩,⟨Z2946,(R Z7783 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4510 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R Z5764 u106 106),Z1373,Z1373⟩,⟨(R u39 Z2403 39),(R Z6706 u64 64),(R u39 Z2403 39),(R u39 Z2403 39)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u79 Z637 79),Z4708,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5865,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2581,Z7087,Z2581,Z2581⟩,Z3445⟩,⟨⟨(R u65 Z845 65),Z5426,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),Z6212,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2780 117),(R Z7475 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u23 23),Z5473,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u39 Z2001 39),Z6294,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2865,(R Z7604 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z187 1),(R Z4322 u102 102),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1265 121),Z5580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,Z6580,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7820,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z519 u15 15),Z4592,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1423,Z5794,Z1423,Z1423⟩,⟨Z2454,(R Z6878 u46 46),Z2454,Z2454⟩,Z3293⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5332,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6028 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2666,Z7242,Z2666,Z2666⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z5497,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6350,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2905,(R Z7674 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z335 4),(R Z4382 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u30 Z1305 30),(R Z5676 u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u124 Z2287 124),Z6634,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3090 124),(R (R Z7845 u46 46) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4632,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5821,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2488,Z6989,Z2488,Z2488⟩,Z3352⟩,⟨⟨(R u79 Z747 79),(R Z5378 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u103 103),(R Z6098 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2707 124),(R Z7369 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u94 94),(R Z5542 u106 106),(R (R u86 (R Z1124 u85 85) 86) u94 94),(R (R u86 (R Z1124 u85 85) 86) u94 94)⟩,⟨Z2138,Z6422,Z2138,Z2138⟩,⟨(R u121 Z2934 121),(R Z7727 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4478 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R Z5700 u102 102),Z1346,Z1346⟩,⟨Z2342,(R Z6674 u46 46),Z2342,Z2342⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4674,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u87 Z1594 87),Z5845,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2504,(R Z7026 u64 64),Z2504,Z2504⟩,Z3415⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5406,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1857 68),Z6162,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7433 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4288,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1200 32),Z5560,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2210,(R Z6489 u64 64),Z2210,Z2210⟩,⟨(R u57 Z2954 57),(R Z7787 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4557 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5769 u106 106),Z1381,Z1381⟩,⟨(R u39 Z2409 39),Z6724,(R u39 Z2409 39),(R u39 Z2409 39)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z641 79),Z4720,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5958,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2607,Z7122,Z2607,Z2607⟩,Z3471⟩,⟨⟨(R Z885 u22 22),(R (R Z5444 u102 102) u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1937,Z6226,Z1937,Z1937⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7483 u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,Z5480,Z967,Z967⟩,⟨(R u39 Z2032 39),Z6314,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2883 u64 64),(R Z7622 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z225 u85 85),Z4340,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u121 Z1274 121),(R (R Z5663 u102 102) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6594,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R (R Z7829 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4602,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u124 Z1435 124),Z5800,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2472,Z6910,Z2472,Z2472⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z735 79),Z5339,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6046,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2679,(R Z7274 u46 46),Z2679,Z2679⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5504,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2081 u103 103),Z6370,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2909,(R (R Z7684 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z345 4),Z4396,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R Z5681 u102 102),Z1322,Z1322⟩,⟨(R Z2318 u46 46),(R Z6650 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z580 68),Z4644,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5826,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2492,(R Z7008 u64 64),Z2492,Z2492⟩,Z3372⟩,⟨⟨(R u79 Z751 79),Z5383,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1827 4),Z6110,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z7386,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3914,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1160 87),(R Z5546 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2158 u46 46),Z6438,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7731 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,(R Z4490 u102 102),Z387,Z387⟩,⟨Z1358,(R Z5707 u102 102),Z1358,Z1358⟩,⟨Z2347,(R Z6686 u64 64),Z2347,Z2347⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4686,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u79 Z1598 79),Z5852,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7033 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3422⟩,⟨⟨(R u78 Z797 78),Z5414,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1863 68),Z6174,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R Z2752 u85 85) 117),(R Z7443 u64 64),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4294,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z5565,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2220,Z6498,Z2220,Z2220⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7795 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4561 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,(R Z5775 u106 106),Z1388,Z1388⟩,⟨(R u39 Z2418 39),Z6733,(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3237⟩,⟨⟨(R u78 Z683 78),Z4732,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7144 u64 64),Z2613,Z2613⟩,Z3491⟩,⟨⟨(R u86 Z895 86),(R Z5448 u102 102),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1948 u46 46),Z6242,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7511 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),Z5484,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u39 Z2039 39),Z6330,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2893,Z7634,Z2893,Z2893⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4352,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1280 121),(R (R Z5667 u102 102) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u60 60),Z6606,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 Z3040 121),Z7834,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4614,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u30 Z1449 30),Z5806,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6945 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 Z739 79),(R Z5356 u102 102),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1793,Z6070,Z1793,Z1793⟩,⟨Z2693,Z7280,Z2693,Z2693⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5523 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2089 57),(R Z6386 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2917 57),Z7699,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4404,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1335 u94 94),(R Z5687 u102 102),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2322,(R Z6660 u46 46),Z2322,Z2322⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z587 68),Z4652,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z5831,Z1553,Z1553⟩,⟨Z2496,Z7013,Z2496,Z2496⟩,Z3378⟩,⟨⟨(R u79 Z755 79),Z5393,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1834 4),Z6126,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4256,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1165 87),Z5551,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2189,Z6450,Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z7777,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4498 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1368,(R Z5759 u106 106),Z1368,Z1368⟩,⟨(R u78 Z2390 78),(R Z6694 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z631 78),Z4694,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5858,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7052 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3428⟩,⟨⟨(R u1 Z817 1),Z5422,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6190,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u53 Z2756 53),(R Z7464 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1221 86),Z5570,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2228,Z6514,Z2228,Z2228⟩,⟨(R u121 Z2981 121),Z7801,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4568 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1392,(R Z5781 u106 106),Z1392,Z1392⟩,⟨Z2433,(R Z6835 u46 46),Z2433,Z2433⟩,Z3247⟩,⟨⟨(R u78 Z691 78),Z5321,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨Z2639,(R Z7162 u64 64),Z2639,Z2639⟩,Z3500⟩,⟨⟨(R u86 Z908 86),(R Z5453 u102 102),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u39 Z1982 39),Z6262,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u53 (R u39 Z2820 39) 53),Z7533,(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z940 u23 23),(R Z5468 u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u39 Z1995 39),Z6282,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7577 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4312,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1244 57),Z5576,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2236,Z6570,Z2236,Z2236⟩,⟨(R u57 Z3013 57),(R Z7816 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4586 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1399 32),Z5789,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u79 Z2443 79),Z6866,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3263⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5328 u102 102),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1735,Z6018,Z1735,Z1735⟩,⟨Z2661,Z7221,Z2661,Z2661⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),Z5493,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2056,Z6342,Z2056,Z2056⟩,⟨Z2902,(R Z7659 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4374 u102 102),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u30 Z1299 30),(R Z5673 u102 102),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u124 Z2276 124),(R Z6626 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3087 124),(R Z7841 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4624,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,Z5816,Z1473,Z1473⟩,⟨Z2485,(R Z6981 u64 64),Z2485,Z2485⟩,Z3339⟩,⟨⟨(R u79 Z744 79),(R Z5374 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1814 u103 103),(R Z6086 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2701 124),(R Z7291 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),(R Z5528 u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2126 121),Z6406,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),Z7715,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4418,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1340 u94 94),(R Z5696 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2332,(R Z6670 u64 64),Z2332,Z2332⟩,(R u124 Z3103 124)⟩,⟨⟨Z599,Z4668,Z599,Z599⟩,⟨(R u87 Z1590 87),Z5841,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2501,(R Z7021 u64 64),Z2501,Z2501⟩,Z3386⟩,⟨⟨(R u32 Z778 32),Z5399,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1851 68),Z6150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2738 117),Z7425,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4276 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5557,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2202,Z6474,Z2202,Z2202⟩,⟨(R u57 Z2951 57),Z7784,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4512 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R Z5766 u106 106),Z1374,Z1374⟩,⟨Z2404,(R Z6708 u64 64),Z2404,Z2404⟩,(R Z3208 u94 94)⟩,⟨⟨(R u79 Z638 79),Z4714,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5868,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2582,Z7089,Z2582,Z2582⟩,Z3446⟩,⟨⟨(R u65 Z851 65),Z5427,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1914 117),Z6214,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z7476,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z954 87),Z5475,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u39 Z2003 39),Z6298,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2878,Z7615,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R Z4324 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1268 121),Z5582,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,Z6582,Z2240,Z2240⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7822 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z525 79),Z4596,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u124 Z1424 124),Z5795,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2459,(R (R Z6880 u46 46) u64 64),Z2459,Z2459⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z732 79),Z5333,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1761 u102 102),Z6030,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,(R Z7244 u46 46),Z2667,Z2667⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z5498,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6354,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2906,(R Z7677 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z339 4),(R Z4384 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1312,(R Z5678 u102 102),Z1312,Z1312⟩,⟨(R Z2290 u106 106),(R Z6638 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3091 124),(R Z7847 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4634,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5822,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2489,(R Z6991 u64 64),Z2489,Z2489⟩,Z3353⟩,⟨⟨(R u79 Z748 79),(R Z5380 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R Z6100 u64 64),Z1818,Z1818⟩,⟨(R u124 Z2709 124),Z7377,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 (R Z1125 u85 85) 86),(R Z5543 u106 106),(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z2145,Z6426,Z2145,Z2145⟩,⟨(R u121 Z2935 121),(R Z7728 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4480 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1347,(R Z5701 u102 102),Z1347,Z1347⟩,⟨Z2344,(R Z6676 u46 46),Z2344,Z2344⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4676,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),Z5846,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2505,Z7028,Z2505,Z2505⟩,Z3417⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5407,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u68 Z1859 68),(R Z6166 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z7435,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1202 32),Z5561,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2212,(R Z6490 u64 64),Z2212,Z2212⟩,⟨(R u57 Z2955 57),(R Z7790 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4558 u106 106),Z436,Z436⟩,⟨Z1384,(R Z5770 u106 106),Z1384,Z1384⟩,⟨(R u39 Z2412 39),Z6725,(R u39 Z2412 39),(R u39 Z2412 39)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z679 78),Z4729,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z7123,Z2608,Z2608⟩,Z3472⟩,⟨⟨(R Z887 u22 22),(R Z5445 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1945 u46 46),(R Z6232 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7484 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5481,Z970,Z970⟩,⟨(R u39 Z2033 39),Z6318,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R Z2884 u64 64),(R Z7627 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z228,Z4344,Z228,Z228⟩,⟨(R u121 Z1276 121),(R (R Z5664 u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z6598 u64 64),Z2247,Z2247⟩,⟨(R u121 Z3037 121),Z7830,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4604,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u124 Z1436 124),Z5801,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6913 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z736 79),(R (R Z5353 u102 102) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R Z2690 u60 60),Z7275,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5505,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2082 u102 102),Z6374,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2910,(R Z7686 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z346 4),Z4398,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,(R Z5683 u102 102),Z1328,Z1328⟩,⟨(R Z2319 u46 46),(R Z6652 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z581 68),Z4646,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u30 Z1507 30),Z5827,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2493,Z7009,Z2493,Z2493⟩,Z3373⟩,⟨⟨(R u79 Z752 79),Z5388,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1828 4),Z6114,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z7387 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3935 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u87 Z1161 87),(R Z5547 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2159 u46 46),Z6442,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z7770,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4492 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z5754 u106 106),Z1363,Z1363⟩,⟨Z2377,(R Z6688 u64 64),Z2377,Z2377⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4688,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5853,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3424⟩,⟨⟨(R u78 Z799 78),Z5417,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1864 68),Z6178,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,Z7455,Z2753,Z2753⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4296,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5566,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2222,Z6502,Z2222,Z2222⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7796 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4563 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,(R Z5777 u106 106),Z1389,Z1389⟩,⟨Z2428,Z6742,Z2428,Z2428⟩,Z3243⟩,⟨⟨(R u78 Z685 78),(R Z5315 u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7155,Z2623,Z2623⟩,Z3493⟩,⟨⟨Z899,(R Z5449 u102 102),Z899,Z899⟩,⟨(R Z1949 u46 46),Z6246,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 (R u39 Z2809 39) 53),Z7514,(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),Z5486,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u39 Z2040 39),(R Z6333 u46 46),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2894,Z7637,Z2894,Z2894⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4356,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1282,(R (R Z5668 u102 102) u106 106),Z1282,Z1282⟩,⟨(R Z2267 u60 60),Z6610,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3041 121),(R Z7836 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4616,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u30 Z1450 30),Z5807,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2481,(R Z6958 u64 64),Z2481,Z2481⟩,Z3319⟩,⟨⟨(R u79 Z740 79),(R Z5359 u102 102),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1794,Z6074,Z1794,Z1794⟩,⟨(R u124 Z2694 124),(R Z7282 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5524 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z7701 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4406,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1336 u94 94),(R Z5689 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2323,Z6662,Z2323,Z2323⟩,(R u124 Z3099 124)⟩,⟨⟨(R u68 Z589 68),Z4656,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),Z5833,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2497,(R Z7015 u64 64),Z2497,Z2497⟩,Z3380⟩,⟨⟨(R u79 Z756 79),Z5395,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1836 4),Z6134,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z7405,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4260,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1172 87),Z5552,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2194,Z6458,Z2194,Z2194⟩,⟨(R u121 Z2943 121),(R Z7778 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4500 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5760 u106 106),Z1369,Z1369⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6698 u46 46) u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3198⟩,⟨⟨(R u78 Z633 78),Z4696,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1611 32),Z5859,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7076,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3430⟩,⟨⟨(R u1 Z823 1),Z5423,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1879 53),Z6202,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z7467 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4308,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1224 86),Z5571,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2230,(R Z6518 u46 46),Z2230,Z2230⟩,⟨Z2999,Z7805,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z478 78),(R Z4572 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,(R Z5782 u106 106),Z1393,Z1393⟩,⟨(R u79 Z2434 79),Z6853,(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3258⟩,⟨⟨(R u78 Z693 78),Z5322,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨Z2649,(R (R Z7169 u46 46) u64 64),Z2649,Z2649⟩,Z3501⟩,⟨⟨Z914,(R Z5464 u106 106),Z914,Z914⟩,⟨(R u39 Z1984 39),Z6270,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u117 Z2833 117),(R Z7538 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R Z5471 u106 106),Z941,Z941⟩,⟨(R u39 Z1998 39),Z6286,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7582,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z181 1),Z4314,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1245 57),Z5577,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2237,Z6574,Z2237,Z2237⟩,⟨(R u57 Z3014 57),(R Z7817 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z4588 u106 106),Z517,Z517⟩,⟨(R u32 Z1400 32),Z5790,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u79 Z2446 79),Z6871,(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R u124 Z3291 124)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5330 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1736,Z6022,Z1736,Z1736⟩,⟨Z2663,(R Z7226 u64 64),Z2663,Z2663⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),Z5494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2073,(R Z6346 u64 64),Z2073,Z2073⟩,⟨Z2903,(R Z7666 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4375 u102 102),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u30 Z1300 30),(R Z5674 u102 102),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u124 Z2278 124),(R Z6628 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3088 124),(R Z7842 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4626,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5817,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2486,Z6985,Z2486,Z2486⟩,Z3341⟩,⟨⟨(R u79 Z745 79),(R Z5375 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,Z6090,Z1815,Z1815⟩,⟨(R u124 Z2703 124),Z7330,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5530 u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2128 121),Z6414,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z7719 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4420,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1341,(R Z5697 u102 102),Z1341,Z1341⟩,⟨Z2334,(R Z6671 u64 64),Z2334,Z2334⟩,(R u124 Z3104 124)⟩,⟨⟨Z619,Z4670,Z619,Z619⟩,⟨(R u79 Z1591 79),Z5842,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2502,(R Z7023 u46 46),Z2502,Z2502⟩,Z3412⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5401,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1853 68),(R Z6154 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z7428,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4280,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5558,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2207,(R Z6478 u46 46),Z2207,Z2207⟩,⟨(R u57 Z2952 57),Z7785,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4554 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5767 u106 106),Z1375,Z1375⟩,⟨(R u39 Z2406 39),(R Z6710 u64 64),(R u39 Z2406 39),(R u39 Z2406 39)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u79 Z639 79),Z4716,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5871,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2585,(R Z7117 u64 64),Z2585,Z2585⟩,Z3469⟩,⟨⟨(R Z859 u85 85),Z5429,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u117 Z1917 117),(R Z6218 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7478 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 Z956 87),Z5476,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z7617 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4332 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R Z6586 u46 46),Z2241,Z2241⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7824,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z526 79),Z4598,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u124 Z1429 124),Z5796,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2461,Z6898,Z2461,Z2461⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z733 79),Z5334,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1762 u106 106),Z6034,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2672,Z7259,Z2672,Z2672⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨(R u68 Z1004 68),Z5499,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6358,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2907,(R Z7681 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z340 4),Z4388,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z5679 u102 102),Z1316,Z1316⟩,⟨Z2295,Z6642,Z2295,Z2295⟩,⟨(R u124 Z3092 124),(R (R Z7850 u46 46) u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4636,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u85 85),Z5823,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2490,Z7003,Z2490,Z2490⟩,Z3355⟩,⟨⟨(R u79 Z749 79),(R Z5381 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1822 4),Z6102,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2710 124),(R Z7384 u46 46),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R Z1126 u85 85) 86) u94 94),(R Z5544 u106 106),(R (R u86 (R Z1126 u85 85) 86) u94 94),(R (R u86 (R Z1126 u85 85) 86) u94 94)⟩,⟨Z2151,Z6430,Z2151,Z2151⟩,⟨(R u121 Z2936 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4484 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R Z5703 u102 102),Z1349,Z1349⟩,⟨Z2345,Z6678,Z2345,Z2345⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4678,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5848,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2506,(R Z7030 u64 64),Z2506,Z2506⟩,Z3418⟩,⟨⟨(R u79 Z791 79),Z5410,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u68 Z1860 68),(R Z6168 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z7438,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4291,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5562,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2215,(R Z6491 u64 64),Z2215,Z2215⟩,⟨(R u57 Z2956 57),(R Z7791 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,(R Z4559 u106 106),Z440,Z440⟩,⟨Z1386,(R Z5772 u106 106),Z1386,Z1386⟩,⟨Z2413,Z6728,Z2413,Z2413⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z680 78),Z4730,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z7124 u46 46),Z2610,Z2610⟩,Z3488⟩,⟨⟨Z888,(R Z5446 u102 102),Z888,Z888⟩,⟨(R Z1946 u46 46),Z6234,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,(R (R Z7485 u46 46) u64 64),Z2806,Z2806⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),Z5482,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u39 Z2036 39),Z6322,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R Z2885 u64 64),(R (R Z7629 u46 46) u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4346,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),(R (R Z5665 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R Z6600 u64 64),Z2249,Z2249⟩,⟨(R u121 Z3038 121),(R Z7831 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,Z4606,Z543,Z543⟩,⟨(R Z1441 u96 96),Z5802,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6914,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3304⟩,⟨⟨(R u79 Z737 79),(R Z5354 u102 102),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u39 Z1782 39),Z6054,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2691 u60 60),(R Z7277 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z5508,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2083,Z6378,Z2083,Z2083⟩,⟨Z2911,(R Z7687 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z347 4),Z4400,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,(R Z5685 u102 102),Z1329,Z1329⟩,⟨(R Z2320 u46 46),Z6654,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z583 68),Z4648,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5828,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2494,Z7010,Z2494,Z2494⟩,Z3375⟩,⟨⟨(R u79 Z753 79),Z5389,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1831 4),Z6118,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),(R Z7388 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3958,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1163 87),(R Z5549 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2161 u46 46),(R Z6446 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),(R Z7775 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4494 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z5755 u106 106),Z1364,Z1364⟩,⟨(R u78 Z2378 78),(R Z6690 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4690,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5855,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3425⟩,⟨⟨Z811,(R Z5419 u102 102),Z811,Z811⟩,⟨Z1865,Z6182,Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R Z7457 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4298,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1215 87),Z5567,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7797,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z464,(R Z4564 u106 106),Z464,Z464⟩,⟨Z1390,(R Z5778 u106 106),Z1390,Z1390⟩,⟨Z2430,Z6826,Z2430,Z2430⟩,Z3245⟩,⟨⟨(R u78 Z687 78),(R Z5317 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7159 u46 46),Z2634,Z2634⟩,Z3495⟩,⟨⟨(R u86 Z901 86),(R Z5450 u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1950 u46 46),Z6250,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2817 53),Z7516,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),Z5487,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2044,(R Z6334 u46 46),Z2044,Z2044⟩,⟨Z2897,(R Z7639 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4362,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1288,(R (R Z5670 u102 102) u106 106),Z1288,Z1288⟩,⟨(R Z2268 u60 60),(R Z6614 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3083 124),(R Z7837 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4618,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u30 Z1452 30),Z5809,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2482,Z6964,Z2482,Z2482⟩,Z3323⟩,⟨⟨(R u79 Z741 79),(R Z5361 u102 102),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1799,Z6078,Z1799,Z1799⟩,⟨(R u124 Z2697 124),(R Z7286 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z5525 u102 102),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨(R u121 Z2121 121),(R Z6398 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z7703,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4408,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1337 u94 94),(R Z5691 u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2325,Z6664,Z2325,Z2325⟩,(R u124 Z3100 124)⟩,⟨⟨(R u68 Z590 68),Z4658,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1557 32),Z5834,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2498,Z7016,Z2498,Z2498⟩,Z3382⟩,⟨⟨(R u79 Z757 79),Z5396,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1837 4),Z6138,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7407 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4268 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5553,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2195,Z6462,Z2195,Z2195⟩,⟨(R u121 Z2944 121),(R Z7781 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4506 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5761 u106 106),Z1370,Z1370⟩,⟨Z2401,(R (R Z6700 u46 46) u64 64),Z2401,Z2401⟩,Z3205⟩,⟨⟨(R u78 Z634 78),Z4704,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1612 32),Z5862,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,(R Z7078 u46 46),Z2560,Z2560⟩,Z3441⟩,⟨⟨(R u1 Z828 1),Z5424,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6206,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨(R u53 Z2759 53),(R Z7473 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4309,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5572,Z1235,Z1235⟩,⟨Z2233,Z6526,Z2233,Z2233⟩,⟨(R u57 Z3010 57),Z7806,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4576 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,(R Z5784 u106 106),Z1394,Z1394⟩,⟨(R u79 Z2437 79),(R Z6855 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3259⟩,⟨⟨(R u78 Z696 78),Z5323,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1723,Z6006,Z1723,Z1723⟩,⟨Z2658,(R Z7171 u64 64),Z2658,Z2658⟩,Z3505⟩,⟨⟨Z917,(R Z5465 u106 106),Z917,Z917⟩,⟨(R u39 Z1985 39),Z6272,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u117 Z2834 117),(R Z7556 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31598 ok31598)
