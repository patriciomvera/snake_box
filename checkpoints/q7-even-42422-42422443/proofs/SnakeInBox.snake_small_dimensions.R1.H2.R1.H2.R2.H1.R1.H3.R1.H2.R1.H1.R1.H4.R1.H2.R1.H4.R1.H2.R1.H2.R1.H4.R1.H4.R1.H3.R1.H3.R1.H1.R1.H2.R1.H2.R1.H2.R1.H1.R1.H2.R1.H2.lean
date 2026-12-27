import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s41322 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 96767089967126) (lf 90117)) (node (lf 1035923583015338118) (lf 837765197262700590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 9297996778346138517550) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 1044959919126413348) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1384601) (lf 3211577) (lf 882793494203629600) (lf 1384601)) (node (lf 1433647) (lf 125351037140997) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 8412724202890844700724) (lf 1695947) (lf 1695947)) (node (lf 7047274597) (lf 1044959922884509788) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 3424613) (lf 120958090969136) (lf 1812111379)) (node (lf 93091568007182266614972436) (lf 139649654702126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6510223437) (lf 9298185946023162839116) (lf 6510223437) (lf 6510223437)) (node (lf 15906480301) (lf 8117243010447808053262) (lf 15906480301) (lf 15906480301))) (node (node (lf 4228128783) (lf 12080685108) (lf 14496284760) (lf 4228128783)) (node (lf 846779546229620890) (lf 138555109113976) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1108003719927611542) (lf 1022420478901846028) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 6789122476433113088020) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335431) (lf 3293449) (lf 7969930271034297679894) (lf 1335431)) (node (lf 11879653541) (lf 1135002772535476270) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 1116988373153251374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013430876934635680) (lf 1022431476434206768) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 96768029491236) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1035945570965700694) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 9371864826031473524794) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835915945) (lf 5903633720499123699724) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182981059645284720644) (lf 3285391) (lf 8560172059089269456956) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 123157785346106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 9372081009808703979598) (lf 1728595) (lf 1728595)) (node (lf 17114718415) (lf 7674566188674247294990) (lf 17114718415) (lf 17114718415))) (node (node (lf 1318945) (lf 688135) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 8486313016404165951532) (lf 16980091053) (lf 16980091053)) (node (lf 103972048137830297584074776) (lf 1022407285298987028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712130791) (lf 7010591491709087449108) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1351813) (lf 3244321) (lf 91269800181786) (lf 1351813)) (node (lf 12550791339) (lf 1116991671687872519) (lf 12550791339) (lf 12550791339)) (node (lf 8486466157489772093574) (lf 9371981913024715604014) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 1022435875286089788) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81605370723237347941498886) (lf 3440975) (lf 11006623780) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 1135033558861054054) (lf 3288702993) (lf 3288702993)) (node (lf 8707854107422429315212) (lf 8486511182484352008250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 96766418878476) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3408249) (lf 118760007204926) (lf 1677910037)) (node (lf 11437512784544570589206) (lf 117661569302606) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 64327403610133) (lf 9150593984532266614870) (lf 64327403610133) (lf 64327403610133)) (node (lf 974931) (lf 8560117990604973473806) (lf 974931) (lf 974931))) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 9298077842039919706156) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832722075) (lf 972859989528608790) (lf 14832722075) (lf 14832722075)) (node (lf 136905775325369) (lf 114359142055956) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 204817) (lf 3506479) (lf 90170691190816) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1144016568860000314) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 8412634130898297126964) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 1022438074980466758) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288604689) (lf 3178841) (lf 108862791794726) (lf 3288604689)) (node (lf 12148170899) (lf 125355869110316) (lf 12148170899) (lf 12148170899)) (node (lf 114912858267791) (lf 1008918473160163404) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 5682263785514463297550) (lf 1941613) (lf 1941613))) (node (node (lf 14563877013) (lf 3408255) (lf 990899676470018116) (lf 14563877013)) (node (lf 34638710399003) (lf 126458199326806) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038939215151174) (lf 9372063005305799114848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1108019663920054450) (lf 108861181181966) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8412490009117514285188) (lf 918828887084204039) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 104465954111648) (lf 9372062976718496792620) (lf 104465954111648) (lf 104465954111648)) (node (lf 139103322218701) (lf 1022425977802244128) (lf 139103322218701) (lf 139103322218701)) (node (lf 14020088513050675347516) (lf 6789122477532624715798) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548871) (lf 17114775742) (lf 7010609507207108591638) (lf 548871)) (node (lf 3825541159) (lf 95663149137925) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 8412634127599762243630) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332555800609) (lf 1022418281623388198) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1138699) (lf 3359035) (lf 891800693458386976) (lf 1138699)) (node (lf 34637904994319) (lf 126452897726548) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 8486529193584326639668) (lf 1679437) (lf 1679437)) (node (lf 7047274569) (lf 15571116136) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013707411) (lf 3359079) (lf 7231970454783723536440) (lf 12013707411)) (node (lf 103915996995749) (lf 12080283700) (lf 103915996995749) (lf 103915996995749)) (node (lf 101553310987325458780586000) (lf 9371981929517390020684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040495) (lf 7010456380421731205134) (lf 1040495) (lf 1040495))) (node (node (lf 4228079639) (lf 12483338298) (lf 15570108510) (lf 4228079639)) (node (lf 68723570860085) (lf 6862972516317008347180) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882133) (lf 1044959917515800588) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 87970862596116) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3260685) (lf 990874387702579222) (lf 1597579)) (node (lf 15637815465) (lf 837768495663366196) (lf 15637815465) (lf 15637815465)) (node (lf 113812943986883) (lf 8412679163596036030510) (lf 113812943986883) (lf 113812943986883)) (node (lf 1013430876934635680) (lf 15235153968) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 101166076067876) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 1144031961552699399) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 8412643141396086767674) (lf 121510062301381) (lf 121510062301381)) (node (lf 1117020816129425576) (lf 675616916227932172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 98966046916740) (lf 3457393) (lf 972880879913992252) (lf 98966046916740)) (node (lf 3825623063) (lf 138550948364346) (lf 3825623063) (lf 3825623063)) (node (lf 14430134467) (lf 1117010363385823316) (lf 14430134467) (lf 14430134467)) (node (lf 7449944145) (lf 8560027918612425900046) (lf 7449944145) (lf 7449944145))) (node (node (lf 15100813465) (lf 14362402902) (lf 15100813465) (lf 15100813465)) (node (lf 516155) (lf 837764094328520748) (lf 516155) (lf 516155)) (node (lf 123709622509721) (lf 1022421578950361108) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 846758100114833428) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3309861) (lf 103364428267546) (lf 319495)) (node (lf 1417261) (lf 1144013269854748679) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 7527109350565335220276) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132933) (lf 12617474108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 927820697673220230) (lf 3244369) (lf 8560081975002093977638) (lf 927820697673220230)) (node (lf 11879702673) (lf 1135043454465704056) (lf 11879702673) (lf 11879702673)) (node (lf 44535523106831) (lf 9371972912422530613306) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 855760901323079692) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 3506553) (lf 12751454270) (lf 2214797333)) (node (lf 8120639529) (lf 136353267253326) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 9150611998930776129622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 8560136005003482988558) (lf 679987) (lf 679987))) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819341473) (lf 1026915279752036396) (lf 12819341473) (lf 12819341473)) (node (lf 120960373571738) (lf 82470016630806) (lf 120960373571738) (lf 120960373571738)) (node (lf 136904835801273) (lf 127553281785876) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 91270202834976) (lf 79791760605869320014184452)) (node (lf 97318390243469) (lf 1035940073407561804) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 8265069185507607035956) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 1022435876628267088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715087) (lf 3342681) (lf 127554489745446) (lf 10805715087)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 1071971074416656582) (lf 8265105227498765598796) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 892973) (lf 7674512145478718750734) (lf 892973) (lf 892973))) (node (node (lf 7969822190145161576596) (lf 3539327) (lf 114362497499206) (lf 7969822190145161576596)) (node (lf 94905178124558541550665754) (lf 125359358771296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 9298276031209849946212) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 120955809267726) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368103) (lf 1008900883457245228) (lf 1368103) (lf 1368103)) (node (lf 5033730115) (lf 810743596075876398) (lf 5033730115) (lf 5033730115)) (node (lf 6510338135) (lf 124805307940896) (lf 6510338135) (lf 6510338135)) (node (lf 139104664395965) (lf 7674566193072293806102) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 7969849206241004863510) (lf 548883)) (node (lf 7046766629) (lf 963865986695086126) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 9371864819434403758126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 12986944728738600517664) (lf 1022425978204897318) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10403029131) (lf 3506491) (lf 114359947362336) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 138546787287045) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132727140421) (lf 9372080995515052818484) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 7674485122781442850828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 3539303) (lf 118759604551736) (lf 14161207443)) (node (lf 101716973625493) (lf 126455917625396) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 1135020364117213262) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927759) (lf 693632414249074702) (lf 7449927759) (lf 7449927759))) (node (node (lf 6375858203) (lf 13691297868) (lf 6375858203) (lf 6375858203)) (node (lf 12685107381) (lf 9297942734051098345516) (lf 12685107381) (lf 12685107381)) (node (lf 53332287348761) (lf 1022413881966198798) (lf 53332287348761) (lf 53332287348761)) (node (lf 991351) (lf 7674584206371291693076) (lf 991351) (lf 991351)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 127553416003606) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 98961684070407) (lf 3959791659) (lf 3959791659)) (node (lf 127008023060679) (lf 8412724199592309817390) (lf 127008023060679) (lf 127008023060679)) (node (lf 811043) (lf 972878681226281016) (lf 811043) (lf 811043))) (node (node (lf 774698310208405636) (lf 3342663) (lf 855774095462613028) (lf 774698310208405636)) (node (lf 8781442908838841073806) (lf 1117018060839911524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 963872580610719802) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020815994978472) (lf 6493974566855176880140) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 712727) (lf 3391859) (lf 12617236540) (lf 712727)) (node (lf 4228276263) (lf 117661435084876) (lf 4228276263) (lf 4228276263)) (node (lf 51133264076883) (lf 1035953265466703956) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577299093589848621104) (lf 8560036925811680657422) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 136904298930329) (lf 9932922900) (lf 136904298930329) (lf 136904298930329)) (node (lf 66527500640313) (lf 855765299369590804) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1368199) (lf 3391789) (lf 107762474844186) (lf 1368199)) (node (lf 24741897609229) (lf 963872580610506757) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286981) (lf 8264979113515059462196) (lf 5973286981) (lf 5973286981)) (node (lf 134705543946405) (lf 12751495230) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1187857) (lf 3424597) (lf 7674674288259443916838) (lf 1187857)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 7896134317226884448332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 108861046964236) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 3391869) (lf 108864805060676) (lf 5972959257)) (node (lf 12416622761) (lf 15033172052) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9372062999808240975958) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 8560145012202737745934) (lf 2007251) (lf 2007251))) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685090993) (lf 8486511174787770613804) (lf 12685090993) (lf 12685090993)) (node (lf 68725987057749) (lf 1022420479841370138) (lf 68725987057749) (lf 68725987057749)) (node (lf 9187586568371679461560) (lf 7010456384819777716246) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646727) (lf 3424565) (lf 828750298675085344) (lf 1646727)) (node (lf 103915460010125) (lf 113255335444485) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 963869282075836468) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 13959454800) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3375457) (lf 7231970450385677025328) (lf 11879456909)) (node (lf 33538661834773) (lf 113261375242286) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071971074416623758) (lf 9298122895628379537484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389501005) (lf 5682272792713718054926) (lf 8389501005) (lf 8389501005))) (node (node (lf 102264984453258) (lf 8926167047) (lf 972891875030270032) (lf 102264984453258)) (node (lf 105016045559987) (lf 139653010145376) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804250415255) (lf 9372063008604333998182) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 96218610196643) (lf 1026915281966759980) (lf 96218610196643) (lf 96218610196643)) (node (lf 14161584323) (lf 9371756733043346669614) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 1022408385884373028) (lf 69825364418639) (lf 69825364418639)) (node (lf 139104597278908) (lf 6789140491931134230550) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 882787996645490710) (lf 1335429)) (node (lf 11342766245) (lf 1035923580733145134) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649892996) (lf 9150512897748741242926) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961569) (lf 15235072038) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476787339) (lf 3309885) (lf 10738188320) (lf 11476787339)) (node (lf 97318524510351) (lf 139646433132549) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 8265060181606887161914) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 6051198665889813790732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 3441003) (lf 127555697705016) (lf 1220629)) (node (lf 6936804533563976614036) (lf 112162668904506) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 941365585509941392) (lf 9150593980134220103758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449731119) (lf 6789122473134578204686) (lf 7449731119) (lf 7449731119))) (node (node (lf 6375858191) (lf 13825064967) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021045) (lf 7600869300864496861228) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426865689) (lf 1022435872199081998) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 7010510426915794632724) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 303109) (lf 3326229) (lf 8117288053041151606810) (lf 303109)) (node (lf 11611234467) (lf 1026919677798285317) (lf 11611234467) (lf 11611234467)) (node (lf 127008023109831) (lf 9371954891426951331886) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 1022421581634715708) (lf 1859747) (lf 1859747))) (node (node (lf 918828891648401540) (lf 3457357) (lf 8117450188125295378468) (lf 918828891648401540)) (node (lf 1450033) (lf 1144039658604183652) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 8265105217603160948794) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 90169349013516) (lf 893003) (lf 893003))) (node (node (lf 963853893275631750) (lf 3539315) (lf 108864402407486) (lf 963853893275631750)) (node (lf 7986274327) (lf 136353133035596) (lf 7986274327) (lf 7986274327)) (node (lf 51132995624981) (lf 1135033558256894036) (lf 51132995624981) (lf 51132995624981)) (node (lf 974965) (lf 8560081961807954444302) (lf 974965) (lf 974965))) (node (node (lf 11476983971) (lf 15436144742) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 8265060173910305767468) (lf 8523341871) (lf 8523341871)) (node (lf 1117012018962432152) (lf 1022418280549646358) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 113643491687329514818043960) (lf 107762072190996) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 139269) (lf 3359023) (lf 118757591285786) (lf 139269)) (node (lf 33538393350157) (lf 1116994971095728186) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 7600977391653600460852) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 13154148420) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957263) (lf 3408215) (lf 103365233573926) (lf 5435957263)) (node (lf 417827) (lf 113261241024556) (lf 417827) (lf 417827)) (node (lf 100949364644899552838074382) (lf 9150512914241415659596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859787) (lf 120955675049996) (lf 1859787) (lf 1859787))) (node (node (lf 12416393367) (lf 3506557) (lf 114362363281476) (lf 12416393367)) (node (lf 16711622809) (lf 16912449620) (lf 16711622809) (lf 16711622809)) (node (lf 52232775720983) (lf 9150621011627589025888) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 882783598598979598) (lf 2023603) (lf 2023603))) (node (node (lf 125905692598437) (lf 837764092583575557) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295642878112) (lf 9371972904725949218860) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1567320846489067604) (lf 1022408385615937568) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 1040507) (lf 8117261029244364079126) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646725) (lf 3408183) (lf 855771896439357472) (lf 1646725)) (node (lf 8707655931444491223180) (lf 1135020364117164037) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980291) (lf 8265105214304626065460) (lf 13758980291) (lf 13758980291)) (node (lf 8781695141208057757862) (lf 124809066037336) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 3490145) (lf 107763951239216) (lf 14027202705)) (node (lf 31339638464533) (lf 125356003328046) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 9298167931624653324364) (lf 5436465229) (lf 5436465229)) (node (lf 15906676941) (lf 6936651389728249266190) (lf 15906676941) (lf 15906676941))) (node (node (lf 6375612443) (lf 11543830572) (lf 120960238452816) (lf 6375612443)) (node (lf 105015911276699) (lf 139653278580836) (lf 105015911276699) (lf 105015911276699)) (node (lf 972895731106496662) (lf 1022401787203895308) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 112434676557187076642734132) (lf 675621314274443284) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 783718705347707014) (lf 810743593928343557) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 7896044228741662457902) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1022424878559035428) (lf 1843297) (lf 1843297)) (node (lf 69826975096895) (lf 6936723451720333836310) (lf 69826975096895) (lf 69826975096895)))))) (node (node (node (node (node (lf 548869) (lf 115457101795695841518534718) (lf 6936804516513626652694) (lf 548869)) (node (lf 1384489) (lf 918829990421299246) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 9371783754641110941742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018337) (lf 15235055652) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646745) (lf 3227961) (lf 8560172043696106668064) (lf 1646745)) (node (lf 26941189349391) (lf 125353251864660) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 8486511179185817124916) (lf 13893197963) (lf 13893197963)) (node (lf 66527500755045) (lf 14764761180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3422724115) (lf 3457381) (lf 11811930160) (lf 3422724115)) (node (lf 93091568025196665124454420) (lf 102266661453876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448785) (lf 9371972922318135263308) (lf 5436448785) (lf 5436448785)) (node (lf 1135037413527748780) (lf 675618015739559950) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 6375612431) (lf 12080021511) (lf 127557845188696) (lf 6375612431)) (node (lf 855786745484361882) (lf 139654620758136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 1022425976460066828) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 7674566191972782178324) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597575) (lf 3326217) (lf 114359276273686) (lf 1597575)) (node (lf 12416524453) (lf 1135002772669693998) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 1135002771931168814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709823844512) (lf 1022435874480783408) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1155085) (lf 3260741) (lf 7010591500505180471332) (lf 1155085)) (node (lf 131404458762415) (lf 1135024762163740677) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 927843783457488954) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 6493929530858903093260) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 810731505810817156) (lf 3375473) (lf 107764756545596) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 125356808634426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1008923970718318676) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 8117288046444081840142) (lf 17114718383) (lf 17114718383))) (node (node (lf 6509830169) (lf 1106004) (lf 6509830169) (lf 6509830169)) (node (lf 1135011022429913260) (lf 9371756731943835041836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 103972048137830297449857048) (lf 1022413882368851988) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712130775) (lf 7231952420594004721684) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1613957) (lf 3277089) (lf 7010555466210603302938) (lf 1613957)) (node (lf 11745452171) (lf 1135006070465789957) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598382910851810972958756) (lf 1044959920737026108) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 113811198713999) (lf 3457359) (lf 127554355527716) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 1135033558995271782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898083468) (lf 9298167921729048674362) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 101164465455116) (lf 811083) (lf 811083))) (node (node (lf 2214797335) (lf 3424633) (lf 990896377935134782) (lf 2214797335)) (node (lf 11437512784544167936022) (lf 123159127523406) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 51132995510293) (lf 9298167937122211463254) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 101164599672846) (lf 974899) (lf 974899))) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044462) (lf 9371864818334892130348) (lf 139650796044462) (lf 139650796044462)) (node (lf 14765670602) (lf 1022435872735952918) (lf 14765670602) (lf 14765670602)) (node (lf 136905641238745) (lf 118757188632596) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598033) (lf 3522863) (lf 6789149504627947126816) (lf 598033)) (node (lf 97318390292645) (lf 112155823800325) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399365) (lf 8486421107193269551156) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 124807858077766) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436088337) (lf 3211609) (lf 114360350015526) (lf 5436088337)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 131405666967695) (lf 1035940071327039564) (lf 131405666967695) (lf 131405666967695)) (node (lf 893029) (lf 5903624714399380570126) (lf 893029) (lf 893029))) (node (node (lf 12416458905) (lf 3441023) (lf 120959433146436) (lf 12416458905)) (node (lf 33539064487963) (lf 136353804124246) (lf 33539064487963) (lf 33539064487963)) (node (lf 103367511432038939215151126) (lf 9372081019704308629600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 114358739402766) (lf 2007157) (lf 2007157))) (node (node (lf 8412526037914533249156) (lf 94566926155820) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 103366442483872) (lf 9372080991117006307372) (lf 103366442483872) (lf 103366442483872)) (node (lf 138553499295948) (lf 1022431475360464928) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675216444) (lf 6936696430122569564182) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 155659) (lf 17114710206) (lf 846759199626461206) (lf 155659)) (node (lf 7046766631) (lf 95666437783598) (lf 7046766631) (lf 7046766631)) (node (lf 125907571876035) (lf 8486421103894734667822) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332555735073) (lf 1022420480646676518) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 1006739467) (lf 3391803) (lf 8560181050895361425440) (lf 1006739467)) (node (lf 34637770711055) (lf 136347495596037) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140427) (lf 9371972909123995729972) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121032805) (lf 5682236762817187397644) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 3408231) (lf 103366441533496) (lf 14161191059)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573325) (lf 9298276018015710412876) (lf 123709085573325) (lf 123709085573325)) (node (lf 909391) (lf 7231817309306648477710) (lf 909391) (lf 909391))) (node (node (lf 6375563287) (lf 12482723847) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860077) (lf 7527055302971760164908) (lf 68723570860077) (lf 68723570860077)) (node (lf 48934106603545) (lf 9396051980) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523817079) (lf 7010501419716539875348) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335443) (lf 3293453) (lf 120956346138646) (lf 1335443)) (node (lf 15637881001) (lf 918833288956182580) (lf 15637881001) (lf 15637881001)) (node (lf 127007083520195) (lf 9150548926545760272430) (lf 127007083520195) (lf 127007083520195)) (node (lf 827491) (lf 1022420481854636088) (lf 827491) (lf 827491))) (node (node (lf 9887797121270329483268) (lf 3211591) (lf 7010609514903689986084) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 1026943867054456839) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 9150512904345811009594) (lf 130306155323589) (lf 130306155323589)) (node (lf 1049465172316979368) (lf 82472767504396) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 98966248267908) (lf 3482023) (lf 118759872987196) (lf 98966248267908)) (node (lf 4228325415) (lf 139650460008506) (lf 4228325415) (lf 4228325415)) (node (lf 14430134419) (lf 1135024762163740756) (lf 14430134419) (lf 14430134419)) (node (lf 7047094321) (lf 90169483231246) (lf 7047094321) (lf 7047094321))) (node (node (lf 15100813457) (lf 15033475168) (lf 15100813457) (lf 15100813457)) (node (lf 8523341883) (lf 7896044227642150830124) (lf 8523341883) (lf 8523341883)) (node (lf 136903762043081) (lf 1022425976996937748) (lf 136903762043081) (lf 136903762043081)) (node (lf 1144050661371723990) (lf 103364025614356) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 581639) (lf 3162407) (lf 855768597904474138) (lf 581639)) (node (lf 26941055131685) (lf 918836587491065914) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973286983) (lf 7600896326860307644468) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 1022431477373730878) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7600842263877932630150) (lf 3342673) (lf 96768163708966) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 1144050653720461432) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784527) (lf 9372062984415078187066) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958125) (lf 104463000387596) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 3187075) (lf 127556100358206) (lf 3825410069)) (node (lf 8120639513) (lf 138552290541646) (lf 8120639513) (lf 8120639513)) (node (lf 102762974708232082422267924) (lf 9371972927815693402198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 103363622961166) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88255274414891845003001860) (lf 17046683653) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819308721) (lf 1135001672419541036) (lf 12819308721) (lf 12819308721)) (node (lf 14094516378) (lf 124804636852246) (lf 14094516378) (lf 14094516378)) (node (lf 1121531563521933528) (lf 5903651740395191353366) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1187975) (lf 3309873) (lf 7674638256163890004000) (lf 1187975)) (node (lf 130304007577765) (lf 1135019264605519877) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8486430114392524308532) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 990906273875329104) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456911) (lf 3277149) (lf 6936804530807277813808) (lf 11879456911)) (node (lf 33538930286643) (lf 98967723868206) (lf 33538930286643) (lf 33538930286643)) (node (lf 936862535504150670) (lf 8412679180088710447180) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389501029) (lf 666610816484802574) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 95666571689989) (lf 972886377472131142) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 126458870415456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 9372063007504822370404) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 9530228750) (lf 8121131061) (lf 8121131061))) (node (node (lf 6912548903) (lf 1008900880973791239) (lf 6912548903) (lf 6912548903)) (node (lf 5570601027) (lf 7896017207143898185774) (lf 5570601027) (lf 5570601027)) (node (lf 69825498701903) (lf 1044959918857977888) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104127525053) (lf 8117288050842128351254) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 855766398881218582) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1008901982968873006) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 927837186387722286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600452128) (lf 1022431475763118118) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 11476770955) (lf 3522875) (lf 118757993938976) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 138547391594580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388872717) (lf 7600977394952135344186) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738601) (lf 8117206980551277395980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013756563) (lf 3309929) (lf 990893079400251448) (lf 12013756563)) (node (lf 134702591025317) (lf 136351522422836) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 1144027563506171982) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 84671925010446) (lf 7449927727) (lf 7449927727))) (node (node (lf 4228046863) (lf 13691314252) (lf 4228046863) (lf 4228046863)) (node (lf 12685107373) (lf 9371729710346070769708) (lf 12685107373) (lf 12685107373)) (node (lf 53332287332425) (lf 1022420479036063758) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800679) (lf 7969732111551181389844) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3227925) (lf 7010483408616565243930) (lf 1089541)) (node (lf 3959808043) (lf 963869282075574277) (lf 3959808043) (lf 3959808043)) (node (lf 118211393151171) (lf 8486511175887282241582) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195))) (node (node (lf 918813498284261508) (lf 3375437) (lf 104464611000356) (lf 918813498284261508)) (node (lf 8781505959783715651726) (lf 1117018059967332359) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1008908577555513402) (lf 130306155323533) (lf 130306155323533)) (node (lf 909421) (lf 7674566187574735667212) (lf 909421) (lf 909421))) (node (node (lf 118207768879251) (lf 3424627) (lf 127555966140476) (lf 118207768879251)) (node (lf 4228276247) (lf 123158993305676) (lf 4228276247) (lf 4228276247)) (node (lf 48933972369477) (lf 1117018059967332436) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657385143260282928) (lf 91268994875406) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3422855203) (lf 15301910628) (lf 3422855203) (lf 3422855203)) (node (lf 516143) (lf 9371783753541599313964) (lf 516143) (lf 516143)) (node (lf 1117015867454570696) (lf 15234924564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543863466164312) (lf 104463537258516) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1630343) (lf 3440941) (lf 891797394923503642) (lf 1630343)) (node (lf 33538124898317) (lf 963872583764852794) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047028805) (lf 9150422829054728552500) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 15235268670) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1140973581) (lf 3473749) (lf 8560118003799113007142) (lf 1140973581)) (node (lf 434227) (lf 98967589650476) (lf 434227) (lf 434227)) (node (lf 100949364581849158054887438) (lf 8265069198701746569292) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958115) (lf 114358605185036) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 3416479) (lf 7969930296323065118788) (lf 5973155865)) (node (lf 12416622745) (lf 15301640276) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 9372081014206750490710) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 104463134605326) (lf 2007219) (lf 2007219))) (node (node (lf 125905692565667) (lf 783720902088310828) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685090977) (lf 9298167914032467279916) (lf 12685090977) (lf 12685090977)) (node (lf 68725987057741) (lf 1022431474957811738) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531562716496056) (lf 7231817313704694988822) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1187973) (lf 3473717) (lf 101165807632416) (lf 1187973)) (node (lf 130303739076749) (lf 963883575726948357) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214723) (lf 1026919677798547508) (lf 5302214723) (lf 5302214723)) (node (lf 135805189808295) (lf 15235416144) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3408225) (lf 103365904662576) (lf 14026940557)) (node (lf 29140480991253) (lf 11677630510) (lf 29140480991253) (lf 29140480991253)) (node (lf 1071970524325265550) (lf 9371909871923351961676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389500973) (lf 5903633721598635327502) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214813719) (lf 11543085061) (lf 8560262142076933308496) (lf 2214813719)) (node (lf 105016045559963) (lf 126459138850916) (lf 105016045559963) (lf 105016045559963)) (node (lf 118211661586583) (lf 9372081023002843512934) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564565) (lf 6789077440436839301140) (lf 7852564565) (lf 7852564565))) (node (node (lf 127004935774371) (lf 1116987274514333740) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624729795) (lf 7527109347266800336942) (lf 13624729795) (lf 13624729795)) (node (lf 6376054863) (lf 1022418281489170468) (lf 6376054863) (lf 6376054863)) (node (lf 139104060407996) (lf 6936714444521079078934) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 107762206408726) (lf 1597573)) (node (lf 11879653543) (lf 1116988374025961518) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 9371873826633658515502) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 1022420481317765168) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13624270987) (lf 3350935) (lf 127554087092256) (lf 13624270987)) (node (lf 105015240155303) (lf 139646903238740) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 8412634134196832010298) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835916005) (lf 7231790286609372577804) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 7969849227131725791292) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 113262180548666) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 9371954909019137376334) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114718439) (lf 6936696425724523053070) (lf 17114718439) (lf 17114718439))) (node (node (lf 10551960982613844508694) (lf 13825531982) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 139100906021037) (lf 810742496564248620) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526963769417) (lf 1022438071222370318) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 7305658332095684329492) (lf 974951) (lf 974951)))) (node (node (node (lf 565253) (lf 3490079) (lf 720660609083113498) (lf 565253)) (node (lf 12550774955) (lf 1026919680013271092) (lf 12550774955) (lf 12550774955)) (node (lf 7896134315035445444742) (lf 8486529190285791756334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1022424880169648188) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3490125) (lf 107763145932836) (lf 1171471)) (node (lf 3288719405) (lf 1144039658738401380) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9150548933142830039098) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 91268860657676) (lf 892971) (lf 892971))) (node (node (lf 117657945956486) (lf 3195253) (lf 936853182406590526) (lf 117657945956486)) (node (lf 11437260579666500304918) (lf 138552156323916) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 51133264076869) (lf 1135043453861691476) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 96766553096206) (lf 958547) (lf 958547))) (node (node (lf 12013854883) (lf 16643981317) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 8412634126500250615852) (lf 12819325103) (lf 12819325103)) (node (lf 9150593986187843141784) (lf 1022420479572934678) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496542763149099064) (lf 891794096388620308) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 204805) (lf 3408175) (lf 990876586725834778) (lf 204805)) (node (lf 33538124849165) (lf 1135009369000722437) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 918833285667848244) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 15235317828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3424599) (lf 8117423167627042734118) (lf 2214731789)) (node (lf 417811) (lf 11543412780) (lf 417811) (lf 417811)) (node (lf 114912858300615) (lf 9298086866831360507980) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 9396011020) (lf 1859755) (lf 1859755))) (node (node (lf 14563877015) (lf 3539325) (lf 972885277960503364) (lf 14563877015)) (node (lf 1116994424494424216) (lf 17046683732) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 48934106488855) (lf 9298194964217533874272) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859795) (lf 107761669537806) (lf 1859795) (lf 1859795))) (node (node (lf 125906229469349) (lf 837764097616855084) (lf 125906229469349) (lf 125906229469349)) (node (lf 104466222612656) (lf 9150620983040286703660) (lf 104466222612656) (lf 104466222612656)) (node (lf 15101305037) (lf 1022413883174158368) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 693636812295585814) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253521) (lf 3424567) (lf 104464342564896) (lf 1253521)) (node (lf 8707709976289488486540) (lf 1135020364721520718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 8412679166894570913844) (lf 1679563) (lf 1679563)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 108863462883376) (lf 7674638256168252850316)) (node (lf 33538661720085) (lf 126455514972206) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465225) (lf 9371954907919625748556) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 7231799294908138962958) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214780943) (lf 11678031918) (lf 13959413840) (lf 2214780943)) (node (lf 855787295844221098) (lf 136354877866086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108004270019068054) (lf 1022405085738827788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980582645) (lf 82473304375316) (lf 16980582645) (lf 16980582645))) (node (node (lf 8486285992611741450374) (lf 810743599364210734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042021443) (lf 8264979110216524578862) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051161) (lf 1022431475628900388) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529118) (lf 7305658333195195957270) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 90119) (lf 17114775790) (lf 828744801116946454) (lf 90119)) (node (lf 2751782949) (lf 927837185984806917) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 7600977388355065577518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 1022413883576811558) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1646761) (lf 3277113) (lf 107762877497376) (lf 1646761)) (node (lf 34637904994343) (lf 125351037140999) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 57731273498697) (lf 15235514460) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10134659219) (lf 3506533) (lf 127555160834096) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 112162266251316) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223433) (lf 9150621000632472748108) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999))) (node (node (lf 6375858209) (lf 12080701492) (lf 14764720220) (lf 6375858209)) (node (lf 1548349) (lf 139654889193596) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 1022431474018287628) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 7969714097152671875092) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 3195149) (lf 972859989193064470) (lf 1204363)) (node (lf 15637749925) (lf 1144009971319816197) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 1144009971320127534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709823778976) (lf 1022438073504071728) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 9887652990688889487364) (lf 3293509) (lf 7231952429390097743908) (lf 9887652990688889487364)) (node (lf 131403519221903) (lf 1135024762768031830) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 7896134307331279798330) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899561) (lf 6789077436038792790028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83572884127876) (lf 3408241) (lf 108864268189756) (lf 83572884127876)) (node (lf 4228325427) (lf 126456320278586) (lf 4228325427) (lf 4228325427)) (node (lf 5704933443) (lf 1026938369496236116) (lf 5704933443) (lf 5704933443)) (node (lf 16040714415) (lf 720654012013346830) (lf 16040714415) (lf 16040714415))) (node (node (lf 6509830161) (lf 14362001413) (lf 6509830161) (lf 6509830161)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 1022418280415428628) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 101165002326036) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3227941) (lf 96767358402586) (lf 122887)) (node (lf 12550758563) (lf 1135006071070359604) (lf 12550758563) (lf 12550758563)) (node (lf 1646665) (lf 9372062977818008420398) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 12617277500) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 113811198697611) (lf 3490127) (lf 6789194543922755797030) (lf 113811198697611)) (node (lf 11879702701) (lf 1144040757645852679) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 9371954898024021098554) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 8560136003903971360780) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 3449251) (lf 120959030493246) (lf 3825410071)) (node (lf 1515577) (lf 125358150811726) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 9371954913417183887446) (lf 64327672045589) (lf 64327672045589)) (node (lf 811091) (lf 7674692289463813898254) (lf 811091) (lf 811091))) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819341497) (lf 9298086849239174463532) (lf 12819341497) (lf 12819341497)) (node (lf 14765670554) (lf 972859991139221526) (lf 14765670554) (lf 14765670554)) (node (lf 136905641238713) (lf 120956211920916) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598041) (lf 3211569) (lf 7231871362397781671968) (lf 598041)) (node (lf 97318390292621) (lf 1026932871938015237) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270277) (lf 9371864822732938641460) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1044959921408114758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436219409) (lf 3227993) (lf 118758396592166) (lf 5436219409)) (node (lf 12550824083) (lf 136350985551916) (lf 12550824083) (lf 12550824083)) (node (lf 113813078204559) (lf 1117004865827668044) (lf 113813078204559) (lf 113813078204559)) (node (lf 1024109) (lf 6124985643284297842702) (lf 1024109) (lf 1024109))) (node (node (lf 14563942553) (lf 3473791) (lf 13154107460) (lf 14563942553)) (node (lf 33539064422427) (lf 138552827412566) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511405016791359471638) (lf 9298194966416557129828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 972855591146553358) (lf 8389599349) (lf 8389599349))) (node (node (lf 8412526040113556504708) (lf 963864887183458348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 6862999539014284247086) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 1022435873407041568) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050138345532) (lf 7010483406417541988374) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 286731) (lf 140204243271870) (lf 103364159832086) (lf 286731)) (node (lf 3288670245) (lf 95666572001326) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311491) (lf 9150503890549486485550) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 1022421580158320678) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812045835) (lf 3440955) (lf 108862389141536) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 136348368306260) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 9298194940028278063156) (lf 44535388921869) (lf 44535388921869)) (node (lf 7047258185) (lf 5903597691702104670220) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403111059) (lf 3424615) (lf 104465953177656) (lf 10403111059)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085573321) (lf 9372081008709192351820) (lf 123709085573321) (lf 123709085573321)) (node (lf 909359) (lf 7674539167076483022862) (lf 909359) (lf 909359))) (node (node (lf 4228079631) (lf 12483354682) (lf 4228079631) (lf 4228079631)) (node (lf 68723570810925) (lf 8264925065921484406828) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287348809) (lf 15234859020) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 7231862348601457147924) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1044917583902130198) (lf 1597587)) (node (lf 1400875) (lf 927840484519739397) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 9298122879135705120814) (lf 118211393167559) (lf 118211393167559)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875))) (node (node (lf 112711552835723) (lf 3227975) (lf 7969840206738331500580) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 1135030260460388448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 9298086856935755857978) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 693631314737446924) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237015) (lf 3506545) (lf 990895278423507004) (lf 1237015)) (node (lf 4228325399) (lf 113263388508236) (lf 4228325399) (lf 4228325399)) (node (lf 1728707) (lf 1135030259721961556) (lf 1728707) (lf 1728707)) (node (lf 1657385143260479568) (lf 7010510423617259749390) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 123156108083344) (lf 15033171975) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341807) (lf 8264979109117012951084) (lf 4228341807) (lf 4228341807)) (node (lf 136903762043033) (lf 1022431474555158548) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 7231979442191768993812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1171591) (lf 3227943) (lf 8560145018799807512602) (lf 1171591)) (node (lf 26941055131661) (lf 927843786745823290) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 837768492375031860) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 972881979761164350) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 927837190414786694) (lf 3375445) (lf 6936804525309719674918) (lf 927837190414786694)) (node (lf 11879686289) (lf 1144050653250650119) (lf 11879686289) (lf 11879686289)) (node (lf 43435743043599) (lf 9372080998813587701818) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941731) (lf 8560172032700990390284) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 3219847) (lf 7674737355146901635140) (lf 5972893717)) (node (lf 66524279119897) (lf 139651802185806) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726246480931749908) (lf 9298194958719975735382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 7674701296663068655630) (lf 2023669) (lf 2023669))) (node (node (lf 88255274414894044227608580) (lf 17046741118) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12819308705) (lf 1144008871808499756) (lf 12819308705) (lf 12819308705)) (node (lf 1810525) (lf 15234940950) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 6493947550754970746902) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1253511) (lf 3375413) (lf 96767761055776) (lf 1253511)) (node (lf 103915728511117) (lf 1135019265209892940) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 9298086853637220974644) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288167) (lf 124808529166416) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940559) (lf 3342685) (lf 8560118009296671146032) (lf 14026940559)) (node (lf 31339638579237) (lf 102266258800686) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781587041621250719886) (lf 8486466156383682871372) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315693645) (lf 8559955861018387841038) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627475) (lf 113258757996549) (lf 13288325190) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 136354475212896) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 9372081021903331885156) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566565) (lf 127552879132686) (lf 8389566565) (lf 8389566565))) (node (node (lf 6912598055) (lf 1008900883591462956) (lf 6912598055) (lf 6912598055)) (node (lf 13356277955) (lf 8264952088618760306734) (lf 13356277955) (lf 13356277955)) (node (lf 6510338127) (lf 10738229280) (lf 6510338127) (lf 6510338127)) (node (lf 139104597410012) (lf 720658410059857942) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 8560145016600784257046) (lf 1138821)) (node (lf 7046832169) (lf 1026916379263352837) (lf 7046832169) (lf 7046832169)) (node (lf 1026930679425286276) (lf 8265069182209072152622) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12986944727638820388896) (lf 1022435873809694758) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 13624254603) (lf 3244349) (lf 990879885260718112) (lf 13624254603)) (node (lf 97318524510375) (lf 138546787287047) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132727140365) (lf 918836584202731578) (lf 51132727140365) (lf 51132727140365)) (node (lf 8121032777) (lf 78074720927756) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161240211) (lf 3359083) (lf 120958627840056) (lf 14161240211)) (node (lf 134702591025301) (lf 138550545711156) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229322191048) (lf 8265105228598277226574) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523735119) (lf 6125039686479826386958) (lf 8523735119) (lf 8523735119))) (node (node (lf 6375530511) (lf 13825064965) (lf 6375530511) (lf 6375530511)) (node (lf 16980091067) (lf 6862999537914772619308) (lf 16980091067) (lf 16980091067)) (node (lf 66526963769429) (lf 1022431474152505358) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 8117306064141126238228) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3277077) (lf 7231844337501482516506) (lf 106501)) (node (lf 3959775267) (lf 963869285229969460) (lf 3959775267) (lf 3959775267)) (node (lf 127007486173379) (lf 9150593962542034059310) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 12348842040) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 7674728330355460833316) (lf 7527046280383705464964)) (node (lf 8781505959783715618958) (lf 1135032459349426276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 1135009369000935482) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 720652912501719052) (lf 893027) (lf 893027))) (node (node (lf 83573018345606) (lf 3473779) (lf 7969876249829001691198) (lf 83573018345606)) (node (lf 3422871575) (lf 125358016593996) (lf 3422871575) (lf 3422871575)) (node (lf 48933972369429) (lf 1135032458745249876) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657385142991847472) (lf 7010555459613533536270) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 7600977387255553949740) (lf 8523341871) (lf 8523341871)) (node (lf 1008925627905540248) (lf 1022405086409916438) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 7305793440084505690132) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 204807) (lf 3457325) (lf 936833391197290522) (lf 204807)) (node (lf 33538393350181) (lf 1026922976333217797) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 9297996781644673400884) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 1022431477776384068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731791) (lf 3490133) (lf 101166210285606) (lf 2214731791)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465358) (lf 8412643151291691417676) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 118756651761676) (lf 1958091) (lf 1958091))) (node (node (lf 10268893333) (lf 3441021) (lf 936856480941473860) (lf 10268893333)) (node (lf 16711622837) (lf 15435874388) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 8486529217773582450784) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023651) (lf 7305793436785970806798) (lf 2023651) (lf 2023651))) (node (node (lf 125906229436579) (lf 810742494416699397) (lf 125906229436579) (lf 125906229436579)) (node (lf 12685025441) (lf 9371954890327439704108) (lf 12685025441) (lf 12685025441)) (node (lf 68725718556749) (lf 15234973722) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121530463204868280) (lf 7305604289999667413014) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1253509) (lf 3506485) (lf 846764697184600096) (lf 1253509)) (node (lf 6936768500368374268044) (lf 1026933971449659397) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 1116991671688134708) (lf 5302214667) (lf 5302214667)) (node (lf 9076870068535266394310) (lf 990910671921840216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879587985) (lf 3440993) (lf 855780692532379696) (lf 11879587985)) (node (lf 33538930286629) (lf 117659421818926) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 6124994650483552600078) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214813711) (lf 11543814188) (lf 118761215164496) (lf 2214813711)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804116066455) (lf 1022395190134030348) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852564533) (lf 7674521155976508391444) (lf 7852564533) (lf 7852564533))) (node (node (lf 127005338443943) (lf 1135001673023848492) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161600707) (lf 7600896323561772761134) (lf 14161600707) (lf 14161600707)) (node (lf 8523604055) (lf 1022420480512458788) (lf 8523604055) (lf 8523604055)) (node (lf 1139544861982818492) (lf 90170020102166) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 8560181045397803286550) (lf 1138823)) (node (lf 12416524455) (lf 1116988374160179246) (lf 12416524455) (lf 12416524455)) (node (lf 47834058006599) (lf 963865983540953134) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 1022424879364341808) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476885643) (lf 3547567) (lf 91270471270436) (lf 11476885643)) (node (lf 97318524477583) (lf 1026938369496236037) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9150503897146556252218) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608659657) (lf 81373255860236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182981044251920580612) (lf 3506539) (lf 855787289602146364) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 12482936890) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322158224) (lf 9298185947122674466894) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911055) (lf 7010483402019495477262) (lf 16040911055) (lf 16040911055))) (node (node (lf 10551960982613844475918) (lf 688133) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12685058221) (lf 7896017206044386557996) (lf 12685058221) (lf 12685058221)) (node (lf 103971162662587912732344344) (lf 15234875406) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 974935) (lf 6936768486617095995412) (lf 974935) (lf 974935)))) (node (node (node (lf 1155205) (lf 3522847) (lf 87971265249306) (lf 1155205)) (node (lf 11611234443) (lf 1026919677798285319) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 9371972905825460846638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1022425979681292348) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5301723147) (lf 3359055) (lf 114360215797796) (lf 5301723147)) (node (lf 3288719401) (lf 1117019160351539302) (lf 3288719401) (lf 3288719401)) (node (lf 8707800064226900869260) (lf 9298122885732774887482) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 6789194529629104635916) (lf 909411) (lf 909411))) (node (node (lf 117657878806662) (lf 3252619) (lf 114361960628286) (lf 117657878806662)) (node (lf 11437512784544570687526) (lf 139651667968076) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 51133264076821) (lf 1144050653250650196) (lf 51133264076821) (lf 51133264076821)) (node (lf 958515) (lf 7010591488410552565774) (lf 958515) (lf 958515))) (node (node (lf 12013887651) (lf 16644087928) (lf 12013887651) (lf 12013887651)) (node (lf 17114325179) (lf 8486421102795223040044) (lf 17114325179) (lf 17114325179)) (node (lf 1117015867454455960) (lf 1022425977131155478) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905775456473) (lf 108861583835156) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 335877) (lf 3440943) (lf 10335535130) (lf 335877)) (node (lf 90673421238059478307651620) (lf 1135009369605242938) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 7896125296833490157620) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1022431477910601798) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3473751) (lf 855775194974240806) (lf 3288473613)) (node (lf 12550840499) (lf 117659287601196) (lf 12550840499) (lf 12550840499)) (node (lf 114912858300559) (lf 9371873843126332932172) (lf 114912858300559) (lf 114912858300559)) (node (lf 1663147) (lf 127552744914956) (lf 1663147) (lf 1663147))) (node (node (lf 10805780629) (lf 3359103) (lf 8560262135479863541828) (lf 10805780629)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 9371981940512506298464) (lf 52232641470535) (lf 52232641470535)) (node (lf 1859763) (lf 891790797853736974) (lf 1859763) (lf 1859763))) (node (node (lf 125906229502117) (lf 918828887084204037) (lf 125906229502117) (lf 125906229502117)) (node (lf 104466222612640) (lf 9298194935630231552044) (lf 104466222612640) (lf 104466222612640)) (node (lf 16980386013) (lf 1022418281220735008) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 8559982887014198624278) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3473719) (lf 7305793446681575456800) (lf 1384593)) (node (lf 8707709974640019669132) (lf 1144027563506122759) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9150548929844295155764) (lf 13758980235) (lf 13758980235)) (node (lf 9076870067985174806694) (lf 14496325720) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 3375461) (lf 114361021104176) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223439) (lf 8486529206778466173004) (lf 6510223439) (lf 6510223439)) (node (lf 16980484301) (lf 7305586271203111387150) (lf 16980484301) (lf 16980484301))) (node (node (lf 4228128791) (lf 11678048302) (lf 127557308317776) (lf 4228128791)) (node (lf 855787295844221082) (lf 138553901154406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114405) (lf 5903651739295679725588) (lf 16712114405) (lf 16712114405))) (node (node (lf 1035920284480454790) (lf 837765192095219717) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412161093) (lf 8412553062806469427246) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051153) (lf 972867686110003236) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902529086) (lf 91269531746326) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155655) (lf 140204243271870) (lf 101165136543766) (lf 155655)) (node (lf 3288670247) (lf 927837189676056622) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 8265060175009817395246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555800657) (lf 792724802137096230) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379454317793767374980) (lf 3309881) (lf 7674737335355692335136) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 126452763508820) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 9371954894725486215220) (lf 1663115) (lf 1663115)) (node (lf 8121032807) (lf 1859678) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403094675) (lf 3539301) (lf 7010609525898806263864) (lf 10403094675)) (node (lf 101716973740197) (lf 113261777895476) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223377) (lf 9298194953222417596492) (lf 6510223377) (lf 6510223377)) (node (lf 909415) (lf 5903651735997144842254) (lf 909415) (lf 909415))) (node (node (lf 1812127759) (lf 12482723845) (lf 127558113624156) (lf 1812127759)) (node (lf 33539064504365) (lf 6641611587432091074604) (lf 33539064504365) (lf 33539064504365)) (node (lf 48934106603593) (lf 124803965763596) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135043461982748852) (lf 720657310548230164) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1335435) (lf 3244301) (lf 118757322850326) (lf 1335435)) (node (lf 12416589993) (lf 1144009971924451374) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821735768226848774) (lf 8265105211006091182126) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709555343520) (lf 1044959919931719728) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 9887797105876965343236) (lf 3342661) (lf 7969822192339821985828) (lf 9887797105876965343236)) (node (lf 105015105904783) (lf 1144031961552699397) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 8265069188806141919290) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117020816129425608) (lf 7674521151578461880332) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 810731505810817156) (lf 3441009) (lf 114361826410556) (lf 810731505810817156)) (node (lf 3825623079) (lf 136351925076026) (lf 3825623079) (lf 3825623079)) (node (lf 1761491) (lf 1035945568885194836) (lf 1761491) (lf 1761491)) (node (lf 1144045712428351662) (lf 87970459942926) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1297089471455625232) (lf 14362386518) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228341807) (lf 7600896322462261133356) (lf 4228341807) (lf 4228341807)) (node (lf 136904298930391) (lf 1022420479438716948) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 7010609506107596963860) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3260709) (lf 101165404979226) (lf 188423)) (node (lf 12550758539) (lf 1144013269854748677) (lf 12550758539) (lf 12550758539)) (node (lf 4899528773) (lf 9372080992216517935150) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 15235252284) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 783705509597364358) (lf 3211601) (lf 792724800190939174) (lf 783705509597364358)) (node (lf 11879702697) (lf 1135043453861691397) (lf 11879702697) (lf 11879702697)) (node (lf 52232238784583) (lf 9298185936127558189114) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 103363488743436) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 3473785) (lf 1044939574134685758) (lf 5972893719)) (node (lf 8120639541) (lf 126457662455886) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632900) (lf 8486529212276024311894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 846754801579950094) (lf 811059) (lf 811059))) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341489) (lf 1008900880974118956) (lf 12819341489) (lf 12819341489)) (node (lf 14765605018) (lf 1022438071759241238) (lf 14765605018) (lf 14765605018)) (node (lf 136905641107641) (lf 9932881940) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598057) (lf 3244337) (lf 7674593220167616217120) (lf 598057)) (node (lf 103915460059277) (lf 1026932874152804428) (lf 103915460059277) (lf 103915460059277)) (node (lf 15638012101) (lf 927840484922605620) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 15235334214) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731956877) (lf 3277145) (lf 11140841510) (lf 9731956877)) (node (lf 837768498751226002) (lf 138550008840236) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 131405532684431) (lf 1144026463994544204) (lf 131405532684431) (lf 131405532684431)) (node (lf 893005) (lf 7231790287708884205582) (lf 893005) (lf 893005))) (node (node (lf 14564139161) (lf 3506559) (lf 127556503011396) (lf 14564139161)) (node (lf 94905178124558541550665770) (lf 139652339056726) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038389123694614) (lf 9371981942711529554020) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 118756785979406) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412526040113757855876) (lf 1008900880973791237) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4765294659) (lf 7527082325669036064814) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 1022438072430329888) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 7231844335302459260950) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548875) (lf 3162371) (lf 7674701301061115166742) (lf 548875)) (node (lf 3825541157) (lf 963865983540641797) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 9298077843139431333934) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1022424878693253158) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3473723) (lf 936836689732173856) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 136347495596039) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 42336231399437) (lf 9371981916323250487348) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047258153) (lf 6493893502061884063756) (lf 7047258153) (lf 7047258153))) (node (node (lf 12013723795) (lf 3457383) (lf 107764488110136) (lf 12013723795)) (node (lf 103916265447573) (lf 125356405981236) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085573265) (lf 963883575726997582) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 8117261024846317568014) (lf 8523735143) (lf 8523735143))) (node (node (lf 6375563279) (lf 13690830853) (lf 6375563279) (lf 6375563279)) (node (lf 1423171021246464044) (lf 8486285994806401679404) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 66526963769431) (lf 1022405085873045518) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 7305649324896429572116) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3244303) (lf 10067099670) (lf 1597603)) (node (lf 3154485291) (lf 98964972666932) (lf 3154485291) (lf 3154485291)) (node (lf 127007486189767) (lf 9371909855430677545006) (lf 127007486189767) (lf 127007486189767)) (node (lf 811075) (lf 1022431476971077688) (lf 811075) (lf 811075))) (node (node (lf 112711552868493) (lf 3260743) (lf 103365099356196) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 1035953267547095140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 9371873833230728282170) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129196200) (lf 84671790792716) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 188435) (lf 3359091) (lf 120958896275516) (lf 188435)) (node (lf 3825524759) (lf 13690896460) (lf 3825524759) (lf 3825524759)) (node (lf 1728659) (lf 1144037459110920276) (lf 1728659) (lf 1728659)) (node (lf 1657385143260479536) (lf 747675609777618958) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1335331) (lf 15033491552) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9150422824656682041388) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904298930377) (lf 1044959918052671508) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528306077785) (lf 7969849205141493235732) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1237127) (lf 3309863) (lf 104463939911706) (lf 1237127)) (node (lf 33538124898341) (lf 102263507550266) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416069) (lf 7896044232040197341236) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 1044959920871243838) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 927837190347636870) (lf 3391829) (lf 7010591501604692099110) (lf 927837190347636870)) (node (lf 797232803100295312) (lf 1144052852273938437) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232104501263) (lf 927853679062138956) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 107761535320076) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 3375485) (lf 891820484667686980) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 14362001492) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726248130400518164) (lf 9298276023513268551766) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 855762000834707470) (lf 2007267) (lf 2007267))) (node (node (lf 95119098552483) (lf 17046683655) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819243169) (lf 9298122878036193493036) (lf 12819243169) (lf 12819243169)) (node (lf 53332555767885) (lf 1022405086678351898) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121531563521802424) (lf 6936669408524805292054) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384583) (lf 3391797) (lf 7231952427191074488352) (lf 1384583)) (node (lf 130304007577741) (lf 1135019265344110668) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 9371873829932193398836) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1044959922079203408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3318163) (lf 101166881374256) (lf 10805715085)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071971074416656526) (lf 9150548943038434689100) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7315693613) (lf 81373390077966) (lf 7315693613) (lf 7315693613))) (node (node (lf 12550627467) (lf 9060384773) (lf 127556637229126) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 138553498501216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 9298276032309361573990) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 5682272796012252938260) (lf 8389566549) (lf 8389566549))) (node (node (lf 88859811084653856798556166) (lf 1026915279751708677) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 9150395804158429397038) (lf 13624713411) (lf 13624713411)) (node (lf 8523620447) (lf 15235022880) (lf 8523620447) (lf 8523620447)) (node (lf 139104597409980) (lf 87970996813846) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 104463671476246) (lf 1204357)) (node (lf 7046897705) (lf 1026916381478387758) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878448541828) (lf 8486430111093989425198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961617) (lf 1044959919260631078) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403045515) (lf 3277117) (lf 120957017227296) (lf 10403045515)) (node (lf 105015240155307) (lf 138547525812308) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132458639373) (lf 7896125300132025040954) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121032745) (lf 5903624713299868942348) (lf 8121032745) (lf 8121032745))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 12348801080) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 139650057355316) (lf 134702322458773) (lf 134702322458773)) (node (lf 8265082710607389065360) (lf 9298122896727891165262) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 6375858199) (lf 13825515598) (lf 6375858199) (lf 6375858199)) (node (lf 103916399665325) (lf 7527082324569524437036) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526426865737) (lf 972855591482097678) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040503) (lf 90169885884436) (lf 1040503) (lf 1040503)))) (node (node (node (lf 172037) (lf 3293461) (lf 7674566195271317061658) (lf 172037)) (node (lf 11745468587) (lf 1008905281637974068) (lf 11745468587) (lf 11745468587)) (node (lf 127008023044291) (lf 9298167915131978907694) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 15235219512) (lf 1859779) (lf 1859779))) (node (node (lf 918828891447050372) (lf 3440973) (lf 7969876235535350530084) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1144039658134208517) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1144016568389894202) (lf 130306960629901) (lf 130306960629901)) (node (lf 1007725) (lf 87970325725196) (lf 1007725) (lf 1007725))) (node (node (lf 963853893275631750) (lf 3506547) (lf 107764890763326) (lf 963853893275631750)) (node (lf 4228177943) (lf 126457528238156) (lf 4228177943) (lf 4228177943)) (node (lf 51132995625029) (lf 1117019159478976596) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657384043480219696) (lf 792711606051405838) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12013838499) (lf 15435874309) (lf 12013838499) (lf 12013838499)) (node (lf 1040447) (lf 7896125292435443646508) (lf 1040447) (lf 1040447)) (node (lf 1117015867454570648) (lf 1022413882503069718) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466033208) (lf 882786897133862932) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 598023) (lf 3522861) (lf 114359544709146) (lf 598023)) (node (lf 26941055082509) (lf 1026922978548154426) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 9371783757939645825076) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 1044959921273897028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473615) (lf 3359063) (lf 7010609516003201613862) (lf 3288473615)) (node (lf 483379) (lf 112161729380396) (lf 483379) (lf 483379)) (node (lf 100949364644900102929432590) (lf 8486430127586663841868) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958059) (lf 990868890144440332) (lf 1958059) (lf 1958059))) (node (node (lf 10805780631) (lf 3473789) (lf 8560226106682844512324) (lf 10805780631)) (node (lf 16711622825) (lf 16643981396) (lf 16711622825) (lf 16711622825)) (node (lf 52232775721031) (lf 9371972933313251541088) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 7674728318260832927758) (lf 2023635) (lf 2023635))) (node (node (lf 99517413531813) (lf 810742499852582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 12416589985) (lf 9298185928430976794668) (lf 12416589985) (lf 12416589985)) (node (lf 1567305453124878412) (lf 1022407286104293408) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 1024123) (lf 7674539171474529533974) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384581) (lf 3522869) (lf 103364830920736) (lf 1384581)) (node (lf 8707709976289488486564) (lf 1117005965339246599) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893214411) (lf 1135006070466052148) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266394278) (lf 1022438076188426328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 3473761) (lf 104465416306736) (lf 14027071633)) (node (lf 33538930286613) (lf 123156980039726) (lf 33538930286613) (lf 33538930286613)) (node (lf 53331750412365) (lf 8486511192379956658252) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 6789077437138304417806) (lf 16980484325) (lf 16980484325))) (node (node (lf 4228128795) (lf 11543085063) (lf 990906273539784784) (lf 4228128795)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270019068102) (lf 1022399588180606988) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852433461) (lf 7969669061156398088212) (lf 7852433461) (lf 7852433461))) (node (node (lf 127005338427555) (lf 1144008871808172037) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 837765193840148526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523604047) (lf 1022421580024102948) (lf 8523604047) (lf 8523604047)) (node (lf 2089087) (lf 6789149499130388987926) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 108861718052886) (lf 1204359)) (node (lf 15637749927) (lf 1135002771930857477) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 1035923578652622894) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709823844560) (lf 1022425978875985968) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624369291) (lf 3195205) (lf 6789194542823244169252) (lf 13624369291)) (node (lf 131403519221927) (lf 1026938369496236039) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 9298077849736501100602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915977) (lf 5682272791614206427148) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980840614172431630340) (lf 3539307) (lf 104466221613116) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 117660227125306) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 9298276019115222040654) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040911023) (lf 7231844330904412749838) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551960982613441822734) (lf 1089620) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 16980091061) (lf 8264952087519248678956) (lf 16980091061) (lf 16980091061)) (node (lf 103972048106303450790821912) (lf 1022399588717477908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114800375) (lf 96766955749396) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1220741) (lf 3211553) (lf 90170288537626) (lf 1220741)) (node (lf 11745452195) (lf 1035926879268028468) (lf 11745452195) (lf 11745452195)) (node (lf 8486466154191170060422) (lf 9150620984139798331438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 1022431477239513148) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5301985295) (lf 3408207) (lf 118758262374436) (lf 5301985295)) (node (lf 3288719377) (lf 1117019160485757030) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132620) (lf 9371909862027747311674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 7674638245168773726220) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3375481) (lf 972881979425620030) (lf 1253401)) (node (lf 11437512784544570687510) (lf 13825114190) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 48933972254741) (lf 8486511197877514797142) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 828740403070435342) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325167) (lf 9150503889449974857772) (lf 17114325167) (lf 17114325167)) (node (lf 14832787611) (lf 1022431474689376278) (lf 14832787611) (lf 14832787611)) (node (lf 136905775456441) (lf 936830092662407188) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 598021) (lf 3457327) (lf 127553684439066) (lf 598021)) (node (lf 90673421184014633310388236) (lf 1144016568389681157) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270279) (lf 8265060178308352278580) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957261) (lf 3490135) (lf 104464745218086) (lf 5435957261)) (node (lf 12148170915) (lf 123156845821996) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967751) (lf 963882476215369804) (lf 131405666967751) (lf 131405666967751)) (node (lf 1071986468854513834) (lf 5534689832924518449166) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12416393365) (lf 3383707) (lf 118760409858116) (lf 12416393365)) (node (lf 34638710399019) (lf 125358687682646) (lf 34638710399019) (lf 34638710399019)) (node (lf 52232641372183) (lf 9298276029010826690656) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 8560181040999756775438) (lf 1728691) (lf 1728691))) (node (node (lf 6641602578041397330052) (lf 918828890909671468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 104466222547104) (lf 9371981911925203976236) (lf 104466222547104) (lf 104466222547104)) (node (lf 16980353229) (lf 1022420480244023328) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 84672461881366) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1646737) (lf 3522871) (lf 7674728328156437577760) (lf 1646737)) (node (lf 8707709976289488437388) (lf 117653516222469) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 9298122882434240004148) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 15235481688) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3391845) (lf 118759067680816) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465169) (lf 9150611993433217990732) (lf 5436465169) (lf 5436465169)) (node (lf 16980484269) (lf 7674521152677973508110) (lf 16980484269) (lf 16980484269))) (node (node (lf 6375612439) (lf 12080021509) (lf 120960775323736) (lf 6375612439)) (node (lf 855787295844155546) (lf 139653412798566) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1108004270018969750) (lf 1022408384273760268) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114357) (lf 84672327663636) (lf 16712114357) (lf 16712114357))) (node (node (lf 1035923583082487942) (lf 837765197128482862) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 55531042054213) (lf 9150422825756193669166) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051105) (lf 1022435873675477028) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902398014) (lf 7010555464011580047382) (lf 14093884496544902398014) (lf 14093884496544902398014)))))))
set_option maxRecDepth 524288 in
private def p41322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4e1c48baca6232e8c1c48bb2a61f11442d1530d904a206a985c841034d4c2621f84f290f7251443d53078eea24ce4a289330e9521be4a9886e91cb24f44725305921e223a412c94d10494c0e0b2930181ea021a97fc38b0712275a97ec4690f954bee07b8086a5f30fe42a352f7919a152240fc069103e239a55dcabb10394bd64728abb927a2322422c93d10892ae655c8abb010d4bce0768086a5e3059c043436b84620e2c1b552ef828a054c2b152ed8e421204975c80d25d31d5c2e152838e464a0a973c7a525cb1c6c40352e38fb60eac47c52c78f3a4b1a95dd2bb100d236e4a288daa5c318f485e52df91f6231296ec0f9010d224e44e8892a5b70b1415752d990fa243e495890ea5af17342e152418fb60eac92052d58fb60b5c1d48366894318ac47e88b30c8e096c250495d92ba22243fec7d90ffa1d0c1b352d3a3ae253a968c395238923ce4a988f2a59f253c45ec95f1179491e3169246a59b1e4c38787faa59703ac06452c98db21d6c2e452c782620d0a962c41f0cc149fe23b84b8a31f119c043518da31a0e048c782e324fd47163f887f30ea64712961c81f00d1463636e8245048e4632960c841110724f4441488791de221a95fc3c110154af633786aca5771d641bd52b98e121fea48dc91b0d914ade2ee92b70d9e1fca95bc5dd0fe24ad63a885c2a56704c481752b18f4e2012957c41f22d949e63af82e305ca49e42e552ad8a5a00c2955c53d227d4aa62e2875f07054a9e3b78c74902320444a852a589f21cca951c24107760dfa947d28f11b54a863ac880ca39f05bc24391cf253d20063ec8800a53f091c0b78380a53b01fc94dc08303594a6638a880091f31e5c3ff4813902623e2916c069245a0d3a94bc10d027916de2c285628b6716cc04185b6a52b1e9c949c3bd101115fe1de880c8af315fc3ab8578a5231c5c3ec8797076a1ff2947c94512c54a36241847f00614a2e3ec87df10c64a1a944c4390f5219f427984e9055203b406352878fb21e4c38787fc8ccb18b433252858c6a1c7421c87a90cf94a0e1e08806a503087c10c8654922b18d431c81fa902f205c48a86c8a4ff0b9493ec48724f149ee04f816d24f31214018447988fa11e401852778d02198a93ad24f12c549ce31b8639006149c63ca85f10ff549be4ab88b9925622e2936c5e10dfa1fca935c72f24d325444a98924a4cf464c49152658dd2492c397885912be248a931c70124354986384925f8fb21ff292ec6330f021bdc32a525b8376080292cc2410565495e31986fb2435495615d873290c748d44ae4815902a218a929c66324a32174927c94512194936119828ca49708bc15d828ca4931b5c1ca837a922f245c3645247883e1992922c90f12562372921c80324660a32920c2d706cd0a0e35d86c70e660a0c26a523f84660b5c1b7523d82b604d291dc5230ac148de36986cb246d48e629385c28ff71f643fd52378f02195291ac95f129d217e495885ea467217c4958964826f033c066802500f604da918c1f90e3e07f2917c05103f21c7c8ff522d910a207e490881ea4570fb421e429f80a219a414f81fa8647010410c81b503c50c6618c8753064548a6028821b053607e2058c03d04da02c2913c5270b89489608581090ec1488e16e837aa44300fc3bf812aa43f1d643af8576a42319bc2309210a11706d40f043f380a60fcc23b843aa10f0e2c445507f8436086413b507da0fa1124223907ea0fb421c227907ca107487c84584472105487e226845320f9487622d845d0971486e11d86de801f1c7423b86de8003003c0008543080548460289210a433014410e80868247041c0915217820e057c0915215846e1c04909c47b0dbd48460fe802f087d483e0298461010d483684d872b2121482e1e5906ca41309c49005207820e0c440915205a40202cc901c70104ed480601e80b0a3ff086402881b503f947f614d91fb80a2086c0ff4005801e0014000806908422064454c94b115147e63cf91f4a3ef144404351f58e460efc40351f38dee1e043f751f186ae0d6404351ef8fb21e5c1db8802a3db11ac04351eba3d21f9c4a78817111224bc1b386c50e9547a635a86bb0e960d9c8f3c933128a22328f2c1050251478e03d85b4a3c322ec36488131239477e29185850ac1477639284f2a3b7149c8cd85cb23b3121421e51d792be22228eac7d905ae1e5c1b791ab0ff9146e8da860e8a2b145403f851aa3a71bfc8e151d186fe0df436887530fdd473e3af85caa39b1b7412282472317462c2e551cb89ee184a8e4c23b07260dfa8e3c1a1068a0f628d1c62b0eea1bbc8d151c58da20dea8e1c3a10fdd470616e8320a37f161430751bd8c66194a8ddc47b0b9146e61aa831ca36f11943e551b5a32623c20cdc131033546ce2068030a363149c8d7c4810b8546b624085caa34f1dc4379838d0fc1467e3ec91ac91171f648d38817129e467c445881112c246b63ff88010e721acc3f0519f86d21cf48cf51ab92c246a64a9888aa34f1f64444895d06d21d0c3ff51a585aa0d9a8d1c1c50c8d468627b860ea33f0dac35d87e0a33b119c357519b8902466629385ca922f254c48b51978eca1bc43f0519587da116c3be8414a327257c4ae51919026259a8c7c5c90ebe0e028c6c5c9231714b429780308d531794238841f09a11a9e35380850d51) (q (ReplayFast.packedGroup 6 0x21a99cc10d02694cde379928aa63f1da42ca87b28a5715e42bb852b02694c063be86aaa58b100431f528984660dba932c2290d5d492e3cf9206a48703ac06644eb8daa13aa91fd1170f624602905c3ed087d245e48b890aa40f1c8440252058b121eca8f5c775266d47a638e928889431bbc25042838e320a0a8edc7d9248547563eb91eaa34b01349b747d5803a1f528c8c2bb24c9257e01e92048d6f1adc8f4495387664d6a329c6330ca50a463168290929b1e64962494b80a6476a4a2c3ab23a91aa638886a8928718b48c8493d8fb24d5249dc757267124e63ed91a4926f18b498f4935844e4c02495c7a326910dae3ed836a92531c349254137809e04da490c3a7247d23e63ec88f8923b057c9034909879a482a31fc62b0c7d046e01b811a8cc318b433041c9807207220e5c0390395071e01c81c6880b00ec20244038076100a203c03b080d02a601a80a8814b00d405240a7806a029a055c0350155047e01b811e8183011406041ef809207ba090c0370241102601d8408839b00e40e6411d806e0472211c04b0845109602584248843012c21044278096109a3ffc7d90ffd198e316866290a3254c42848b592a622d2467c953119d23fe4a988fe91f7257c48e48d792be2422457c95f11ad228e49088a2908f24844234829924220a2434c92110d122b649088ae914324f4450484d927a2132419c93d1065227649e88ac90ff227443f4877913a21da42bc89d10ad20f644e883c91bf23ec46f48d591f6235245dc8fb117520ee47d883a923724ac48d4913925624a2480c945128521c64a2887091a3251446848ed928a240244dc89b11d9229e44d88a691d3226c47448cb9136232a458c89b116123be4778912913323bc44c486b91de21aa427c8ef109d212647788488ef325343bc489f929a227a009c94b0025212e4a5884a8ef324ec3bc474b92721d2a497c9370e95247e49a874a923b24bc3a546c9923e1b2248cc91d0d91208e48c86c880d3208c0344821904201a240dc81b00d1206640c8068a4ef1c1c3169276a5331f6494c43678fb60d9a1b7c7db06dd0da63ed836886db1f6c1b647df8fae1f7a3f3c7d70fcd1f963eb87e4a32f1f5c8cb48038fb2200a320c62b0c81191631586448c8718ac32146478c56191a26dc05309b54d7e026935ea69b18dc9a6523d809e48f2991c77f26454b2e02692caa57f1c8c95f525b80a2496a14fc21b053d48be10c922ea463014491840b181e202c2940c633250148ae029922aa52f013c94b52718e2a49c2845c2192115485e01f9216a423087c9084123807e048a904c091241107e602881f883f701440fd41fd80a207f2100c051040110fe029843e8887014c221443d80a610f221dc05308751106029844083ff01440ff41e18082078205bc03d016d02ce01e80b2837f18e40df43f78c6e0fda094c03f0251049601f81248197013406540cf809a033a33ec6350cf9479601f91e48273013c09c413d809e04f209dc04f0275033602680cc818f013406340c9809a032205ac03d016902e601e80b8824f00fc0934135809e04d2095c03f0255195631986548cb318cc32c467b8c6a19ea33cc6350cf119de31a86768ceb18d433a41df8082077a0f3c04103cd078e02081e283cb01040f244138086104a208c0430821105e0218416882b010c20a4419808610628d3c7d7234d195e31986568cb718cc32d51d9809a47629a3c041268d24560288914a32b010c8ca53738bd2163c8c0537184b2095475c480f89021b7a009c80f00254dbe063809901361b7a9b6d0e90e56438a9b5c68721d14da62c79026a6cf441487f87b121dd0fd621f863707ea1d829b2c5290a5600c29b1d077224e1834895530f829a00ec98751918e1e198a462c7d90e2a135440191911189476607684dd26bd136e26d91d8a6c31d3c3aa87caa6bf026c064535d809a0144158535b8e2e17dc05f91ef24660a4a68bc5f70bea345a9acc6ef038a09729abc0530af14d56389879310054d4e23884f709a94d467a9828721bd194e3be91b70ca54c263d1857b0ea21f3a3eac02909064c223e9c7d30e9a1f529a7d3170c514d3622f846507ed4c5e2d79316a697056c0ac87cea69316b42be534780de00840f14fbf8b5e189a7ddcfbf1dd613247dd50359e3e3f9c0c39034a68b40e47f581871e454d0e1aa83189113253c4af888925a94d068c988fca67f274c1d389daa67b18b4389879b2679254630a88f391e6254299ec1ed0cc525763eb895ca677292c2ea8a4ea6731d442b587cea4a3494414653378c5623f4436864105fa19fc1a287cca66b1db437587e18fae1f8242ac92b10a94cce8578fab05f2442a3f1c7d70fc5469611991a4a6630ae41465235838a42824aec7e1246a2572461c92b11854c3e29f930e8ad315a43b05323807e0104991532f85ce1d82996c7db04660e9c1b3490385fa21ce481892b10e5214e480894510a54cae43682fca4a7217c44751e7a3ce1d2a148c7130f3607b4929829090b3257c42c53298c7a3a22993c2051c2d4c369868068a64b1e8c2d387ca921b24344a288c0a6470d5418f53219256240a98fc70f0cc1207649e881d00d12aee55d8068a63b24044a28954a63705640435319a6064c043e753178b62021a980c163260124c64a989310e954c3e987811d262b238c418c94d1061) (ReplayFast.packedGroup 6 0x472aafc091016555764248836aab70fb4905869b082955663d388068183022c0605557811e039c06447fda326475c3fe55558fb6554c48d888f12ca1ff2aa9c73f0e8e554692f954fa3560d9aaa6c22103c549ae93587deaa97088c0f0518f8086463aaa4c64f0831551e293857a919f233c4a0554592021ed2aa1c7670f161ed44a3893f2642464c31f95418d66497aa9fc8fb127d54f698e863e8e871d0c1b34e7b9cbe385432f8e7aaa7714f408e55398de61dbc3f05537a7b61f8a9b2d3650af554d63c9928724ea24daa99c7590ebe15ea905c45b241554c64808962aa5f06c40e3552d84d20782a95d1bd27ca482aa94c6f30fc9549e0b0812aaa4b05942da807f0359548e43187e4aa4313242b3551f85ca0e02a8ec41b09ad546e07780b8aa33055c09d551781d20332a8ac71d0dbd544e07380b8aa2321c417f550f8f060e6416e87ef0da20e02a86c2d3290d542e3b287e2aa13148ca4d53b98ede4ee2a83c37d06fe1d64a82c6d7100d533e37694ceaa0720a441a5501a5865402a2dc78b0ffd0f061e0945aaa03239c2cf439b8dfe0e6c3f754ff8de21f92a7ec10d027153ee169833ea9f308bca3c54f78dae0e0a8edc71723b553d60e08640a9e71c743d484390ce953c623686b0a9df07143ba8640a9db0edc47c54eb85a624caa74c3b90ffd53961dc94e4a9cf0e2449c54e58e2e2002a71c393288d53863b787e2a9bf1e0c3f752bb877a0e54a2f92bb0fdd53763c68932a9b703d40d654d98f060e7c3f754d7846e09eaa6ac2370565534e11b86dea9a3071417e54cf8802191aa66c1dd0641532e1a28340a9931c6c33e54c786ea1d82a62c1ed258d530e43f874aa98302fc2388293102a1b22a5fc86711060d3a9ddc785277552f63ef88630ffd52862d394a0a8bb2024405875928b952ee3d48760a973142c23b942f8e3a50baa5bc6f9296b1e148de541d8efa5072a44c7710de65222a59c67f267952c646788d8a95f1e7c40454ad811e00c2a55c6f30fbd52a61de839110161b5c91154a78f4219f2a05c77d281552963d09496a8ff0eeca3f54a38eca1f7aa50c7a3292d527e38a91eea93b1e7ca4b549b826252662c48562a92f1dfc1aa87cea92b1b5ca1554938262107c2b3549183ba1952a47d275267952363d48676a9171e6c0f6933d25b34b6419e5489871a1f9aa43c62d0f3624caa42c2dd06f9520e123837ea90319fc33b547f848250aaa3ec131202151ee118838b25a951e605f8719051d51de44a8833023551d647d894ea8e70b5c963547183da437a9a9c0bf0e324d4a9d6d3ad0ac551be098879d0b6f148c2db546d8eca4e3a8dcc77f237151ae36e827aa8d30b5c1b4546782b604eaa32c0ef0979518e10e81fea8c301f404081aca5771b2c36892baa8bf1d343a9880728bb1b5c1bd545b8e46090495d545980f6147aa2bc2dd063951560ab8134a7e3148c9f854458bde1c5494c84f7288a4d4aa29c831103551460ee944f8df6196aa26c6f90829512e39286dea893148c2a3544784760deaa22c1810c25510e16e8760a8832584a1fc8110fbd50f6375876d0fbd50ee04c80cea87308eca15543781264802a1ac1d104ed50ce0b18086a6ef11ec9bb54318a16176c312541d8f425072a17c43909d150b638e87510e9a10e433a87c30aed50ae1c89222a8530fc420854278f4a1c6c40253c987764f22a12c3550f994a3e9478562a847227446454218d661feaa0fc67f083619d2a0ec69b2811506e05f8f52a81319d433d86cb0e3e4a04a0481f8a83319fca0bc5830f65505643187e0a8271c7c33a5411836e077aa07c8d512b1503638186dea8171e8434d87cb0f9a160c1ab8561083619d433d86cb246250260da8654a80f16cc8ba540587da10ea9bdc5d3271e13dc9bd8958a80705cc2b154018fc24b4c1b448d38dda16143b985230b9e10042a384991172234a9ffc0bf1e854eb646f892e8bc317849d653fd8b5e1a7c3e553fb82e6405a9fcc21f03f14fde29f8fc6a7eb1dbc9c753f38806229c03453f18b1215829f7c6f70f021fb29f6c45f08c21f2a9f5c94d0f664fa646b893ea7cf0d543e946538d46194a9f2c6f9081e46f29f1c90f12994f861a2831aa7671bdc9d953df812e031a9eec77b26b611b43e753db902225029ecc10d27af056409a53d58a1e189a9e9c1ab23e14f4611586aaa79f1d9c34187b4a79b0acc15a823f03f921ae4358820a797057c09353c984820dea9e3c2d506d14f16173802702e14f0e0e291eaa783025c06753bf8d9646f29dec683258b1bb496253bb83ba0c6a91fd23f23114ee637987e6a76f10048b153b58dee46f29d9c78123794c063d180810b5a1f4c98087cea7631e0437b93af8bba1fb29d6c6fd0fd94eae04b92caa753025c06453a78d9e1fb29d2c10d02e14e8e285847709d14e863cf8804a73b1e644b2939d12c54e7e16482c7010d4e7648788db126e158433f939b8b061f4a957c441255d4e661df93978e46202a9cac2d506dd4e4e31f93918a8e2354482538f8ba64e3637887dea7171bf42ef87eca7131e9c8fa46a989ee1aa29c3c39523e54e1624085dd0b854e0e07680cca7031bf43f7537f8e424ac29bec0f703594dee409860ea37f17448df5379a35224e29bbc5db0b854dd636a8804a6df3c9c0be8f04a6b71dec3e6535584521aaa9a4c2cd0596))) (q (ReplayFast.packedGroup 6 0x11c437295ff0b9a1f7c57989571172244c24c872d08022be43be8afd0d0e509c57d56358dca57fc8d896350b9a592ab24d5cd16024ddc57787a709f25932b15d5cd16021e9c57b964909fa58ac5785649ab9a2c043d396492c9b481c578564b8e5a49a43ef564995ee13142f69647ac8e14548bd5647ab9a2c04aff847b0b8617342ef8aff15e61b943ef89591026183c2ca8afd2c5f0ef4a57562dab9a2c043d3897b12fa49e41bc8808a4f3172c2439278ab9b1c24ae68af7060a2bfc372962f2c5a1e243c9878b0f2a2bec57e8af50872169cb1bc5270aed58b657996372c5a2bd2b22c1d12bd158de579830515fe57fc2939636ac5b1544b16852f027a590e2fa92b2ac5b0c1457f95ff2c5a1f7c4a79641a32617d43fd563f887258f63d48576ac5f2bc42fb962f0a4e14bc57a813d25654c2e40e930aac771bec13d562fab9a2bdc1828aff0dca2bc42fb87092c5d58e633f872cac5f0c1457f95ff0f2e1fec4b088112c5e1f7ab1bd62d0fbe253c8c983b724bd58d633f94f315f61a1c3408afd0efa2be2b19c68b0f6558c617a8640ac5f2bccb16c5cd060a2bfc2ea8aef2c0b11ec2e155cd8f2e17bc38487fb12ca25844b389131022204cae68aff2c0a2bf43bd83950fe21fbc8f985cd0dc21bf457c8aef0a02183c39685830cfe1a043e587a115f5581638485ef0ff6258440895cd15fe0c1457b839525762c043c587090bde1fec4b189012c5a1a2cb02562d8f160c1457b95ff0f661654579400f8c6a003a9fbd16527ee4602b15c7210afd58a64b189010f65589e449896924bd5896aef8640ac270c1457f486581ba0b0c052882510c9550eaef87b28c8b1ecc9f48660860b584c182877b15fa1e0c5758af30f022be49368aef0802191457685dd238a0e9434592bb16020d1caa14645ac260c143c18aeb0bba1fcc32286ff070e2b42322c3050f062bac16a878115f22bccb09926d15de10043bd8afd0ea257fc3f986ff15a208c40e2868b2c4a23f43225613860a1e0457c877b15fa1e0c57587512bfe0e143f483a1072a584c5688aed0dde08c40e2962511fa1a2c3205625a3ae0db40b585c4ac47497c3608366ac4321c4480893305fe587e29a87b6ac3b1ed4b0dc901124d58663d48674ac2b54fc3dc4305860a17743f843058bc22bbc373830515fa5854aff8385275e1b3c37f86f70fd62b4457c868b072a2bb4118839f15d60b540e296190c82148447e91d706da05ac2e456198fb618ac16a81c5123e4c8432056158f1a585457d56178f62151ab0ac78b284e2c02b09c39f072a2bac16a8aecac2354c492f43058bba0c12b07d42908220fb42bb51b78c7e126445d8904a173106423391b6860b17843f687f10d961b8437f86f7070a0e7c5798aef15f210043158ad12bfe2bac0e2864711fa241c990887721720c142d38af50a46201458087950fb20b4c48f42ef85de23eab06c22503cd0c163e5830508ce106285cd5ff0f121e7c3d18b0115ea1f6429190b785a623ea182c7cb0f9e0d14115830503ce42e429e90b6ac171a6c3e85609883e49c42f8896511861342b02d1f315f157feaff8af90ee62bcab00c39f0fe157feb0095ff15d55806b008aff0dee5812b03c7090dce14043965605ac02536457f560384620d9ab00c76f15e557fe3bb8af2abfb1bf4a6c55fb84622b42afcc67f05721cbaafbc7090f161a2cae4925eabeb09dc13e82cd016549fe285927eabe7121420955f187f21302af7c2250d55066e1db819aa7c325944b19321120219043da81c127c157b63ac831aabab57544b255e985ba57a294fc47b253e130425c80f3240157ae0b695e9a3820c6c0af8124abcf077437d8276abcb23fc4925545aa8a258aaf1c68b0c82577c3da55e18d1618fa5f7c7650ee22fbaaefc8ff1281577639686070f6553d699094f4abb7464c92f55d984fe09ec0e8823d0061575e340863eabab244c39755d38eae1f42ae6c6e52b9957463b883890fc1573e93387faab9b571c57955cb8a4e1d82a48c6fb29215726933872cab8f17443b787de90ff4cf40f6891110fe0d0aae1d5c32479571628a851f01da13caae1c10f02224d963e187bd0ec104ce015802502664d92ae0d2252b4d56fe17c81c6ab7b10fc21d83f32a2956ee09c95b98222043c3b055b7811e039c90080b32aae031cadac4770e4a534aad9c23f03ee1c7c15755b182e251fc06355af8d961b5425e54a78d56529c35844c389861b3c25d55ad896e129c36f55ab85c609141c055a9910e20daac7c44707ce0474ac78402ab4f057409255a58df61952324c159043a0d6a255c6490956104aad1c81b2b4320c408e559f82c603a48c744f18f0a196a275c4eb09e1229e3069180905b100c453882cab3b02042dd559b81f2147aaccc07b0b75565e258851eab2b03cc28e559388c21102ac8c6cb0daa12faa69c70129a5563e4538838ab1b05942dd558b8e564622ac4c6810809561e3e486aeab0b043491e5583821e0e02935c6e524d55606226881caaff04c4a8c9026aafb1b3c36e8276aaf71e0c3fa5579845611b43e486b0aaef106420885b50b72008c3529316aaeb243c48f55738c9e1052ab8c1130ec155be07f811caadb06dc0f1556b843207e2ab4c64f0d610196032806300ce071c42488371056559e08d800b014955962a885b4aac7041c09255618202) (q (ReplayFast.packedGroup 6 0x5b2601d845125855b1e23184a908210c5618a8e78ad8b1e0c3c081e2a3871bfc3a791c2ad87190447fc8ff12155b0604b9272ad4b2b345b44df38db65a926d2d6a91be638ac17d8da4ad7f03546ca56a584fa553413d4d318d0e34c2993c2f70296046a72bc6811a09395672a8e57089e39ba700d6a5264e3802b5ec2fb2a5d5aee073808f018d5ae6020803d04f95abe36d875d0c6618e43a7827b04ee228cb5756b7a5861ec4442834ead6b0234052554d8c6618e4aa656b382c216f2b58c0e501ae3652b57c31d03c55ab60aa96ab820a0492b54d6a91b4e0bd46d056a985ee0be46fa56a7896202cab52c211041637c2b51c03b007237e272ac45708a63952b4fd69f1035361606d80e31b095a8640e881b104e559e4189566ad3f20c4090569d9a4a34a2b4dc3111a4d5a663a787ee9c4f023c0654e059c0a389c1038e169c0b08541058e049b5736ac2ad8d9ead2f040498753eda7da3a22afbc6e32bed4fb6319863527d934de0ae812a9a6734cc3408d36ad2b041c09453eda7da5a4e343868b16e5349e31986391461349631986351a4e1a0c69256918eaa1d6c2bd568f9d1239fc3d88e36ad1b18d431c81fcad1718cc31c822503c55a261128278a7271bb42009392ad0f396c29f8e7ead0b18cc31b8414ad0726044c28086aceb25ec4be8086ab2f39fc739860d1bdd52461978db4914700fc45153ed8c6618d497ecb750d022dea95ec463082939e60af812a9cc718cc31a8b550d022d4a6e5c68116453456319863500e201bc3554acd8d022daa559c0f32b2d2aae43582c2953f0c8c1574a958eaa1d3c23592fc951f1d543a793ec950b117c3e5484b90962062520c5f71a2928c611181e292e3398c73c855b1b95228e083809124e5207e31986350f8b020c04086aa8ce711ac328c0f90a3919263c087f48ae71c243c5925e88631e14a484007808e001c7824407903e167218bc6cb0da20aca02bc8ad11cd015637d91bc8013117c2dc40078ae6012c7b086730ade3d9c21883171dde001c7ad919507da28f43c2864b0ca23db2003c3171dde10c40258f610ce615bc7b38f6b0aa215cc0248f330a7e25c40038a310012101c31d83231e5618f417c8f6d1e861f143244009809e180c3008f271ec6055c07b8087243208647a182f91e55001e29f85510012001c02a805705d21e0c08f8a95106a20e445188e90806167424485d30bf2178c7b443178862012c7b086730ade3d9c2b980491e66479418b83150efe1e147958f43147a3d6c5208f6d043e4af2520c7b10c7a2aca51ec3ed082910c60258f610ce615bc7b38f6b0aa215cc0248f33010a10c4230845d08b647fc0fe8f6d1ec63d6c795802b0c0218f4203853f1dde4794ad387850c4e2aaa203c00900aa015c2ce84071146239a339c673010604ea339c6731ece012c7b080491e6648447b6813d0ae6012c7b0802d0056041421f8eef147a19443c284151eb614fc5478a850f6218f47a183131e5519462b980491e6619247a187b1151e290429f82f91eb63cac3288414947b012c7b080491e6619c43a6877f232a1df4b3a8f5b1e5614fc31e8a848ce7012c7b080491e6648447b6857302b6117c09c85b9020a1dfc8ca87c70efa3bbc7ad8f4306463cac17c863d147915ce0248f3300963d846ce857302b615bc22f8139005a56e4339843e94ef56e409a4575890213ba2b9c0491e66012c7b08d9d153e15cc2ba87612b7206ec53b81fd010204d253bc04b1ec23dac6ce85752b723d9c0248f33087219bcb3d94271eda29dc3d893d71e8529de56685f714ed2a7e0248f3300963d8454f86731b3a5a06adc813c953f3d9c0248f3300963d849058f5b2d0247fc9088f2b0cb23db431e8a85153e16245595681a4225a040ac87d2ad0304e4908802b0fa659fe10e81fcacfb04140aa8138acf719bc33987caacf306d40ef567781e24802b3ac1e30646089433b567385c609141bd53f98cfa4fe433a56718cb608948de566f8df2103432d566d8e0209f2b35c16f290557863b395e08aff1e7c2bf566981ee03e41ef566781e203e425e546581ee5192b32c0e927bd30562fb85ef18294ab636e8245255a170ab31c47b0bb6171a93cc75f24f1598620091b6acbf04d42bc565d8f2e497ab2dc5f70ff559662e88af2a9bf0e64a6f5657a82a1fea4a6c62d129957360ab8138929325243ab95cd25262c02b2ac7df27b61ecab29c2d32ca31e7447d564f8f4e2022b24c6610f66106c2c18576a3d300ac0fc4949929247a43ce8af4ac8f1dec9c553e3ac361cb24a4d3e315ee47a457a95cd1602252457e924b15e213f42f2964692934f8c57b91e915ea573458095ff0b1e592457887210902170c2e685e92c6a2bec38386870f66251c4a4890f10261984307964d883613d42745649a7c62bdc8f48af50b1e573458095ff27d62becb1ac7a5077a4b929f5c70b0c5a1a1c9f553e3a3d22bd49bb93e315dd58b60ac813aac57235c4a753e3860a2bfcae68b01077a52bc973945d10162bf457d83850e0a1c848cb86870c5a2bc49f18956a3d358acae68b010f4e25f438287070e16203457d8af10c6a12048cd816f23d158aeae68b010f4e58ac9ba85caac5758b4ae68b010f4e25ec4be816d02de49cc3b0962b26ee2bbcb24963526ea170ab25c95712261cb2b1ad5cd16020c1457f963515e2) (ReplayFast.packedGroup 6 0x116cb7456bd890a5d4a102c2052d79567e115959eab7f083cadf55878456561aaadc4672ab55eae2f794eca7fb1e849fe53cf8f1a4f3a9a9c5ed26a512ae23584aa89bf118426f570582ca5c12b76c2232dd955a61129568ae4f087cb9345178c3a145aa97c2052a5d578637195e09be71b346f9494d8e222532060c0d3018154b6110952ca93f17dca4f49438f26250a49bc793126d24863ed8920923b00fc48e4aed92922bb2bc5c0e72f155b7e04796deaf530574ab14007808a001a51ec45b1479389e0738e26ad0b1194b4254518f0a5142a02c45b2809136e22e84daa45f06d4917522b88b648aa845c0412115589e1d5962724815e9e11883ab06cd5e963d293f8af4705ec0bf8f3ea8835104b2e576d85c25db2bd0d4152cb95e7e0ee9451096a59b2919d23328f15b360a696ccaf3b475c1b3579b8d661aecaa8579988da16f2978c22725e102d6209802901695e5e11081deaf2b08a43585793926221e419e431582be0c52bc8c45501ca2062bc7c0f301715e3623485b8862b0c54189578b811e555c39280c6af131c949ef40578aae1804bc480570b395e262ab84c708415e1e3d4867aaf0b011c0a3881ca96b077ca5a81e0af071df432a57818d9e13babbfc5a70af15df639284ecaa93119caa4553b82020534a9d577b82a61ec42d1577981e25d32bbbc0eb27bd5dd636b86dd09e55dce07984b12abd21a636586d704ed210e4348842a3db08a48f6409f813e027436f577181f208a4167576f81ee147a26fc66709be10f2940d28103f95db616f8030aad706d4ab5576ba3165da60b68030a5f7055c97d5767853203ac8d254498baa5122bb2c47109315d8e3a887570f9d24ee2bc87a3127615dabb0c45d0879566639188050eaa1b7a15ac07f2b310ab615a86d705590a3e386828eaebf18b438388168c931fc43bd87831625151637b86488977151425d8b50aebb25a440056dd92c246a4a34483da7823bba0cdc83d0335575e16e8391237120f641e896923dd55fe25980912592024a25dc5452e96575c2e68b6f255655fc5b689af0b861d443ab852d0976058c3e744bba53a51840d696dd01ee12eabadc52f0b8555fe2a2975b16ba5d2caeb85892afd5d6e2a285cd2e9648e2bacc38b164112ee25d9757a89a12fabaac4bb097e1be451e574b96de11ec95555d7aa4a4b962e69238a043255c99086468a8b151481085d10b9a173c59d901188f648e27d7c1572671151681085d10a8a2e142f78b650f2a3ebc2db88db12c64ae27d7d0210ba204c45b24f778dc6575a2a2c5cd204217442e78b3b08f6042c91c952525ca15126e2c0e9275115162e88b650bd21614291879d026216dc46c88df1f5e2ca4a8c90111eee37046e283b30a8a2bfc498947f05a62c527d7c7db07520b5c7268faf0a8a24ba972d23916ca17a41de83bf16522bfc3ce81310fb616dc46c91a9124205ac2e350218b9a2d642e98b2f08f65d5491c952520420f241e683bd163a48e45a781312afe163c5ab879f293a1f3c58487510712172494b900ca04348e45a792e525da1d5c3d385c9252e2d3c0989525167e4a6c27e90212e96163c5ab574b967e47e457993c12e955d562e685d3165e11ec0d08b5b0bde171c2e1816b0a4e2d3ca76819b1076259a085c15d024a558c08585c8aea700a4016852d02e21722ba8c4fd2e955d3e077974d81224802ba5c0bf1ec54a6e07b929b0a391ade35b9400ae931e642c493eaae8f1d94b2b52ab96a217545995171a5563ec28b5c23312893d967b29171099245aaba2d19325c54b96b6d94af25ca2cfc5ab8b550f1e163c3b293eaaadf0504ab75743a586239c2d043f389d6482cb8d83f30e3a13baba0c4112e360fbc274573f81c64c2ab9ec43b2dce10faab8c1152ae15cee04580d3014d5ce61f39710ae6f117c04353158e3e1b7a2cfc45d09c210ea08ec11d262a167ab9ac8b100d15a9e07996a6ae670234b8b5731811a037c9869716ae5f11ac37d86b0ae5b1864b95c1650b7909fe236972a84eb09d4368827eae570594b6e46698cd21abab94c02524015c9e33781fcae4b119c20a572388c210fab90c1df00aa078ab8fc0ef01655c760779200ae370fb422d8410ae3311942da571781be124c0535715811a029ab89c7a72db55c462248420ae1f08ac043570d907e069ab85c08f01ce02cab84c225241d5c1e390880aae0b11a430e85baae0702444af5701820e5b2aac0c04b2b015bfe00b801f010d5bf60db82e6adf7005400e8086a44348840924313a44a0492183c313060e1d82b7cc449098e1422ab3c8252acd56a6ad48120adef125c05356f580f601fc2de451788d203dc28b56f39262242c33256f1824e48869109224addf1e8c3d0843eaddb0c1c0f156eb8a1e4c5ab74c3ed241610ecb73c71d0ced024e04980950dbd55ce2339572acf30864b3c55a3806e568ab72cb23161e0e245bb56e387ce197c21156e182b653f2b6fc0e724015b7601e80ef010d137626e84e30dbd100e201889f11555b6e390880cadb31d943f044e787e2105a152c4e509ce1b7a14cc299054a1b7ab6bc5432b1d5b5608082f902355b4e04080830cde1abaab4c4672ad119363268322ada300bc0f156cf8202053429e96cd823a4c542ce56cb82c204928f1c07f23c522b610281b10395000e45692c3000610828f6c0f923d9)))) (q (q (ReplayFast.packedGroup 6 0x63563d9853b0c7d585e96284012c2d537631694dcb1a71624c68d205319f62cc2a357a3897e5e8c26058cda4fa632e36c8760a3ab0b5c3b791d4b1931164ba1527d85be49f2c63d76d0ec163163b787d73187148cc3647478d8a1d1c1b351d58a4647528a3c72b228d63062d387a32a8d62fe0418518b17b18f420258bb8efa5feaa90c1310f3a54840cf55d38ea2574ac5cc45710394076340901cb16f1004bb258b58e4a13bac59c67f07f246f2415c88710552f665ec868117bd62c63d08674b15f1d4c3ac87d0b15b131c33051d58f3a4752c55c7b30a665782c54c05100a619f2c53c6dd04f161463839850b14b628c4aa87e2b1471e441699620b14307b4494589f8e0e1a1c3c68662b13b4c84c3e484b8f4e58da1a0c5d516310b6619f834105b2012442581eeb137140c06d87330d7e1272c4cc1010235625eada8aecb12b00dc01d854cb1271a1c3c687b4b1236064397588f8e161cbac36c62d30d962369128128b11712042e3532f805a00bc9974243848608fc018588989f25d92c43d57102e162163b986e7307e4b12c3dc47b30f5620e2a388d5125d6206017840d2ff548163b49204b04f1da4c13587f8e1661c2407c725101d61f620095e0919f13c41fc88ceb0f7142cc3cc72509d1233e3b48655063e19fc08c88cea40b1e3c9025877810661d604086b0919f233c2a558738dc61a2c396587189f21cb2c37c70b0d161b8c20084f92bc25796af2872cabeb0774a7580292be9603611b980f301a48bc13b586d8f3224cac35c12d0b01520642f8913051a1cbc0f49480904723b441158698e361e9433b58678b121522b10c7692c4161962328410b0c71b3c36e827cb09f11dcc27586187e253aac2fc041007a09d2c2ec1e90ced12362468732b08300a40168170a9331e3ca4c57a38a221052a75d4510862119c20854cd8dce1b8c68050758f0a5332838c4013081402e3c894eaa00b14d447d4fe388e2127a7c3c6f512353c7e78f81951fcd3c6e78d8fe3032a41d27a3d74916f93c8e7918feb032a425277ccf192016060c77c4f1982fe05ec7a34ef79dee41c47f081951e313bdebd1900503063bda75acf711f0e06547714ea19d6a3a340ca8ea0b0b7057cab1585984760b741cb8380b0af2e04c2ac68716f94a9638592a4b0a707b4bfe58518d0e1cbac27c50b09dd6136120837ea39b473493c8380a3671e148d9584b8d1635bac24c7570b95611e316879b03da5e4aaf1c6e32bc5611604980b2b08757d4048827cb0831b8c34595e1307f5794397583d91f623f2c1dc0f1017160e636586d5097160de2328414b06b1c3439758338d3660c63d08676a3671be48de91b30ca960bebfd97ff08210fbe1f78410919701a44658508b05b1df434d941d3057195432c845b07da1be4208582997062d9cc13c78f0b121edac12c161024d608e02984370061608610e81fab03f02142dc581d8d0235cac0dc4f50985606646b8922b02f0abc1568725275160560ad8138b0275d3425f58118d0e359ac07c27b2e160ab2c06c27b2e165352c05d3f90daa0fdac04d71b237a1184b3848cf919e1eca954d2a90dba171ac03c6330dbe120423d8487090a602420896790cb54a06c039280b0130abc96582b6b00f59e43368654b00b487cc01d23d0b0148de3c086f72ffe4994bcb9236b0031abc32a5671ace21abc8de4669acf219a491b57ffaff6021423381df0ca95ff63c687070d0e198c9f487b4ae931da4ba44383a39a49e41c151b383aa46cabfdc65b2ce2077a9dfd3bf0ce95fe64878664816f024405b54f58d161d9c37195d50ae60ae44b294f504ed552e16e97f9020e4704aa5831caff30b74af481e10102088c092831cafef08cc16b81ed067a0a34bfac85f10f95fce859825b1d9557b63a695eca86b08e4a1a57b3abaa5eccbe957f1a642244c32082550e5d5fbe33f872eafdb090491157eb9e8658b478257e982ea3d2abf3d62d0276055418e57e58dd61db4320527d8ebe0b8493e85caafc7121c01857e18a5a12142e157df8e021302beec24105ba07dc0e881bea3ef144c8fb57db8dc61a2c99089132bc2124439657d991121f82bebc38b15b55f5611d8276afa71a2cbe8d5450ae549460f692512f695f3e11586b0abab1c2437185730d165752be6c79f100d4b660f692d92f971a0c99e579da82a253c360979caf93118421d57c78fc25f1643194ecaf871dd434597b0af83149c9bb57bf8d961d34403561dac3a1cbabdec027047257d2bddc6ef0eea1a2cbd895df29dd5ee634597b8ad871b8c34096c32f695ee61da97b12a6354c42b94857871a08bc15d91a726b2215c4ad5415a82a497abdbd5d125a6539abdac6812679580e16a83872c055ece15c834507b534c63458d30af630d1c3c887b4a9831c64a6056f38c5a5bcaabbc4652aed51063729440af431b94bd057af8ea6538a08ec14d02394ab612392acad5f1b34b5740038096000a9f5c79927d5526e3ce949a87eb014c1fa56278f2e589abcfc7852f3d5eb603d9562a8931dbca2457478f165d1a0cdc5f5033504ce03a8132ac131c54b04487f8f3621faa95c6f92a55554e35e9552aa131e74a84530181064c028c8c70d23215e9e16b97a6af4b1c6cbd2577b8e125972ba9c4592ef54bee02792faadab052cb6a557f896255fab71c4532dc519a610f8668add3) (q (ReplayFast.packedGroup 6 0x149437b94d92c9e4b9c16b87910fb61da45ae8b6b161a148c2c4862d0d0e0d1cb0a45258a4a2dc2c90c34730a5467621895f529d651440ee823d08164674932807d324166d68de971b281166c637f94d8b2af2da459085250f5a1a2c5b892e70d4e0ea48a5594f8dfe6032b9ad83d30f95c46ca78572a977149ca5d507588f6177c95a93809c9b1e0c9f0452596420eac3c58cc10ed214941a389eb070a0e1ccd887810dee4e0456f85732fa260344b1867f0d0e24048de865516d6609cb8d956b2f0e2d724f5c34707560b5c3c587db2c46554cc514525b3622c3466087810f5a0e7c2a293810b9a41d429289e7a8a253ac21881dd233a00a403e82293241149659083ab0ae6258c48089651226243c16b878b0fb61da47268bd113d6279c5dc862d0e1e624ca43868732ae63941a583490a4a198439787b30e5a165c07284f92e6a5c4283accc1073e1e049c086f7336a5144a7581dd301a57d4b8d802d005e1b5c9fc87592bda41d41a98124b36b33041cf85450b9a1e049c08adf1c9b2c841d582d70f161f6c3d699b50b6615cc4b18e4d16b966d611883ab0e1215cccab9627128a25940b588b912262ccc8cd8b43254a11c427c99b384b21272c06c2c5301966c659099af87560b5ccd6cb69335765542b959a98462589acd3c1ed111a21ec19e59a5880244dacd1c02b02e166863438791249e2404c4f832b0f69667e0ad9798b33b17d4a84541f88e21cb4a0f84d0af3b149ccc2919a99835e741d48cc0b32b18b4cca5997b32e666e3168b6ab333255c4aa890f12026662660ccc33336593c9738cc0aff35fe446e599baf3a0edc6625999b1260cacc4f58f18a4e172cc789226af3b5e74b2787ad0b6645042c48b5caf3b2c845b78e5105ae550c3c887db0ed22dc4bbd999112c62404bce8932b32f2d745b599958d0e6392ca2c687260b2484982933cb1e311ec2f1579d8ed214c4bce87b7068a6512660c6e519721da466098f10d0e4bb490285cd287f50fc4a05993871a5052cc8c709288139363b48e4ca77308cc9dc598f846653060f694c0b31b08dcaf359498f5a350c2d99948b1571da434598aab31714dca6f554384620e2cc9b92d306cd537e34595432bc10e661cc92230da2537acc4c7db04623e1e2388f869c9b148c2c48e4d1265661e315983d25894ef63b493bcb30b1ea421c963f330756142c059818d820dbacbfc21f03fd65f60f6989eb2f70d1c88655418fae24c4499896112aa5502cbcc6870cc165de3c592b8b1cb1da429198e4b2eb0eb449c5973a35615cacb8c6350d4e3a229acc6e3057653bc429c85326b1634e29198d2ae3f0244b8f596f85aa0c0ac88d8df2e3660248de98230cce6442c68c8fb119a24fcc68596d88ba147acb5c1c529de65a64398302b2cf05ac2e559658762580aa01c5f5280565862c485230ed2234448099610a95658e16a878b2aa30ebc38b82332aa16586c599204b2bf027c0b852f78ed2148c2c488fb25ed657634586e30e1225941768913173e2fb4cadc2bb0e5d0bb634586e30f161da4176595985765752176c96512c6655499089010c820bb43da59578dd21b9c5dc59558d1618ac3c587d90ed225944b19321120262ac4995953a3ae23f2ca8d5590daa48e2ca7c961329b46a4b0153b98e3211c440b436b87160dac9dc579daf3a2c32ca5c6d704f55506aa087deb29316248a057e3afc25f8c2e159478fbe1bcc56f594589762b7c1ce83dcacb71c54b2d5419a9e65064b1f5943968653cc5b546658e1e1992bcec3b107120b54bcd979d2ba165061d799089aab1a2c6aa593f8dca1f7ac9ec5cd202164ee3c785890a46236c4808561283e4812c9cc9010ed21e3434394dd0a621ecac9bc38b2a7164d6371891a9a7f1da4c1398931a7d60060ef97ff300164ce1d697b6b26303a4064592f857651e2c92d92518bd64b62ea938cb24302cc13a58d992c623e267cc76916e22bdc5ae85f529ca148c2c498d912c533a63d685b30bc633a4c908cf8b25748e436a92b0b2531e0432a59278daa4662c92c4f918d1648e3d38760b10f1e9c91c92270db2121cc435921a556643ac8fcb3308022da2c8ec2312fb10dae969836ab23716242fa918086130c243b05919a5562dbac8bc5e323616456020803f0641644e0b5919aa68315cc9a0987cb22308f436f590f8b1245fac86cfc522fe14fc8b1590b83da1992c80c7d93201642638b925e84874b2412185c8b20f464c2b94fc39cf23f0a520c5f51481641638486e52829640e34595e10a761ecaaedd5db129d588e4469622b203554c3a589331126588e4b19622aaa71b14aa958ff9e96060c83b58fda256448c29f8faa8153022c06980a8b1f711942de58f988c215e2c7bc57b0af214a421e58f582de05b493958f3813e621ac78ccb9194e5d2466058ef8e464852b10d62112a963b68988f4b032a4032c75c52f02e163a62c4911a848714b429782430dbd51f62c4947cabe3118c20c40a3814657c2c3ad79908da61d285bc791216d639e38d8674b1cb1e3ca9f9204b1c7119420c51e1a3c25d92c70c6f70cb54e462e785950ed261f4345939126421d044a387b2b1bf010c020865aa7231da4200939130f94be63b488d112021eec3db867f0e824be48de58dd883e5bcac33c52330cd52662919498b1b711ec25f58d991a2151ac6bc5d51679) (ReplayFast.packedGroup 6 0xe641d287690f5a2dbc57b89ed04661b9495895432fb264cca1386cb0dae1b5456f8385161a4674bcf923893db1eb42d987910ed22dbc5908af716ba1f5c16b85230b1204c461b92eb168602fc2f98d9713d91b26726839928f64b6436486fd0d9651d495887910ed22c845b4991f16ba1f6c16b862b2bc2148cc1e528184664a0296cce4d073251ec3648e4d0f220e641d28b2116e22da416b83bf15ee5364586834725b2509c5b546c987323934a3d839928ea0efc3645511b15624ca364cb6f16422bdc5b487d705ae18ac34598e50d922d72a3dc3bd16e151d67268b7084bf08bc15d825e9c9b51d4a3d839523e651d4a3d83951c99541e31a94ba9c9b1e441cc83a50ed266b45b4857305a20b4c371868b1c9a2c32a3dd4751642541ca3d550983ba514425a8274aa0f0b5c1cc83a50dee66b2a3dd47516420b5c3fb83990786541ccd7878127de1734a3d550785ae0e641d2938b0f0266b2a6fc71f2c3153063d499b4a8f70e641d299ad16661c242b986330dce25944b188b91226236ca3d94c10e5a13d427c8b430902203c39282a709dd5306373867f0d0e650c8de84f907f25d92a59c1c132514ad695a87eca9574f047b5547db0b207743c2840aa8eb2dbc1cc83a50ed251d4c8c9990a8eb51d41cc83a52ef6258c46d947bb33a2d72a3ac399074a1da4293857312c22044c9f85cd2c0950fe1dd8948a7ff18d4a5d809f05c205c299bc2d706dd23febe588ff27794be63b499029b830d1c9ff4a37803e28da6cbc8d91262365c09b8dc0a5d71204c249206a53f043c09e5281a46e0d9a924c38b28f648de96987e6a367550435a86bd2bb61f7a805c7690802537a6adc6ff0fe5350e0b589209a7f258c73e893299f318ac4984c83b33a17d446d98d88d931c3411986e50a4e0b5c3eb87910c5631e42e692390b8a11bc0b586c91126248263cc6e50fae1da43ef8e5112ae25549908901315531a638497a0986f0b5c0b59297124237048f34c338e361e94c2e4bed8d165fc25e8c87105f920361c489ea8a4b1da4c3343998a4a0e6495d8b6f0a4a20341cc92e70fae0e4c1c8838517a2255c4aa92bf121e2fb41a3999b31452fb6641997d17d9309e31681ed07665e4a5c6c6cb2b221304231851c946f01b4093480d8732149440694e30eb250e497392830ed22524586992116d527b6a848b5c923b0ecc31694c0901b14941cc92bb123a178cca88b6f13da203248ec5250732541c2928399257627b451b891d101b20343d685b30a4a252456f8b5d161a0e341d998e8946f14944f68c332cd62034b39839925761eb4b8999512ab2173436b871b06f61d4c6138b6f0f221da4ca3894912ae255442f8901146e0d1c5cf822f076631a251bd8931aaa1ed24f6c52507820e62406c52524461b5c16e837d28fe0e6495d9559101a24764f68c36901b0e6429292230dae556436e82dd06fa51fcb39876925ce4bac40685cd0e9a102caa581db123a515c1a286e5287e34fa4f6c52507324aec1d98d4287330e645b8491d820e5ea448e812507b219a603d82ce88170b74af54399873214944f683952ce61e443b486690dfe470c11d94e323925ae4bd787590ebe0b943fa8b8d270259ac2e083b70e12497c4b188db1202102c1a397b1312619fccda8b6a88171eb451b8c79006264441fb840b246d2e3637f8525072a5ebca7191c9047659cc9c098432dda078c110946107b119a63d6852513da0e641ca87d92ce62e343c086f72ffe5fec3348cf906fe0df436b824705a21d643af82e51ab65c6c9fc9801010204d42de857d332d356ec6f98811ab533e629289ed072a0e643d68b8d0cd21bdc3c096732ff60fe42a285cd2ffe46cc3ac875f201633e491bd71b3306583a8d9c52513da0e541cc87ad171a19a42a285cd0dee1e04b3997fb2ffe18cc1bd9249045a1b7480594292e361d84ae283b725025d042b9896512c6217c8d98c69173d46ce480887b0f221da43d6834705a65ec419f92f90cfe04b42c186790af21eaa634cbed325e31a2805c525072a2e34618c781270119a63c083952ce61bdcbff82412546601c38f92370cd2600403e9816971b402c8d98bed171a5eec61851b38f226344cae8b68a01714941ca91b2873314941cc89ec9ca318aca3a943c9ab7309cc54803099d310cc1fb49ed99d20e144f68b710fb20edc7288b0d068e628c4b1857299d327b45b887d90f2214943b48c3302521c241db925f1ca22c347d98963068e2404b0f900a98670b940b6837c984f1be4c6f9801310201bc01849ed8a4a0e4491186d128fe30cc4f68b710a4a0e4416e837d02da488c368878531be59acb39943928fe1da41db8c27329264b4674929f332130ce6198b71161a0b4c6ad51b38a4a4f241688d5aa1b7058c0d64d5b876e66b26a1c7ad0b664a5ca3e8d4298672dc4292839128fe1e443b48949076a5ecc5b44c278f2225544a788db23266344cce8c2697a354e456f4aadaa2225524f6cb710a4a0e443c282dd06fa05b4b39863329760804b3594390f221da44f699190bc630cc1da90db03da2daa4f6c78531be0b7494f8c3331a225944b0890f102227b4a558aad2366356a4f6c9ed17a246cea5991b2986730dc5c68c33076e4cda94fc5cd253e10344d7803098f3667463c58d1876a6422b0ac5890ed26342660c2c5331914966608b2132ae))) (q (ReplayFast.packedGroup 6 0x1e4438485730dca66444b289630ba2244c48095e72bba19fc584843116a5579e2b98963120257dc3038c5889371cb4c59849aa38f10c4afc95e691d71d94cc8857312c624044b293210e121e44aea97d32bee578462c97db01ca0d2c1a496c911d6175a0d8caef15f22bc4bcf92a482b3601c1d5857312c220444b2870913d606c43c8835d02b25d143b286e5332257442e68b09238e2bcc11b8cc116a653d4bed8701165d471e4b3883b12c621ec4b2885f07561fdc16b835d050208cc8b583c302d6489cc458b4f167e17d409880bf28f20cfc0ce82b9238d601e4f581b106ba05641d58b590eca5f5c634580188de170aba2c9eb16b158ce1c5979aac471b5426056198fb61c5c119891aa5c71e0c3f84d3f8ed65ec262cc7672c652eee27e850119a92e462808c5893d706c483a91f313d60eac5c88b5116a65cd45974b91836241d48f989eb07560b5c1cc85951a7e1e0c8e987f10b9a2e4497185733356259c5dd88130bde140430752e397920eac16b82310e1266ac4a2816b16be466c5a24d3f873206c48f985950ed21e4469f83470f6e24fc2f797449a7f0eac16b99ab161d2f261cc85950ed21e443d682d70fb615442f385230b6634fc9714b91875617ac94c8967102658624f5c1b1256d155616b836f124208c45c841c9846e09da0d8c55503620e14bcd8bc915ce0e7458a41b1870a0eac16b87912c46240443d88712aa227ac1a3876b2f620bfc17e833f067a082c0d888372add06c60d881c88aab15541c297ffaf4e5ebe44989692e8115565e489eb070a1554bcd87092c4e08c41ce8bcaaf371e44bcd4555979227ac1c287910aaa31dcbcdc765101915563b58554909f1a1c4a641c9909e21240f793cf03912f261c289eb07420e7c5e4876b29762e6ab9ac5012bed2f264f5973507420e141d582d70f22588c480887113d60d1cbd882fd0cfe070492e83ab2e225f0c5e45735873e2c222aac3850f220eac16b99012c46240443d887113d60d1cbd882ff0f6e0cfc07f84590aaa5b328d0c5eb2341576e21c858093d70e14b9a89eb073a1da4aed83ab2f3615ca4f5d7350ed20e144f595db16295e6e4b091a92f4e2b9aba0c5ef25c55cd61c283a1073e27ac1d5857312c246a4bd38ad2ac3f17acb0cc4fd0c1d52ee11894baabb71e4440653a78b8a171c3a893a6a2e31c542f8880293db66745b2493984622b9a406c2d707565e6c3f0893913d905661cc8159101a45c4aed8c831615576e3b4879107560b5caa199910b9a1c242b996bd12c65ebc2ea8ad7335653ac59a53ff8a7214dc7dc5171af821da41d5880d2c325cd20acc1591a39450e8b891429a3b320c5b24a6f9a02059c311415994de0e649ff83ab0ed205641eb95da82b3149c1d587910ed21eb468e8345044e05641ad4d1d8fee0f7468e83c2a9771c24b134d1d858a347457353ff94de0e64a5d81a907561e443b487ad2c3e0d141ad8d1d27fd587e1d587692bb71e4458a83472fa2445c34385f72f2552ee1cc8a6f075634743d683e3068a1e443b494bb06b64ffe111822b043a4ffaa46c7a90e3e19da9ffcae727fe21a4a4654bb868a149c3c8876902b316a40ac857b0f524ffe3d698572fa134761d599732e812f1603e807b06b529be5378bc486a7176c9bb8d010c461d443af83529a03188cbc68624979f320c5e74bc58756576a131c26304d61b7a537c3992f82149c1d582d70fee1da438499ab0ae625944b18961122621ec48091a927fe52ecb0f83452ffe0ae45e28d1d14de29b46808c0f277624840b5927c9a3b1b9c952872f0cfe1a1c2188d6529e634725e2cb911782248437392a502d6466c5e257ff87860f6aa5dc3ab0ae625944878709046227144e48b7715fe2514319878532fa05ac5be927d29754ffebff82c527fe2b9abffc3ab05ae66ac9ff8ae7331a2ddabc8c72f0e5a5e443d9561f8f221eb419f87b7312604b42c1857b0f5235944f38bdca7ff0eac2b989612352259448988b905ae66ac38497c1049208c45bb89450f0a05ac9ff919b2c3e2d2abfdc3e324520f72abac62d2aea4cf2bd9c62b0802620abd7c2d70fb24ddcb31852102d624cc3628944af3f0ae4af3561f8492587abc9cb7d2f3a2d2aba0c3ab2c062c52b9ad9910baa2c12b1dc6c916f9587e59d8ae70dce13e423892a533665e9a9ffc3ab0ae6258c38482d70fb21734c9c9227247205ac36786d5128a4ffc1188bdcac335f041d582d70fb21e443b495430e1266ac2b9999112c617342ea8901244e48e4bf0816b090e251436289330a621edc1a2899113262cd456b976d277545ae38b916a99070edc64154f9857653e2a3ac6f908f251d4018560f8ed21eb458b8347305157ae11d963aabb7320c5b2554b85762b72aa0c7a90af5544637c878525b10d4e1a98161063953ee05f85f71e9d51ee64d85d5198d51d620684b8a5b31da4c69519d868e53ea8c8d927256139363b4862b2e6938c648087690c5654424f6d79b282924e64a786c123ae4902364c68703da46421ccc6c913da4e1c36489ed0dee1e041cc87ad28ea0efca6c91f327160e141e2884b0f5a16cc3c88399074a1da45908af7161a2d743ed82d712720d1c2918589111a38c4499484b8f4e149c95894270daa60248cc99831095365e3338580986f046418c49ed9c9a0e64a3d86c9073251d41df8b2105ae) (q (ReplayFast.packedGroup 6 0xd1c3db89411cfa24c2a88c71b0f4a19dc8fa956aa54b1da4cca92a51ac953069528c8898f74a9463d531582b22e12690c5e9293515560d881591a4215526c5c6fd298115563b4879105ae1f6c2aa89331b1639664aa993e8aab15541cc85950f5a06c42d98e7c9b1705645c2855507321e443ed82d72a3a63940ac868b16f21e0437b85950ed224c4a9f4d4b8f021bdcb0a4555836205642aa8d218a462d9a2aac5f90ed205643c882d70fb61554c9f895511a2240449998952a3a1624c1392050a8e0d2c1a484531d0639f430b86191ce237b407189cf261515562aa81b102b21e4416b87db1a96162498a862d1d0617746868d731cfa185c73884f91a42120438e857509d25c2cb8d8d8b0926396298ac7db05ae1e440ac81b10aaa352c3b4893131ca25043459827068e2e142ee93ef1916354e3c196009a97354c67985dd1c9a4fbc6a545558ed21e4416b87db0bb64c542aa993ea62b176c741951d0b121da40ac879105ae1f6c49888fb12822334c138347262a324495295111ad94c562ed95fd27de4c52a8ec1b102b22d9a2b2c04b008e15926a1c3a906dd212e16b83a902e60dba2aac9551d0624ca0d8c55503621734c9541b18aaa509c42581b1073215543d391f50fba1e4437295c712aa253c48091d7263e1a1cc788d4315f506c62aa87a723ea212c3b4879105ae5f049bf92b12c9e1b5c36a83a52332550c0b586e518f21f7ca008957129e0e141c4891323ae248456881b115d5279e37b98de909715543d391f513ce1da44258b1515fe0d1cc298bc9a84e2df2425c7a723ea1eb4b0292b1284e1b2c36a92390bba0e645e4878110952f262ca879117921404373900b27c62dca5e4caef27d22cda4f3c5550f4e47d44f392b12c9e509c36583a529b22bfcb1d8ae693cf15543d391f526fe509ccd889e72a3a0e624f3c7ad2f822cec4f38bc9169554762ca85550f4e2bfc1d3823327d22df4bc9871b2a39492637992488c2b100430a579f8752550aaefc957117218529dec683277a577c98f542f8a4e12048d8963f0c2e50ba4f3c39d13cd55ee20c83f6a9830e7cabd51e188e2478230ac4f72ec915563b481590f220b5c2aa83990b2a0ea430a8b850dca1744a9b954318f2571c58b8ae92f3e2de230ac3a90b2a05643c882d70fb618542e6979b27de2de230ac5952c0a2cf4373850120164f8c5bc8b7f0f021bdca60867f263e240430a56058a4e177cb02537b8bda4deac03c6e32c371a2c62c961b3001155629381592f822cf41d48555170a4e142ee98068e8f01ec28c455582b21e4416b8b3d0baa31e45bc8769325a253c8eb895512021f6caa18ae90aaa2c5c1a383890e8e628a2aac6fb0ed20e742aa5807969a4fbcc378b78a7c71c1c34393e2b0031c2c27e872cafb71c1c39657d7874e2fc2be5c6f729b15e7e21889550cfe240498f486189ae4b7c430579b8ed2662c95255f9a87a58acbe5551d8e1a13f42f680bf2bf2183c0f488f70cfa230ca8e55f98bda02fc307829310b223c29f4c7910d0e65f49f4931e91eb1e9c3b08581243e056c53b4615924e23d4446860f0e5a1854360817906dd57d61fc867f27654f8e9f1931eabbb1a1caba55378f220d1c1c495370f6d576e24c84f50c4d4cb616b932caa7f23ec4a088cd319e4c7a98acc8b254b18aca9f8c5897af08cc1b34bc9b0de2dda4f6c6e7254927ae38584fd30e524e65988e4d16bd1b0e3d495da8aab1eb40ee843128a257d44f397bd0cfe5c6c36b82370f6a4fe41a295ec88270fb42094159abba27ac3c881590aaa634457f4555875657744f595f902b225848d4855502d6258c46d8b590d862d2c8cd89ec8d8705644f595f92bba2b9c4b2885f15fe0eaca7c449b89fa1cca0acc1592e820b5c24d95dd13d60eaccd58b588937258c48095dd02b227ac3c8979f12c246a414095f92bba27ac1d582d70d0e126c23d86c306de08b4118931517ad1b0e140849b08f627acaee87ad02b217e44b3881302d62d642ca8bc9138a27245bb985716ca1be438f919b04862d2c2e6961e893727acaee95f9127227acaee95f912c246a434b86870e1219fc4b281590bf20eac3c882d70fb60dbc92085e315ce1ba4bcd8b3b09361b0aa04c7090e594c5631986f9262a2f7224dc7090b9a0b5c1d5896123520dbc0b5924112c6236c4b289132bf257740ac89eb0f22140437385cf0e6634d45e58d392fae5c4463b87852f36126c3ab8527281234ac20d85e70b1e158224dc6e70e12244c45c98010b921b3c24d579b8fb614843a2980112351ebe3738bc08d871a5c384816b12ce204c4b289131172258c28086e70e665f5c24e86c312665e6c3b487af0a4e183c2f38d2aafaf023412c8864af37259448d846f0b953e1e38a8f86abf30eac2b995dd02b227ac3c8896312025e7cafc95dd13d61a2c5bb56338c6a1c7c90a55f9ac66258c48095dd02b227ac3c895f92f3610c433f979fa63e2d62bcdd5dd13d62c528e5c5eb239558ce1d58572abf31dac1a395dd02b227ac3c8896312021edc2ca8b58abbb05641d5879105ae1d94b1995dd2f362b5c37885d3297a57e42f5848115b15e6e3b283ab0f220b5c23d979b236657e429086bb0d66659c4a2579baf361744beb55f9a36614843ef894f0b96464c8eb95f8ae8b14842e155f9a4be05accc055ddaf360e243b281590756) (ReplayFast.packedGroup 6 0x14fc7c452c582ba048a95ac5830a7e576a48bc9172679015e2258056a54b52241c681c517a32f444aa51718482512a7e1d7e5263a50f273ec913111d39d607f95a29cb34974b3c86769c9b18cccb84e3588a662f26fec6f9310104ce036813299830e746604ded8f2a45c26c5c773299d19963c986649a9b1dbcc964d4b8ee64b12690c6e5299933e637794ee991b0134acf4c7f88da561a63dc1b72dd931e63b393e083970d440e541c9858a0722481c6ef29de071448146158dda18525f5c2d7334e4cb25f3c5dd17ce1fb495a874d26e92f9e36586cf125f4ba440248ff8baa475246fc6d50b85233e404880b0e9a1b2c3f74745846657ea35bc7a531cd101623d86fd0bbe4ad2182c71d0ae9072e112831883631e4416b87db0362072c0ed84050d6e1d141a38631060a0e642e78b048c632c142ea8b14860b05640e581db080a1f6c16b879103621adc3a28347162e509c29185cd0ed24fbc9cc8631161e2c4447f83048c631e4416b87db18c2318c3188be68e8b162429187690f5a233a35bc405039606c435b8b650baa2cc235bd51d0362072c0ed8405161617343b4879106ba4fbc3a296bd082e509c9cc93a72d2a4ffc35b862b0c5a351a3a2c385070e1fcc37f8adc880b06c43b487910f5a0b5c3ed8405073216cc2ca8e7d0e8a148c49788df1a411d1620283990b2a1eb40d885b31cfa072c0ed87690f220b5c3ed8b0b068e1edc8888941126214e47e1440583b606c43b487910f5a0b5c3ed87450a4616242028347119f609c4a089311c6a39f40b3981f06b510163a2840503b60b5c3ed9427332a2c423a2c40503621da4a13939926ee148446746b785ae1f6c499888d265a2bd235ac75126ed1016a8e852303b606c43b481590f220b5c3ed86b5262a583c2028b168d6b547429181cb0b9a1da40ac879105ae1f6c9f786b5068e609c5bc8cf912811ad60ed8159162d10164a0881112621ad4ae84353870e2f8a0edc1590396076c1a985cd03621da43c882d70fb60d7420285d516625af4291942727322cdc5779575074e1a0caa18b3529d62b5a202c1590396076c1a985cd03620b5c3ed8d5316ca509c3a243538b9a635c6a98b8483b7072c2e681b10ed21e4416b835d06a617441cc847b2d7a1014b31942726ee05ac29087570a5e201440486cb0e460e94467858902e2005400e80912f46076c1c286b6919f1e4416b87db16c2577457a440583960d4c0ac81b116ce162429189cd13a217441cc85cd0f221eb416b87db26ee1d443af979b16f21be40ed8beb080a233a1a9c1cb0b9a362c0d887690f221eb416b87db06a60e642d985951cfa2d9425d8523212624c42ff88d929350d4e1a981cb0b9a362c0d88769284e4ddc2908757100a1c8c63c879105ae1f6c6a695dd185931e616b87db0e8b66545be435382b257f45c241db8df24ddc3af966308f61eb41a98745035206ac0ed81dd23ee604a5f5c2d703ba5e7c57447458f0a233cc2d83208c631a0caba462f8cfe60022aac5e9026240920e5c1b10396148c3a28b0b0c5e1f740d887ad0aaa0e642d9859522fe18c42f145558c5e072c29185210aaa06c43b4942727324ddc5f58957121e2d84cbe8af497d74e34598474781061d1a3a2c62f03961d143b487db068e0e24c52463188f618bc0e585230a4215540d8879105ae0d742e587690dca31e43ef8b5f12aa18cc3c286f9120218c498f868716c12f26ab5982a8c5f072c29181b116ca1eb40d8862f0b660e642ca917f03961e442aa85df0a4616543d685b316621404373917527c614545b089398f4a481a318c71b0f4a63ca317c1cb0a4606c45b281cb0a4215542ee85c30d9e1b543f685658e9a2012202c3d314dd072e0e589390aaa1da416b87db327e2554a438beb0b1254dca138b1083971da43c887db05ae24e472887dd0aaa06c43d682e90aca0e642d98595179218b435a862f0c6239d43ef85e312aa122446889010a8e4c7c3db83f908a619fc1a48405114a21240e58dfd296e54445b9456592721da43c882d70bf22f2431686b50fbe255446888db120262547418beb0b121594c1392051cfa151c1a583490c32185c2298ded2e7e39c25f5c5550362509c5b04bc98ed21f6c4998e58927306c43d6893917d624e43168555179224e42ee8e8297d70e642d985951cf924e60d887690f221eb416b87db126223ec46c8941119a2fac1cc85b30b2a4c7c3db8547068e24e469083f90cfe1e4416b87db18fe4ecc63d493985ae1da43ed879117d60e6449881b111b234843b487db11f623342ca854707f224c44a0931f0cfe2d943ed87832bfa4ed449c4beb85ae1da43ed8791126225042aa8beb31ca609c1a38e4d1a96509c3438c8c9a971f6c16b87910aaa1da449898e51282609c1a392a51a962c3a952c5890ed218ec3419427298139363ed82d70f2215543b4893117d6639447d88cd0b12151c97b81191282609c1a283f91c9a4a943d6867f16ee615c3c295110cb14a962c4863b284e4a92726c783073e536418e86cb0eb2201262ec22107c52fae16b87690fb61e4447d886d126225040d88b652c022fac5af8b0b0dee47cc1a397b1070a19fca5982fc97d71554b0087db0f220b5c3b48931128224cc44681b11c9a5f0c62e926d0bc20e143a6932d23ea2faab00c39f256d54fe070989a98ff1e4416b87db18fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3082685c3ab164930fe3c287830e9e0904a1c940c981b076ca1e894f23261c243bf8763181a4a4461f4c0da87a255c48793210d0249dc9358d4b050a3032621c23503de1d8c6218cef8baa32761db99909887093c0f7877f0bea33ba61ac1ef0bee093a11ac24f03de1dfc3c18c351abe08d42fb8d1e846b1dfc3c1875126ee342c0ed8c4312ca4c846a582351939310e9bb8d0b188632762fa8d4e9887120438486e3046a50bc6a598851ade23f44768793250e235c4939277126e1cb4142841b09ea61e46214c358bde07ba127d881049e076c371877f186a571c5b64c35af8a07ba426c94f232647ba127c1ef3102076c1278c29109a1dfc5b197c1167130a637185d5080249bc6a64c2199765f0464e484d849e1dfc93889611022353459c81db049e49c44b08811287a213420f8c210efe1d442e689671076259442f91bb02d630a4572963315fa0ee405f8131033d30a6c9b8b2728fe25241dc94f898431dfc5bd484d849e49c44b188db0f2a148c098856688e70ec4843424f8e12076c3c2877f0f061d443a691ef12ca25849908811309246bc9bb85cd287a342c2008d4b0cfe1a046b7871d0cea28f48b242358cfe1a04a798d6e83df1dfc0f78473046a346435a824e8d1f08bc346c2bb051d11cec39979a846b07bcc2498672f361d3411a96da8677148c2c293ac846b5e6c1df83bd310217443bf8b2703b66204a1e894f23ae1dfc57e824f08ee1d44cb3892083df07bc3bf8b272f3e5e6a0f7cc21237e6204127979b0efe1d440f78c29186907be38581db0dd618ac17487630bda174427e88f32b8e255c4aa894f12b2244c43d91d710261cccc0086130d1e1a0434681a50346230c3eb83a905ae4924161886711062274426834f03de0dbc48d817508e6109426b41ef85ae0ea4363823509aa07bc0bd833a984346fcbcd877f18523082becc23107165f628dfd8670ea21dfc127988103b61bac9bb91bf0bda2db28dfd377237e4ffc0b58b6d1242224c4ad95c6a37f2db44798b62986b4ddc61a48f389fa571c47991bea75b1f6c16b81310f3a4eb2127c24f31031e0c3bf8b80b0e71d34903424f849e619e3bf8b56b0bb03e428c526fa4de6222bd8c7830ea2607a127c77f049e34162ea8b38849f5e6c3a6920703b61e143bf87630ea22014a1386cb0dae1b5438287230d4e172c9e09849049e341460686812f61093e37587d70c56100427c988923c222dc45c88ed12ae362c6a587e703821a041c2824f30862f6ac24c77f1691607e2f191aeb0271a046a5579b8efe2e0ab87c6812fb55bb6c56872c83b7076c3c2877f16e958ee3cb880c90c31c3405f94f909fa21820edc1db0f0a2d4a614c74d23e9076eb878c290f16076c1cc86e52b8e253c8c985ef2571076eb1d894f2326076c614878525222be2a0cc7630ea25062b1dd70f1a9a1e1459a878518525f04b7641dba8fe30a40ed941b929e464ca0d41dbae1e1e143a88d4d26ee076aa0dc3b70ae530a661494272835541623082250d6151ee23d85ca9953012c02486648a9f00dc01d854e985351ec61487170f1632a41d2925f12ca243c3c2997d16e551eea82941b8f0a2de2654d5050f0a2de4614828119520e44b39820130ba607a654c78516e65c3c3b198132a0a1e14b1d8cc9309230a41da970f05021e143c187630ea25e6c2e6947b235e46ec65493c1283561761da9470af37451494585db0de2326ab1dc7852f365414b1d579b98525c3c3c287630ea20ebc943896110223534bcd9813b0260e62c24d5050f0a58ecc2483992e1e0e94614878b0e2e497c4b0881130af1b94ae35849874a5414b8787850ea206c46648b25250e25844088d4d26ee326abcdd377166954163a688050daa30a4b8787630ea252a496b979b03da58aaa15c3bd2a0a50aac15c39106f960a69ed8d4caf6302fc7b64c3b8b964f047b64c298f0a30a461d8c3d0f0a06c45fe979f877a0e44a2f4c3b987630a43c297b10e9a201e391880698771e14614947f077e58ea614cc292f3e0e643c283b7187651fc5914c3bae1e1e1461d8961102264dc6a6874f303e2cd457097c12b6a2d7cba48b44b03f1e145b94c3ba50e2dca614d79f07321e1461d87510f0a5c3c3a69377181235344ab890f303e160c2c48c290aee106c3438936b03f1d449bb8c090baa1d8cbc9579faf3e1e1457c579faf3e1d8cb8798138ba21654bc957b1a8fe58eabcfc1b128fe2c92bcdc1b116495e4e3c686e50d0e5952b15c6e5313e58ac3ef570f8f0a1e0c5bb52f992ca258c990890125f15bb66418b5e83b7076c64d55458f165514cbb563b8362332269dc70b0e1a306a699d26724bd34c66988d329a6b34ec3458d349ad31a1c3408d6891a713dc23888d285db0bb4cbb52f98f164be2b0ad9772c1f140428d56058e4213a29d2c097274957ee38495dd8bea1e543fd55db89d2572622f843eab3f025c0b855878f461f42ab7c7092b924ae2aa1d5032add4a662fb9298aa6f11acb87551d9ed605ec81755118bce53be3ca92b8a99f13f4372860f11e61f7aa66c811287953063c587faa96f0b4c3bb8930a967218c6a6549b88d64f42a25c42d09d54ffe23d9198852b086c0dc829503f14f86293938489b3230c26c426d84da5de29dac5bf0ec14e9e09d81350f4656e29bac77b0fd94bde87f8f9f0a7e43e2974d0852126) (q (ReplayFast.packedGroup 6 0x1c4432243ff817e04c4bf543fbaf3e004a16dc70b1a71004e341801316b5092e2c1861e83671f6c9dc40138f061a0c5c28d2b0d0607bc0ed87510dd6307400995c7287a0e6461697c116ce33c4902401383de1e4497c92d703b61bac695876312ae4c8431f83fb07fe5f9401c81ef12aa24049028913129e30743eb86830c560ba4c6a87b30f6a4c7c5e085990a661a4c72881b3185e49ac39680e505b6004c284824b11922aa440e40138f6616645e092050fae004cbe08aa88497142453e88c929722b1440e40138e5a039401c97911042004c4248475038e092c40b4a7d8a1229f455d4c2fa5f2255448081ef036234ac90286830e1a32bc9c99419197e51fc6175393964a51fc6204caf8e1634eca3f8caea5f31c1c3b187d703b607bc4aa89011a56255c99086eb0f1a635431f87b30a6639449e7890f064e198a96bc1db1a56255c99089551202243c60e87d70d0607bc54b8d090f1a49dc9e783271c6146fe6a59321128e16542e7931f0e824e4a61bc78d2c911eee5e083990dd6571c2e8895712aa4c8446889012fca4c7c3dd81c10e820d1461b85489ab311ec6ac4c1d983a352a695c1ef0d16076a687c78f27e132fe0d88cbe99e311ec4a0881125ae50f2668d3db2db12a5e341856519ce07bc54b81b11941159638d8564993f06c464b4c2db1ae339a54bc6832c6a2cf2475c68b0e1a0aec9354683876e1a0a361c5cd235e2cb2341cc9f03de30b40ed86eb11d61d4454b85ef07324ddc3b186c30d0646bc2e6928b166d1a0e3618c9f03de23ac3a88a970bde0e649bb85f70bea33443418cd68d87327c0f788eb0ea22a5c2f7839926ee17dc5968c9f03de23ac3a88a970bde0e649bb85f50efe1b0c5984c9f83de30b40ed8c1f152d31661dc83b1180130b654b81db185a07bc1db9340985b23ac3a881ef152e17bc1cc93770bee17d43bf878319b633c43618d07076e1a0a610c78b18411b0ea79963f285e667c361468383de076c341878b0ec61d443a68c2c984710046a6940f28913086a988c588c8b1a0c3224c1fb0fa307698e8d4c97db464c9484a9791d617bc0f78a97237e23ac3c581db0ea217d42fb8bed183a343cc688c9f235d2fb647585f7167e07bc54b81db0dd646fc3c587630ea246bc8d699850b9a50f44a7919331a2307c1db928a952f46fc47581ef03b61e0c5498a971a5a308c0ac83b5196a0e448e6816d0bea17dc6958d11285e2fb461051bfa8fe46fa8f3c159196534e63459870993f25842e694cc985b54d4943841b12c615dc480941697db34e420d86832a691a4e349820f2fc92f3e8bd861d21312f2e2e78b3a978316541cc48eb979e508c5e581ef23ce23ac1cc81db0f061d8c5f68c2d28fe2f02616d97703dd2fb6cbb868b24de6554aa2896512c616243a4932111a232f4b0b97c1193d2f06a1181ef23ce23ac1cc81db0f0630b41c889652642508c0f791e711d60e640ed87830ec661f438b891326421b8c34595450e5e0aec320834505722f040e0831904ea616411d8bec985b258c480896526421a2cc3e9205181e5f046164bcf83b607bc47592f932ed2f065e097c1179d508e0ed81ef0f160edc3ff876311d61bac97c94bc886710cc2744d358ea21d342bb4bcb82b207ba475c1ef02b234d40f78bcb03b623ac5d49423070a1baccbb87090d1625944b0932112262044af097e50e5a1cbca1e83f90922070427a82b90b9a3254abe87010971508e0ed86eb0ec65f1a9d6c38b163934d64758b1d03de2f2c0ed878b07164cd44a7919307621ffa5e5c78303de23ac0ac8cb491d723ac3c181ef0f1651fc61194e912ca0ee448993210e2e0e445e59859047607bc3c581db0f0a1dfc3c187631a6a1b8c39797d30c820ae41a281c104ea0c645f6d7ad2e052f2e0f7878b0f0651fc61194e912ca244c38b81db0f0a1dfc5e586ef1a6a656a475c1db03de2fb4a1c83a523ce26844754bed95b651fc0f781db0dd61e2c3b189490e2e1fecba38bed12c9479e8f393ad28fe508c1dc8948a84707bc3c595e703b54eb69d694230f062d62a11c1ef0f16076c3b186eb076e52f2a06d47f129149be3c5926ea75b07bc2ca878b03b649bea768963120231628f3c1ef03b61e0ca76815912c220448df8d5f165146fe0f7908782b22c726b7c8631001357e37595c69ab3176c25c480d871620326a0c3af10013466078955e9a1711bc2e44d059a0a2d5a3a1d29115f91b0640087ff0d821d0a27bc4010dda173c27b4c438b9e30d62918c34987f2594a724c358b0a151a27bc4f723c130863a8874d300615da3fcc343083661aa127d7f90acd08d63ec82d723ce49020f7c77f16ae093c0f7877f0ea230d43fc9377046a17bc68c423583de093c2fa8c2103de1c240ed8235049e1d443fc847b0b861734a1e89571226243c9909377091230d4375877f0ec63504bce8d590d0249ac31f872d126e0394b9c94232df130860f785ef049d1fe611a87f90efe1e0c2fc85d1186a5ec466c85150a0230362f191788ff330d43bf87830ea21fe4c0f8d188ff330d411a81ef0efe1d8c3fc8cd9181a0ec41dc8cab28fe3062606c5d533211fe60f78c4303b608d4375877f0ec61d448d7942f0b9a1fe49458b7a8ff3076c11a8751235e1734a1e89572642310ca1784810aa2093c0f7877f074a1fe46068725187e342c3408d4b0762) (ReplayFast.packedGroup 6 0x18cc6ab98830cfe0d143ae86cd0e9e0d541e882c5190e1fbc1bd8bd505a61dd46b193111205526ec4187c90c6a18cca4d83cd3145526e31a863329356256c4186350c7208ac0fe8633314a0d54b4598ab2937526cc4a58ad850a38a2c55c75d0c6618d46ae8d571872321c0f68e0d1be20e9c0e28cc529c62f52c52d8830cfe0d1436d86330d9a1d3c1aa83cb078a5a2c3f78277314a355c6438d6317aa0b4c3ba838d12056296c4183cd0f9218d431998a3a936565ac4dc6330c6a4f42c4ad88306aa5a2c3e486db0eba18cc366874f2b2e0f4c1eb87ef06f609dc7239885b03e380ac41c6350c661a9ac40cae930fb2cac1c58b84b0e333e4ca99602b0d75bec9004df99bf635f42498df8b03f4c44c0f8c90a6234c441c6838b18ad38ee6c08e3b092638fab43d6871b65334666887b4b0570a1c0ce4df7915210826d4cdf71c5a0be46d44df58c6637d4666981f305537d631991a7071a253c6fa91d7038a580c66458678eaa1d3c3e758498c6a18dc2b7843e9c1f37c431e8e0eb03b60746b64be3b03e2f8cc15c3871be9607e6b681c517c5600e319863530056046112948308da529ac02c70d0e0e3102c01cc8b0d02323a720ce3f1c821f5c2fc86291bbe173407181510fce5d0c4aa855330d9387616a838905f9368e6d1853f1c395fe67018e2904ae3632bface731bde182c74257eb9c0638dc17c8db2afb318cc31a807f00fa1aaabe9c50117a935c631a8d7097b318cc31a8bd89ae35f4c34586811ae15f4e3198635302235aabe3c72b1c515f1611081e0af7b18d431986a70eaa1d3c1f197b18f9e11b49aa56c1821a5b02bd6c46d0d555e7eb7a979b88d21472bc0d78116d94d661179358af232dfc3438b82af030e6469757399f663e7c1448eeea5e711a49795737a59a49d43325709a0c23adc12b906cadf30e645b6485190a2216ab6cd09722f218148c2460da12e45fc3069178ac931b2cbc05645871a5a0ab0bc6fb0d365e0ab04c60b0c1245d2556cbc10f6d243655687e68d531aa4486894cabf31bc43b286872c964e32af4c50b09d5579e7b195e1899e45a2abec7652f25553e8bd916d09923daaa9ac06d00e216d2a98c7a70a4e508a695c4811a55547e2389608a9831c54a6054e98d022c92a72c71b0f4a62a2a5cc45f08d213a2a41c0412e1151f607680e9206d51ce1ca92b6a77b1e349de542b8df6074cbde5423809e014c2c054198eb26012a0bc5db0a16130aa07c5270f4630ba9f8c2c504f14f6e380927e8ff31e4c0f69291076a25944b1890f10f61fe433241ef8efa07ba9dcd8330df61a6cab5978283df1a6c0f75393a4e6004c3b0852d2c8a00c298fc5570ab640ba97cc0532e6d4b965e283d8a5b70b74c1552d7872a4e043a9837a8feb1bfc3fa46158b9e1852960d2c72fea0a4a923d29720251e163898784a4070e2c11883af23331c5c475507f844e0b3a6b0c6f33325356e1d494729aa3031c9ef94829a7305d47a74d2b8e4213ca678d28724ea250a65fc45d087d32be3ca85f51005327e39e87e08d871e643614c3b80261b6424398c6985f632c2e54c2d8026149c3d398cd23312fb62918795320119261c283870c912fae3ab880497931bccbec4bb18f362faa562d1ab1bd92aee15d89ec955318acc9a46ad8c6a18cc3564a97a582069a53ecbed129d25766a6931d1b1523ae4ae88eb0e7a553a475d25f0e722572424c3ab2ef51eee37287e08f0b0e9c99681ed24a60a32349c2370d251e0e009956b03f2087418d477f844a0782388c0132bd11b0e38892468d6f04a4b4a951e8d271c8c96d4683872e51f22ccc091006115961d08d5a88eb2f046b085851aa10fee0098041007e0c7a18ac01306360c5419043298cfa541433b41ef8f4a1c6c35b8bc90ced076e9698bd6802711d41fd80130ea215949bb81ef0b320e640ed87830ec61d34194920716950ca62f483288acb159434986828acb1594009468383de16641fd85890f1e076c80581ef0b320fec2c487830ec61d4466b8cdb0d865e4a23ac1db03de16641fd85890d061d8c3bf8399184611d4009875126ee159459b477f8bca0ca2341c76303b607bc2cc83fb0b1211d43a8877f073261bc9bb86828eff076c0f7859907f616243c798068d071e0c54b8d068653148c3c785890fae357c2e88e5112aa236c48085630652609a27bc62b09ed0fee34182810b32004c0f781db0f0a1dfc3c1874d28562014a1388090d961b5c35383a507f61a2c0d88b250d9207b45d890e9073a41fc0ff43fb8b3207bc0d881db03de1a0c1fd80130e9a50aca1388050daa2c9497295f88d6b08ec1cb920287f70fec42486830b3207bc0ed87630d161ad41cc87bb0ba20e7447581b117551ad60f7859903b6212460f86b5193d21263c181ef0b320fec42446838d06166400981ef0f061d348fa81b12f3e3002424c1b119791a0e0ed81ef0b32307c34586e3109229f41cc86831abd29f62cc801303de1d443a691f526ee50ac0d88bf29093076c0f78599183e004c53e87510e9a481c8fa884894fb07bc0ed868b0b320e646af895512021e4498f4849a6ee3012410c71b2561205e78f90808d2761cc0094683a4d26002322c5cd235d16663a6801323ea2bcc3a68013240e2cfc05f874d0026481c8fa81ef03b61e143bf87510d162014a1386d50d4e30ea23ac78f083e))) (q (ReplayFast.packedGroup 6 0x397c2af8dc29c1b055ca7e4599809e04342cc4e0b81ee37fe0b281ac9beb03bc0d64ddd8c6618dcb924dd98db21d6c2e14dd1810604926ddc45f309136e602694ac9b5312c42f14da7820a49ca6c9c6cd0e9e1fb25f0c04d17c1360631a8637197d35c607481ac9ad716745e085a09ac75184b4645998c7218dc01e8598922b086c14e8914999b023406e80a499970a849ef4c47818e009409a4c418092082c40d4bd9811e59da058c08f0161219e33f87cc83d7013402882b682ab07ac71b8155065618d431c886717b1292639792690f75219e0aa83a503d6292474486d30db618cc31a8867055e2fc43534685866e36e20aac1550d0a0f1c7294bf18eaa18cc31a874f2f621f32513c6350c72086c0fe47e39bb23772342c6db0da6289c6238a2717e2055451387e318820eec6668ccb0db61b4c513935d0d0a05540f5875d0c661d3c1d1831f17c22cac5bc8ae90eda49242e692c8999b05543f18ccc988329246208ccd873a2c5a620c1eb0eaa18cc31c874f0efe3102665c6851709311e158886714923a223f1ca27188e1f8c645c3bb1655311e5138bf194922fc25f0c03f0c7218dc04b810700611f8e17486db0da6289c9ae868502aa0e1436686390c6e0d745f083a31492311cb45886727e20ac401e808f2aae00c440f812b170a1dc464594691126256c6d087e299171d6c3ae816b2042045a623c1eb0eaa1d3c620c7cd1c992fc636986db055e219c7274be1944e0d74342815503d62f845248e4c97c30ba41d187550da61b6c366874f0f9e1f34a93968b10ce4fc46d482b10792555ca18970a949307ac3aa874f0cfe1f346b84a279bea2c02342c155073e1a140f58e368d0b05541ca8b17068e470c342867f15d22cac319987116f1219e31a8639043e07f2342c1eb0eaa18cc3a787cd199635ac5f08d7130e105566fa8e0d144e38e47df81550eba1b6c1c081eb1c561a141a387550c6a18e43a793c9040231143e78e0b2b0a4a92342c1eb0d0a1d749e48bf08d0b1d7471586350e9e0c6c18e91ff1ac505560f5875d0e9e31046dd81552d5a0c720aac155188236ec6238e1b0d0a038406b80dd1bbe364c6c081572a32555c09a810d23351a160f58e2b02aa31046dd8c471c36084c648863319161bac3b68c570d0a219cc8e82c28d0b07ac7158c471c36084cb568da7029629245238633110620cc342881d069e390c22287ad03621ab408f808101fa04d2623c633191607ac1e797bd1bfd1a165238c8b0d0a2072620c15503d638ac3ae86350c721d3c1978e0b03fa47fc10f831b3006390a0aac1eb0c6a18e417481551c1607f410082a923fe02046c98da52d5636ec0c381231ba105560f58e2b05d218cc31c832f1b76310409a808102aa078cb544c4185d207ac71586330c6a18e431b8105021a5aa4b4581e31c86021432f8e3d087a466c21f4a27944e37d43ae8fbf16024f2461ecb17185f2e141c48b2a86a74c4466683531921289e6fa81eb0eba1d3c18d8a270eba30bc59593c9160130be6178c3d0e9e1b343f78b84987b0e2c5744c2f8e9e07ac3ae831b03821d543ad81d7187a5abc6174c3da38618cc31a82b9058a30f46238c410dd66014a4d4a278c6a47fc36986db0c6618e4037804d144e078416282b09bb352446ec549bb07e5f926b1d6ad1ac54a961978dbaa043466c09d4fbf8d9a5a62706c63516fd37d614086351bea07b45bf4df58c6a18e45ec4d639b760cbc7054bd9840238620f5c1eb17b23a22664c79b0e260e9cbfb4bd98e9e1b3481087ef1b461b4c36d86330c7235c41ab835503c6600c6648c411c1a358c1578277074a37d45ec4d638e9e1b343f78d63058a4a92664cd7106aa600c31c863306ae078c3a786cd20421fbc6b186db0eba18d47df83cb06f6526c1c494e91991526e8108e46a54b4c447234fbf8db61b3413b8bd91f7e0e3470d502183d63a246d18e41078a0f446208e19315a394a7dfc2bb17b13106319863518821a0461e4e418da61b6c1e883c5055d383636986db0eba4f241dd83d1055d37fe3408e429be337846ec865f1bd5359e6b38e889bab1bac3b690212879368e31a86392cfd36865ad8b850ba22dc26b9c55b2e8535b66ff853f1b41359e70c865f1ccd358e31986353039321e1878e7897c73a2472d863d1c05240e6d18e2283d718d40f598830f9218cc9e8846b12060f4c3134bd59b665a5c6ea41eb83d6620c1aa968b0c6618d49e8846b12061b6c366874f0fde09dc5ea8e470c6662125eac6db0eba0dec1e68fbe83d73454bec822b103e463cc4183552d165a8c319863527a22a3c2358445120617e43e487ad0c7207f41a286db0eba1b343a783cb07ae0f441bd87ef03d638547098e111be238346ec8e0b00960544071981f058a2f7c5ea8c47074e33325efd7d718ad2f561c48cc903864c2a0f5c74f0d9a1fbc319863517be359c6b68c8b03d61b943b88bd497bf1d3c36687ef17be1dd43b68c9097bf1b8c31485cd0e9e1b343f78bdf03d62f525efc75d0db60dec31a8d73191e2c9416992a507122f7c71c82c5074e31025eac0490e9e1b343f7875d0db60dec2fc81ed17c62f5472e8e5f1bc20544b9f4be38c66311c6488ccd058a2f8a5eac1ed0eba1b6c1bd8bd526220b14601838917e12f560248e3906623902481d8a50da6625436d86350c7208ac0fe82af2936) (q (ReplayFast.packedGroup 6 0x47d457687190ea21f8c591877d164e2c749bb8b190682509c59284f92bf11f8e58e86eb0c761f743a686851656481c58d80130ec61d443c3937727422c641a0871b080211c427c8b250d0246da342c01316061f643428b270ef61df45948b1d164618ac3f18b1b18522c64be08b1f0f2a148c93894b712c11f8e3428b270ef62ca43be8b23163a004c58187630ea24ddc179c7d916320d04200895d183a4e3433f868112aa2c9446894f3163e1e542918e3905e63942342c68516391ab634587090dd61e2c95c89652e8e551499096308d0b1f8c58d868516461e0459486ad163e1d8cbe0942f16320d0459286f1271a666494547e38d0a2c8c3c08b290d5a2c7c3c587632f822c641a0938d129e464cb2d46858f5a004c581863b0f0e09c434246ad8f5a004c3a885890d5a2c8c3c3926f0be24e1458d46ad80262c0c3b187510f022ca49bb8b1906824e344aa8901068e609a342c68b0aca2b5467c93210abf251c69f42718bba1dec5938b1d0f022c8c3b18b210d1609c21fac6ed2cc109c68df85df163104cea3d85e2822f045c8aa84c9229d045e26784cb229901866e686d90eb6157c08b80610c36170a030c061022e04ccbc780d124021b4cabf41338abe03446ff868523860fd408b855f00c21d543ae86330c721d3cb488d81026612ec73b8e611c7a09c4a968e4306361f447408d371a4a5a72138c55f02660fd406886cd0db609dc3ae874f01620c746ee4133822e0fd42af806104e25a446c0874f0eaa358c94e94610d5a0f243e781328d0b470c08b8da900c10fd608b855f00c20fd48e18dd90c3636a21fac11700c25e3c2588d9300c2045cbc784b12dbe157c1fa83d70976389406b8d9a87eb018408b978f01a2480400e96df0abe00f428889351b3a035c71441178abe01840688117120632ec1fc86cd2e16356486d411780c2034436c875b022e557c2e5411799760fe43668d590abe034408b81ac82672f846a38684822f04cc51380611146157c06886d30db6020408b8bd9079e0adc167411782ca01b4041875d0e9e18e4319952d063e00f43aa875b0c6a470c0569273022e05b470d83f5058a25c45f88dbd2d1e30aa099c55f00c203443aa86d30db21d7431a874f11c21f8caab8d49035a4a740b2813307ea13a26a4ccbb07f21b346ac48a380c2157c4518d49020e35b636c875b0b9535260ae875d0c6618e43a787e3024e2384a9683d50635228e2af806111461f8c481c3d711c35ac46c880d91c41228eb4d855f00c2034436d802507a60f5c4af47e3807a18e431b8db880c3363406e806111462384b488d810fc6387c6db80dd1c46156c0478ddb01a202c406e8cbb07f2240c5a747e391c2228cb488d81011e18d472187e3144e0f5c6da8de51be237842ad8b608fc7023c51387e31a9237341978e189a93289c1e786849a8f32ec1fc8633065e384470b8e0f0ab61ec46a44d25997618cc6b6853f178236bc6d5863d1a912f86719832f1c2923864708d8c914701840688dff0abf023c6f740619b1a037406980df011e32ec1fc86d90d9a18d403088a311c218746c086171b6a363c6ed8de11bce37a472189150abe125c6f884c119d9238606f8e72914739cc3aa875b0c3a363cb45858080c31d543ad857b1b1a0374069808f1976228c5f088e11a8e01846da861b12e234946e34d47997618d46f28d991c46186c721891512e239dc73d849719d9238665d83f90db21b34260861b1bdd01862fc80dd01a6023c0308063197618cc31a8d751b1e376c6f08e43122a0f9c2ad8df1084a33b46a388a9080223842ce4d759976186c4b88d251d092f864518d8d01a6037c36986d91b7e365473684e917c1349624b853b19bd2f86068818b2752374a451cd8d01a6037c65d86350c6e3604b918dbf1b2a39a47378e6d0ab2062c6e98be11b5a14fc69240b182ba06b2047c0db011e02c46bb817f1b0d02c606d808f295a36147218d8901aa35d448a8d7f2d16360c32f88a3009a5b0405848a3997618cc31a8041155e18f46be40b181b6023c6bc81791b0d023ea5680e301a25a3470480b1009a023c48a8e3f1c26369c4518dd32cee05dc72548a38c7218cca968dfb114636b410282492ef1369e071968d0c7252b4319952d1bf6382448a8e13009a00f4047927301fa02c40308847106a369c6df8337065e392c1e58e2e9b4f38fc01e8da71b5a0bec08d568d81aa5a346ce568b89c25a2ab46d68d2ee63762b46c08f0db21d6cb5385c8ad1718d431b9760acef0a840634e4388d6390aa74c3e7084152b60708e28a93703840d35491aa065c529f8c44d2585048609088312e1936f63aa874f1b79332e0758cca9c5b368c71646adb0ce1ab2694cb4f16aa107c59f4d258eaa1d3c69287cb1a51369e0278da6a6231dd4cb54e5f88aa142497a859c9087069c42182c29b8705440a18dc29c5b012c0248e109c13038cb5f46859c121a147164e5b82b22c7a6eec6330c7251840f14d4faf8e3a2265dce5b2d0a396c6ee8e5e985735246158d4f18fa32ec3719932a54b081c12c828710c940860ac8b029f7f26340ac89c09b4b36944c24e759052029272fd36127d9393e0a08e749c8718cc31a93549c7b39dc2ad8dc69c73148c2a64b99989631b41c58b989c573a24be38e729c3705940994dbd8f9e620a4b8c9711c36155c2ac8dbc9c37) (ReplayFast.packedGroup 6 0x1cc03b80792d06267c2008041008635224efc9df1311289e4b2891328112796009942493bf2794513899f064a2a344fa8a450ef61fbc3f886fd13be10044f4c5dd13be01cc021807913d2147c6c7c50122b12a365468a61109229841d5807500e601dc03c89612352580cb414a8d864a00fc020934293cb29843848a27070a27941cf99a913e927961c28a610e12289c00b801905ce2794cd48a4593ea279c4f849e5870a29844f28a451b1e2a344fa4d8fa9762982522c7093352277a4f2c38514c21c244cf8325080229143bd89e511fa363ccd489d693cb267c3b9862b05ae29841d58797064a1f648eb88fb2f4e51a4291816b281e27926c7c99f0802468c4ba4a4593ea2914bd399532345289e51389c4901b1e5c4064d758082010c37c865a97a31c243974a578dc61cba51fc041008635d251ad489263a468a515c03f0082363a514c0471c9d278e3b6938e864b298451489bd0eca278c52b832502b2293ca3f8a2f234e0e340e2834705a62f421fdc68b19f10c964f18a2900ea01cc03b8079064a5914a3f89bd1b522982192ca29137a29843c58a570fb24cd44aa83fb064a28ac4ab4325937a28a45308765064a31a21fdc9bd14ae28a4530933512aa24043ec878b13c618ac6cd81590c761d943ee93cf0f6e609c6d5893305a236bc1fd8787147e541c51a4daf80ea01dc1ad947f00262c94a838a529b5700fc02185350a663ee26cdd1a7071a0d1c169962094af295c4de941b14c1295e51489e30de626f43b280410086469c3ef87e10716295c6cd947f09e21be499d4d9b945226f43b289e30de61f8455ac07500e601dc03c964494af28eca3f8a5693c726f45308ab513c6361c0ac8a4e956b2ad46afcd8712e92ad64de8a611abe0e145f08ab49abf28a44de8765007a01046af89db046e0b1413c87bb0e021bec4ab8a4b313a295a6afca6102b226f2515d3211c6128a64e28a2b1452289c54689de956b05644ed4a2b94562b246cd8a45145229b45498dab14ba090403b80792f762ad43198d5f0df21c7c9094dab86ba35e211ac7970469299e8c98d949457279c514803d008628ac53386fd08f6177c2604a2b937a36ac6d78db720ea28aa6dbc76714c21e2c37789e7007e00f4020807700f20c6435883450e121a2caf1961d04aa095c7624daf933e36ac6db81c505d226f403a807706b636ba6dbd26d132136be03a803f008201e42de8bc11f2642b417b90a69b5726f453083951b5305644c44a8d8dfa177c01e804308f61302514c9c51b5e26f45138a8d080201d401f8041008601dc51481b113b651fc1ca835b13ae0d1c7d190a505f64422514ca8d0802279c530803d008601dc03c8a29073e1ac4384868b1b6d28a654681b10802279c5308075007a010c03b807906b636ac51483950d6236a43848db7a0e23b3412c91209b57010402183471b5536be4e28dad93ce26ca6d5c1c521492a365308a8d02b2293ca3f8a2f14c2056452789e71506361cbdd89e29b37366c5304da98d1628ea6d3cedd22ce124c8be4d9b82b251fc52e4d99a34246d4a604d958bd653026c8c687155d33463b282fb05f233426c7c39f2685362631593069b0f0e4c5f04d858dca1f926c1c18f030e3fb26c0cf2503163bca530ca6123f22732479c6e511e5289e1d08a269aeb1df4a274a619aea4e645304d7f8f4e551a479c5e511e535f620f923a9af306c452e4d7794ae279c52e4d75a57e2732565c6eb0de627c254dca45068e2b22530ca9b159606c45304d63887a16026afc04100861be46af485399f20e1c4294d5fb1be195c3be86ae9a93071485d4d47b052481269bcbc12f250da616a87770baa1bc41b44d25807a010ca0b4c2b8802468a1b4c389246e0da25f0c2c530bd2f66372928a93cf1e044f34a27846e1bfcb5c442187ce01a44589565084123861c981708827116c20948a3850e0b0a426d52700260c4a342d6f916a10bce0ac8b8084e3228c59582f3164e004c5818763144e2c94343893505e62c9c5138b250d0e228c59587090d0a2c844708b1f109a2c6c3b191b10b9a09c459486e52f261f7c300964a944f228c5958685164217bc4708b1f109a2c6ca79867f11462cac1798b2700262c0c3b18935868e5512179c8e1163e213458d82f3285a2c92179c76300262c0c4518b2b109a2c6c58e877d16461dec59482f30e121a145908d5f12ae243c99085d10dd61d3c3c9928b0d0249dc67c926b15aa0a14c4b48e18d0a2c844708585163923864518b2b0f2a1a1459085e7109a2c6c3b1951112c625844808811126a2c9c93787b316461a1c592871d11c124d63428b210ef61df45948b1d1abe2c8a470c6851642228c59587950bce1d343c08b29163a64ec4aa89632842571a426c6851642228c59585eb0ec6213449a8b270ef62ca44708b1c926b21343428b2111462cac2f5801316061d8c3c594c112c624041a387b6909b1a1459088a3165617ac38a8935164e1dec3be8b29163a2c8c4268d5e926b1a145e08b1c920753cc59248a38d0a2c8458e9873163617b434288a3164e2f04590876311c22ca43c08271164664acc03878f163d23862e894ce91471a14590874d0ef61df48fc8b29163a2c8c57692070dca2c6c61485ed017e23cc58c94ab27fe2c7a3f1c79b2ae91a163428b2b0fc62f9c59447e38e9a1a1459592071636)))) (q (q (ReplayFast.packedGroup 6 0x27fc3b886e509fa0e248119401030e3d8a00dc9db077a265c1288857003629b451d8a4a8037006c039807913e60c9428e89db007a010cad792b093f71dc451a401b80f227cc4ed8075002e04d41de83a50066006400d843b2f4a28fa192c9db00ea005c09a83bd074a509c4fd8a3f13e601e400d843d132e00cc03b8a07140628645088325083e04c450b86ab203928fe4f98079003610f412882d3132e215c51f8b25150e29a45608aa10fb6539c29183250f3a22346c48aae947f0054039803313e6032c42b8a3f14f62a9405f841f02623bf251fc1ed0f361c3412882d313e61f5c3b88a3b149a293c529852331b928d61c49280945f0104021807700f228fc37d86af0cad265e4f9899709f201cc03c89f3091214644ed801b284e10f451795e122f528be019801500e627cc0658f62938b215c4e249f58ee264fa4f9c9db006627cc4fa924b143527ce4fa8a2f0572094442b82bb13e6492c56449f3a4961b9439089f3326629624f9c57f14c227ca4faca2f14ba28d415c88570066288415d8a6113e928d652e8251145e0ae40198075002e28d41de8a612e26274c09c8a11071a469c4aa887104a21dac3d68075007a01dc1ad82d3068e04c417e82571d4928d600a803300e6031c52e8a2f077a1eb4128803300ea006403b81f906b60d1c1d98a3494c300f40208be094bb005c00a817125d528ee3729932946b3cf414390ce945f492c51786e5146a0944019807500e601dc03c8a3b2cea1b941d287712f6e1c34019801900ee0ef40fc83470f22614cb0e8b250cfe61a251dc3a50066286cbdb83bd14b128d602080432db61d343cf807900ee1e94357865900365c4c21f8a2f0dca09443b8872125da12042e684e90fbe13d44ab891300661ccc39b870d1302286a517ca2f10ae492c54d4a2f90ae00cc510870d0e42202c1d283bd14ba28aca138ac094571e6cbfb49fb8f3e481c03c801b284e10f403a80170b4e597a4f3d603038a475c8f5485793f6215c4ed8013322a1d644f394d893f7094442b8075008201dc17489fb145628bc85782f906b6442a517c9fb05d228d2515c9fb05d2215c03a803f00ee28bc7d549fb93b61e7c42b877b0fde279e3658804936743cc760825b2141215e1cf8856935708cc3c249818d1636424bdc77529a1215e1c283a110ae276c3cf877b2576279c019897b136626044c4897505aa1bbc0e291eb23ae4cb242bc3a110ae279c03a804100f216f44d989bd1356267c4c089750b2a071485f49f1806608cc11889d293b71ff44e649d783da1b0a08bc1171eae3d642638f5490af1ff45f389cc8ffb27ec3fe899110ae26f23fec97514c228ac4ed89d713f636b411786ef038a2a0c3fe49d78576275a4edca2b130201cc0198077059e27ec01f804113b642847cf82f905f643bc87983c5072a4cfc87b49db93f636b4039803300ee0b3c020923490af28ac4fd89e714c200cc03a8073007a010403b87ad06b6215c16789db072a32a44f88a3b05760d1c875909f04b63af2654ca610ece32a415d97b913ad32a653083b52ba9215e0ac8a61076a27ec42b86ff0742617cb5c82b9047657546bb4a2b93f666c44ef8a2b13b7298442b83b502b2276ccac8d76945727ec51589bc956b010402198df0cb21b84bf747fd808242bc1ca89e714c21c5c4d98989156a0ebc16a87fd13d21dec3c491ea956b29844c4996313792a0e01e804126e128d603a8077145f28d41ad8a2e946b00fc02082f505ee3e5a517c03f008242a417d8fa493f7215c4e249e985aa55424c8c77b23a5215e4c88a2f13d2215c15d89fa90af27a442b8991145e00cc40689fe93d300cc4bd8857132228bc384803d00820ed44fd97a105720e1413a89db02b227a44f94a2f8ec61dbc3b68d75150527ee4c886e50e1200f40219291076a2594cc889130b9a606c3994857932232a401989df12ea215c4fd838d1a49215e4c88ca913be25d4372870910ae28bc3cb83b51469215e4c88ca913be25d415d8d4900e600cc03b82cf0e1200fc02080430ede2ad442b8f9d21e21be432b85430cfe49aa55ac9911952277c55a89749a93277c1c28d2490af215c53e953890af28bc42b8a829a4b00cc6a48a0b145e1dc46924d49806601d4039807700f21dbcb3a8d2594fa1eea654c03d008208ec1c9966c932332a41dc899099531c240198a0314161dbc2ea83b7288126464c8899f0e121dbc2ea9440948b0ebc5224be1872609d2546c5d30a0245e2530c03312f52916119919891d70e2c4754a358ee2664a4f4c03f00820e149a192fe93bf00fc0208013072247024d3d2b911df218cc9f403394c2277c019899f008623bc2ea85d10a8626ac4c897c11a4a269c4cb85f122c923be4cf8a6113be22963b78c9c8d3310042ea8a348067267c4ef876f14c200cc406803312ea277c5f08385133e1dbcb1d8a6087d3253c8c98848806700cc6af8988864b1df46ba425180ea01cc03b80792d0500ce4f48a6113be1c24379899f0ede0c943d687d9007e00f401980431d3a3ee46d8825b04ae09447d587bb1f3e255c1e883d5121e244c48d8fa51f122f441f4848f041e053c06d863d08a638d4452889f11de206c654869893d300fc0208f9693bf27144f389b313be0c943bd83950fde1bf41dd91c51b0e267c4c8840113d251fc1ca83250ef61fbc37e899100ea) (q (ReplayFast.packedGroup 6 0x1c1c396872f09ea0ae44ec89ca93df291ca3f8a5e93b3235c8c9928712860e940f483df07b60ab430f81ab06ae01346dc49d5807200dc1c4996e936326ec4c8877b0bba4fbc6a993750fe21b841c28395136200e401b89d513de27643ba82d532d238c24d8c037130e25fc4d8868105aa2ec2321c03900761a043214e31807200ec3ba86469c5f1bac99a931d1c413896a3692cf26a5388e01a803b1fc5388601c803b0eda191a12fc0350072097a666c0dd040e4c346664205840a0bec42388351455005600a92f29c3f0054b604c2d802a30b270ec015272530ee00a8c3a9c37005497c4383802a0e0a70cc01528e9385e00a91cc9c2b0054bf14243802a090a709c0153045384600a91f69c1f005493e4e09802a4bea6fdc0152ed937c600a976a9bd30054b754de7802a4ab26f0c01523d9377600a95d89bb7005493c4dd3802a55da6e3c015273d370600a93d29b7f00549a44dbd802a4d3a6dcc015262d36de00a93189b5f00549814dad802a46326d5c015251936a600a927a88f3005423c4d9b802a462a6c8c0152431361e00a920e806300540184087802a021a6bcd6fb02e1357e0f68d5e9aef081c10990d08843111c210482b814e20ac1a74d759d8e095c8574d6f9a7e293449f4d5f8d8649d46f64d498c561dd416989309a771d6c3ab87512d0134966b787ba99d35b143f74cd1802a11a496e4ca9a6de064c0c08fee867717a419d48618bda218263cc6e72a7d28860838a2098670ecca6249db82ca276a4fdc2d513f52fbe3af941897c31bb4c5b42db8dc60b6a5e5c39923cd2ec6377931093ff02744ff47fd89f21ff2429c23110a52e363b88e1c9597055c0d64ac98ba22f2a560c7652c552af61d38bb0945705045154ab982024c9a4e6c0ed13992ad622394e8864b0b741924ab181d659da294c52919d11a4e1df8692955f1c2469d4aa58026515a550c01328850c6e009831a8643004c190431d80260c723c3c0130f0d057e0af81610fa52a6e2f995209527004c63c4a878ee65eca541c237301d29f637197f094f71e349f14a6d8daa2e32534c79528052986017980a94bb1c1c9284a5980265f9a529c7d91f0d102e009840a949f0ee4a7d4a4d8ed642da525c7672bc528fe3c597d0946b1b9cc444a2f802a11b41149302945703fc08d4a2182ba048ca3f81708c9b004c326425584aa47cc5918b03038a42cc0f38223143708841ed4255a23e47ccb3981e521665fcc12a90f72ef2474250cca1920f642640cc8f26943328648a481811ed528660c281831ea5285e1c68b16942720448d482d52ba21aec1b34a1194fa4e32505c1751e01228e2a180ff0282563a435c20710d6228a2bec053009e149c3d1857c940f142c9d184eb2f165642501d85710c654424ffc015048a5da218fc013063d27ce96f892c93e300548f849df802a54da4edd29d0b75274e227803b01c6053c40d49cd89c20322137d78f016609bc04949c58fd64d8a4dec07f00fa1aba4cfc0150eae1f2cbb1822b2865265e3b28771254d262601b80351d2d21360b0884c93030054c7a95ca92eb1b8c3c7858f2c352226adb95e890cf1c2c48988c309f2507a42bc90110f61e441a38d3f067a19fc61947fd88e21c2c2684657812e1f52278c2c529aa0ab4917886884bb1ba411782bb04b90c96009839706350946380823d015a09e20fdc0150eb21d7ca118ce90061032ebe0955e80f3140427c8ca680ef1e845924075a20260ec76c407384820aba021c015010e4bc411487cc8083005407c91ed25e21f3201fc015009e4c6a01ed2bd098100ce00983cb06320c7411081b703c10066a8d983b07bd005e36586d704f9005600c899f002a06c44de40158ffa273400a835526461d6400b863b002601dc03c87cd0037509c35540198036262200bc01b131200543fe803300ea01cc01f80190082010c03b8079019600f4a288ab9073a005c0fc831905720e9c1a283552f9e61a43868a2b155d00f64ba803d019627141c582510e1a0aec19281fb12490c9600a93230eb20d5400988670e5d09464e2838b019600cc00c807703f207ec492801500261ff403a807300ee01e438682bb0e5e2ad433f8ab9156261a44c041fba3524cb2065c0150066010c50b945113a627c44e2838b111227140199937141500f64e280150082010c37084f11595006e4ef8014802f00541ce985e802b276c1288857006600fc020801725ce0c94065803d002a288450c86e50036286c3c68fc919a2430a065c04100861964bdf8656802b0c9400c80770066276c00b92e703f6032c00a432593b6005c9738019008601dc03c86ab0d5e28bcbe686cb3175032e8a5828b21d100f64ed801725ce260400d8abd0d022ac200dc017295e276a00ac017002a01cc01989f301963d4400c80770066276c00b92e703f6005403989f30196094401f80411e623ca4776828505f60be479c8f4907a23d0200bc9db10ae0ef400d8017159235e45494017802e01dc03a89db00360d6c1de801500e600cc4f980cb04a200f45268dc114b100f637280173266094200bc07700ea276c00d835b04a20b4c00b8135077a0e9400a8073006627cc06588571442286c5f789ff0dca0d1c1c494011e86061c803401b84a20b4c4ed8075002e04d41de83a5002a01cc01989f30196215c03c83250a3a006c5108a071426) (ReplayFast.packedGroup 6 0x21b63bd935b0f9e28bc1ee48519d92096c858480395ca2c4cb018b268f73104c27398e30aed1d0651e8a068d8704641a2831c8d7f11ac28f466d8ece58943dc46438cda47fa2d1c2bb3069091e37c86df24c6091c6fe80308afb00d401c803b006e3e5474c84b51f1915761de94950afd127e37295232a210cce3cf87ce866303cc28c4301812205c212fc4630a31057e3a386208197253493a927080bb17d4098928f2bb9016607882ce800726dc4d889c31376000c02c89b700ba057c55b877d01964c9455340cb8dca032c3cd862d1532148c18040cb81960b4c5128a47076607b421889f704be214449443018ede1f5c01d803711f621b446683012736152a0afc9b7007632ec01b924b23f21e7c199877d0f961f342c185af0b4e0d54a31844102be127c50783b303da0cc41de8f98893f00dc24f8a711412107c0f68f9a893f1e643eb862d007600dc3b785230a96233447d849f05a628b224fc037083e3ef2199d1f924961f5c2ae8a75142a2a0454e876f0a461e6420f85f3093e52743e98a39068a0b4c613405d936e19fc02e8ab70aba2a741998a808abb47e450a94a12c9e28e41de8a3b14a90cce3b7924b14ea1e6420f894d0be6127c485949d10de28e4a5789d5077a295202ec05d13950c0601c8037068a0d5452387710601032e16982d713dd0176351877d136e00ec65d924b00ba11043cf924b0efa19fc37280cb0666269420f8994866700ec65d884d007200ec01b8f8f0c9e3ed2198ca33147629420afd2253049032ea5783bd074a1e7c8fc924b293a1f3c1a283cd0c46189c2e6938302be032c02f8a2c82bf00dc4fc89fd0ee20b4c1c4890c819702fc065841f0be63d72065ca3300bf0b4ca45405d8f3e492c2d398f726964e9a02dc2b924d501664dd89b70006057c065805900b601742fa89a480bb1df42d387a30f961f3c35186a506b2017402983331b0d01763d185a70a55016e4b6805b0bea0174539405b8b4e17d4539405982be26544dd89b70006057c065879300b2016c95c8961102235344c7405b8df200ec65d85db24fe5f04905805e80b326ec4db800302be032c02c85b10b5e169c4b7805b06621a946dc81ab28610cc637c877d007632eca95805f8a16176c44498da80b700ec01b8fc722ca558ca1491ac80b31e4c01c803b006e4ae44b2891300b212247e390c122ca4604b8d864f066245b43e98a7f263e0d548f240598dca17e402c805b00be00e401d8a630aba19fca048509119223942d1915f0c9e42fa2aec96f0efa1f4c9f285db1c5d0cce6e093d4819729d4540862d0f261c3c06587d7007600dc3b7833323de258c468864308360cc454e855d1c7229942e68a06866700ec01b85830b4e2a74291854b119a464c45788fb10060ccc2b140cb8196169c2fa8a9c819700d401d80370bea2a7419897c13182466cb8d96ad021a3a6c09a807b0195057e4dd8003136e057c2fb857d293e258c54086438f261dbc24f870f0f2600e401b8871249e198433f87d3068a0d547188a388afb106c20f8a9d0a9b169c198449f807600dc2c185a7153a148c91d94b10a95057e4db89bb0a9a107c387879324e2259448786610cfe258c46185f12e6e127c3be8035006e153c3fe833514c625bc37c93e52a5646f47688fbd095a057c8b4872b21f6371c504433591b6148c19a98c48acf0d143e94335866a159a2a7c3b51abd15364d2849f8b4e15f42d3805d8f4652843be87cf0f961a8c1ac8357010e370401d8cbb006a00dc31380f31d3a48949e54003936e26c432186ed00ba2b1c3b68e21120a2354001855d1515000e37689b1158e388448288d5117623f446b876d0bf200d401d8a8b0baa127c71186bf00050cc63d1963680bb190c4db83310d861bb471089051176235447e88d70eda17e401a803b123e127c71186bf133a000e02c805b00be017401d80370a9e15342d0874111ce000c3408660923f17342ea8a7f0b4e1e8c91c963709b6187a361c9b70d861db43768e21120a23542ae88fd23262a6438795dc8abb00ec01b855c8d871bb47108905117623f446b876d0072492c8fc86c32d862812361ce230d8617540f68a088abb175471c43318f3626c4198877315210cc637680390076191c48288d5066225ac548433195221bb401d80390c8e276456788fd11ae241c43b893d0fa619fc49b841b12861c3c48288d5232600ec01b891f143e0cc449d88031546155c2ae854a927b00e401b834506aa38c4521491f8fb2241c43b88fd11ae464c990862d03da0ed499e8665127a19fc48f87d306aa290a4ecc03923f25b0c50f496b807600dc2c185a70a96148c5514643936e26c44dd896b14d627648fc8acf0d021b8c32188fd11ae24dc20d879324ee241c43b919326421c3c3ec862d0662200c48f8a4329422a8c20f987b14f1247e20d8039006e1dd4169891f060215741a28aa30b4e24ea198c039006e0cc41d5832b14b651fc52187750601276650f803915221dccb61496b807600dc375876d1c42241446a89d9131e37544b585830a9614849bb496b8dd638842ed88fd11ae25ac719c5110c3d25ae4b58e2f2ec64dda4b5c9b72f6a25aa718c2d3060138be1ac83571b8238443144dd58dd6388447e88d7136e5ed45044a5f8f920f8a4ecc9b70d021bac71088ed124e23f401c803b1baa38bc2e6838523f2))) (q (ReplayFast.packedGroup 6 0xae45ef89d9059207ac4f88bf30dc247cc3e58b2b0f121e84592870f16462ff420d8681312219825fec77b0fde1b2c36784e897e71dec3f786cf0d9611842744bdf958e0e944ec82c70ef61fbc0f591f307ba21b43d08bdf0fa64a749aa4bdfa53a36ba4ecc9910ef64e048f987ef0d960e94be68a1b158e2ee44ec815517870ed457649d993ba27645958a711786071485e850116312f0e1da8bfc972701fc5c94bb9acd2566c5c9c085059d2b1e3bd87f10bba1dec3f783a527021b2cbe683df07b60d645c981550d9a4e9c36781ad01d20c5c5638ba5077230525d2cf6b032640ba5c9c3a5256e06b40748317121101e603c8c9909fa324a567d04520ae1cac82f4ac789de13ccb34996c950b0d7454289d894370e948f98991158e079c1ab8a1a958f47cc4c883a506aa0f6c1ee822103c200ac0db95a706392ade1d58d5c95331e8c54c4aa38c0a180c8ba4a99b1f21f2a0f5c6d10d9607aa542c38713c129c61da8b8893c30eac53849dd93ba33141d38c3893bb0eac1da8bfa923f47cc3bd93810f0a317c64c885319e924261d983a9076e300a47ac1ff1b221e8434f8a850ce901de37481c523d628f403b4785932218fc5d283b702a918fe4c883ab074e2a621f5c78512c20fac4c891a92c062b5a1f5c2d30f0a25944878963132223d45dc8ba502aa0e543ec91f315c21e5c3ba8d8907d61d643d093c9177a5ed45c543eb8a4205544c887970ef60e543f786e10d9a1b2c8f98ae10e12258c43d89651226243c990876112120d1419f833d03d20fac33b8bbd0d025ed48a583bb17150fae57089dd13c219fcabc863f0e5e1cb41f5820701ca141448f8533028e4fca48fd14106f20f3482c8173212524263bd83950fde1b843f885cd02aa1c244b3881312ca244c3e7935b0b0619fc39782b90bde0f8c0d0861091eb247c3c288f512c621ec4b2885f26420ba44c88aa3164a05541ca879723e6095467e83bb19f2302c33f82bb045e4d6c1478909068a05ec19f4aa38f0a259442f932105d2264451e8b19072a47ccc5082550776302248fc8f516321e8c3c487590f0a258c46d887b12ca4c840aa8395279247cc48f8a3d1545247e67b8ced0bce247c67148f591ea2ab63d0877b0dee1a6ccda48f58dd21e843c2896505d226443bd88f5193605541ca87090fde095436583bb18120aec117948091eb1e843c2896310f6259442f932123261dec5488cf9070a19fc3f7935b0d960d1433b81e9125223d419ec797067923d60aa8ca123f22fca3c2c8f50f0a492c59e4aa78d0261c2551cceb1866302254ec1b70cb52a4637793c294f31e8454e48f594c62cca3c2ca910f0a334ca4f815519f632648fc82312c06301c44782bb10be51e23c2ca9105d21dec47a82d5070e08c4b01888f23ae215453c86e9297633748fc879f180a4f0c15d825d19aa070492e869b0f0a335a53cca9105d223d45518b3d09fa1c2c8fc8a7915dd2a7634d8e5894f31ba4b01888f1226495247aca9d1546055465091f90f3e2fcc47a8c9714f22186117870b10c202fc20d841f25822c940f494c891eb47e45f9877b10c2106c29392b10da623d2551c5eb11f12a766498a6302a92a665e191f917152a464c88ad68acf19fc2b34a8b89262c12520c5ef14812a06016802f05cd29fe04280810b6929e61698c4894eb0b4c6264a73854e476436f4a71874e2e4a535c771071258ea532c77717d9298e2f788f894b742ac88382f91f4d222e1d8888a94ab0b7c0f0436982d60da2528c5273245291e109930a9487121461d4315adba2122189c315002602041118313063928f63408cf88aa71e3c927890129ba19842a987b2947307841a88c5c94673a8c0bd8e8e945b1c4cc8547b58ed22ab23b3c76711da240432087b503820d1418d4a25afa62f0a50ac3470f221eda46bc8d703f121b643683da91af087410f87cc8cdb19fc20d978688eb0eec8e24155872a11d42a2815525761fc43f985650ef61b3c3708b5b15d22de45c181c50d160d1c3c8866d0b1248e45b34475a57611d45ad45558776603223ac47525760e548f98b7888eb177c95d8b3d08021bb42ee8b710c7605543bb85cd072a140423a8ae9234623f448288d71176235430a8499186a2d342378b6723365e740b78b7f03f61a049e4933d129107ee3ac82e305ca1ee40fd4475a57626449c88b8287371a04af28f7682ab4aec0aa8b712c022c5a0aac475072a47cc1cd92bb02aa173c5bc8b1708021dcca3f8d532a1e28544a485bf03825b0c5508d8b16fe24143d488d5186a2d9a23ad2bb16b50e6e95d8155072a287c6328ce7002651fc16e8c1107660e6c971950f23e62f0c2ee85bf1a0608bc15d8cfb1542297468495070f4233cc2d9847514b2155250fc39520e928561ca840b2a1d284e37e86ff1d8e5e3c8934a0f8b9e5852504c08328b108ae112822b063d281637385012fb523be477951093fb0b546c449f9861e47924fbc46713df0fc420a49d997be0eac1da8be493ab089c1118274936f0c6c16f81f8936303fc993448d8dce244c246891a934b037cb8a498f8bd636624b7c389142525b6591838b16ed20b6b8b8493105925ae319877d0ec124f637d9782923f04c42db490d84820eec15948e78f420d141ac8357067a07a433e8677056e0abc0758d86915f1e8434d88898efa1f32437c2c913e2) (q (ReplayFast.packedGroup 6 0x26440f0801915a626448f9801915c218ac3bd87f10bba21440f087ef0d9a17349c0877503662b6c200825515ba07ec2918c352ca6233212ac7a32b9642e4c468fb922460bdc17d910f18f642ea0fdc77b0fe2177400c8851132247cc57087d90fb605545d58bb311a61e7c9038ba68367264400c877b0fe2177456f40198ef61fc42ee80190fde1b8414781fb03660954590987110de1e845664255851e06cc0e280190ef61fc42ee938107d607ec3f786e104aa1284b01886f111e1e7c9908d8b16b5128600c828f03f606cc3bd87f10bba4e041f58255038a1dd43f786cb094210046c58b2b120a4ac446a8c43163d128600c828f03f606cc3bd87f10bba4e041f5825503c21fbc3658cb723f21e7c9588bf7240e29d46588861194509560e2877b0fde1b8412a8b1d1b1623f44829193117654449438615163e2c94bce8b1a84ab580c43788930f1225a493041b38ef607849c08b0503f60a3c315877b0fe217740f080190fde1b842e691f327022c245818b0d0ee610043ed82310a0209542509193123e2c5c8fc879f15d6481c0d98b06923f1404384951123c24a1c5858b072f3a2c4212ad1232be2449a0fdc1fb05760d740f08019132250fc12a41fb8ef61fc42ee81e100324e040fd848f87d62c1218bc7a126b507ee3bd87ef0dc200640aa848f02aa0a3c3bd87f10bba07843f786cf0d9a47cc9c08b0d0fb218ac2e68775038a2d442008d8b05a61e5c47e890511f622ec2918a3516ba2d0c3d195cb239e07ea147c77b0fe217748f98b69051e05543bd87f123e600640f087ef27021b842ee8317123e1c241f585010e66248c8c98a62923f3184640848f8a021c243cb873324ce498218bc77b0fde1fc42ee828f0572247c24786d10d960eec951935d07be0c5c6e280c3253a27c2247c35d091d247e15c828f06ba0f6c1dd848f85762bb2147c77b0fe217740f0801923e64e043f7828f0e12247c58783eb23e62c8c37091f3070e08c4aaa91271426123caf89122923f1dec3f885dd03c247cc9c0891f18c21404640491f8ef61fc42ee801923e64e041f5850116d10a3e0f091f3161e47cc1478af923f22de2147d1f316460aec117801923e6580c4478b7910be1e7c903828f017e2d1221cc439261121ce2808872914f079cb0683570fa521ce28d88f890df0b541c389e690db08c499b485183c200643bd9381105f26441f58b968e1f1c343858707182d1986287850d010d10e63d1857915321f2c21c93d081833ec488e90b110a2030231fc8a722f518f659984f916850d8610b814f06bf2a5c1a741e186aa1dec3f786cd23e61fc44c8820506be0c740f094a50fa61dfc11286ab005637421afc75905be1dfc9ad41e1840a5b2c426816100561e8c0f08a39010a0b2630c85b4840b0d54af68319109a525a00cc77b0fde1b3450d801906aa57b418c884d0f9d07ae4bd8873234500663bd87f10bba0062091c3b71745030617d8ad28033286c1d2877b2702264400c87ef0d965f348f98661040a03043df812305921a041b0835f03d64b821b0c38707562c5a1afc77b074a4e044c887ef0d965f348f981eb22b2638c3e587a115c50b264c890c322fa3b7412d81eb87562892091cac713221dec3f786cb074a5f34102866101822a1416482c703d60d7c3ed82b914364e0400c86e123e613d4504959b08d2118c38787a10246430c76e91670e6e096c491863f15c6123cbaf41238f7e0d8434081231d9e42ec12d8ae2824718f409147bf95c20e1c5874123a17e40fc0918f970a7e2f7a394c25b0c7a2b82060c205158e286c1d2877b2702264400c90af1d8e44cc01c82110e52566c28a8bb908d211742318445098a0a043e9912b224a448c1eb804b20ee036c0a8958100d220bc45880c12dc63d2c14e90d88e53081489983a50ef64e044c880191d8e286c8578661158e1fbc36597cd23e6449c436912331c61f2c3df87a1156e1a043948ae13352355a436c4930c7a0eac68147bf8ef61fbc3f887d307ae2712102c66106ba2b1c3bd87ef0d960e94be691f32702264411482052b361aac3d098a910de36dc4369579150a4d8c4ee4205874a08143df929d07b908161d28ac708ce11ac23680710cfe19843bd87ef0d9a1fc443683d7123e08143af93b506c2286c1d2877b2702264400c89d91d5e414482b825b092618fa102cac700e20e9443683d70ef61fbc36680832de22644114866114364e0400c8761040a009c0158bf2923f19841ae8ac705720e943bd9381132200649b191271d8e448c249891e97e71dec3f7866106ba1b3c0b885ca97bf0eac5ad42058d3e0d7417381fd01fa043c08989d917be0d841028eae97bf119c235846d0f5a4d8c891912b261e3eaa102c36104b641047bf82051fbd27668578361207d198656383a50ef61fbc36886cf13b207ac330967306f61d643af82e510de2fcc230846707ee2f7a5f9d6730f964d345efd66b00611c3e35f8cd10f95198656383a513b20b24163877b0fde07ac50d9381132200648f98bdf06b227c433086bf19a2118c3e587a1164a1c3c6e590c28e1f47cc5f98ecf0e1e3b725f9d1f315aa096c89191330e1f18f4591466194360e943bd9381132200643308ed3217a449c12d8ad48cc32b1c1d289d905921dec3f781eb17be27c49c086cb0d9e01e4a5c877b0fde1b2c1d297cd158e) (ReplayFast.packedGroup 6 0x2b8433f998690e71e54291862d11f623f42ee93ef30262b823f8c5dd105e0b543ed877b0bc2139c3bb81b327de1fc459e8b6716f21004291862b2346594447e47f1a7de20bc3bd85e109ce06cc3f88b5f166207146c588fd23ae65923f8c70900320e143f8482f836600641cf8395070a264458b870916062b4c58587f1af4e224c4b495dc8fdb1614a8885e70a351af62c295110bce583a18bccf9147a19fc18b8b2489cf2d6c00c899115b60e5458e8235870a52ea0f5c1eb00320f141a281b3070a2644448823509ce1af48fc92e715c62af456846bd95ba0b543bb8ae907562fb2273c235112207ac27385cd00320f141a281b3073e0e541c289910ef62e7435e8ba3075617749c58b9f105e16142f388728d7b47e497387f084ab148c3ce9492846b07ac448801909ce1fac0d9839f072a0e144c888d3046a095416b82310fb61ddca5d8b6716fe148ca43888d25a908d6374877b0f421fb411a8b0b16ce2d7c1d5886e846b2354291879d046a18ac35e99a916f123563b98777161d08d616b82310fb608d447d8b1715222de2469c019078a52ba448c1eb00320f141a2838511222d6c8fc92e715e62af45aa489183d600641c2899129762b6a3f6c77b0fd907ae00c839503d62c723f6c69b14f250748de871d280907ae00c83d1078a06cc1cf8395132207ac8fc97cd25ce518c3828721164a2c0c3bb8b1f15aa2bb458d85230f320aec16981ed083e381cb7941eb8032139c2e681b3073e0e5444881eb18ae313c3f688f10bba314428085850bce183a0f5c777112212240f584e7036600641ca8b2b163e2c8c3ec852305a62ab4592986d12c654442ee8b20912300641ca889083d7264400c8385072a0e7c1a281eb11231dec9c58b1883d710040f547eda32654442ee8c5083d72c0c56a82d303d5139e00c83c5068a06cc1cf8395070a26443bd87ed27de1b2c37086fd2f9a2354290875709ce21d4469889116562c0c58f8ad516461f643bb81c505a61e5431588fb23d5139e00c839f13224fbc3bd87ed0dfa23542738757078a1b2cbe686e103660e541c28907120a2de45918b0f16be0b5c5324905b34a241458c490796122b6c58e886f16a52416582886f15ad13de4f084f691db06ec0fe48d58ef61fb436785c291230eac16b8b7915d2224458b48d3876e2d6a448c40103d521d659e83ab16312186096934502e605ec78748518296053c7b843eb80320e7c1ca83eb189120be00c839f105d1fc65c38ba1157a2e523f1c2d718911dd65768ad526b22c8a27bca711765123e00c839f091d0c0e58b8b07149e2baa17fc0eb010d09561c28b03162e52ec56941b384aa06cc3d18019073e0e541c289910ef62c2456d8b1d0dea0b5417f8b5b0762580c437889316a625a49f78a630bba2d4217fd1f926fe2bcc59f83ad17ae494ca7c42558f4600643bd84f704aa591c0d98019072a0fac1d28c950762593c673428f81d203ac1f04255836600641cf964718b506ce00c839f2c8e0954582828f00320e7c0d9964704aa1e8c3bd877521720bfc181937f072a0e1458b94bb16050c0e20085f90a2a363a17fc25500320e7c5874255851e17e4b2381b30f4600641c2877b04aa1dd485c87850fe214043f1851505fe071420090b485ff0a3c2fc96470ef600641c281b304aa1dd43d187f10fc6145428085cf05fe1ba485c82310fb62d14238885116f20c0cb2788bf074a6532428c70b1ce2456448c853f1026587a3f1c7a305aa08c49bf919b02d60db48eb8a910fc51fc63d187750f0a095416a81b304620a3cb238019070a1dec59a81c51522475c1b6816b233617e428a8b2d09fa42f217fc77504aa0b541479647036600641c282ff0a0213f459a8b2d176219fc34094f3166d0bfe3d187750f0a095416a828f0bf2591c0d98019070a0bfc59a81c5176219fc340935b166e321ca7985151f210bfe12a82d50eee06cc00c838505fe0714cb48d8a85ff0bfc96f8019051e0e143ba825503660c0c3f1d4bb16f10c0e8fc937f15f24d4c5a242ff8eea095416a8777051e06cc3d18019070a224443a892d2c060c0c17f81c5068a4d6c33f960716f247e41d68af88f0b00641cf899103ce58341ab935a84ab0a3cb2381b30f4600641cf8395070a26443bd8b190f0a095459147858f461dec0e284011b1632ec482890711da572c45d8877124e0b4430a897b16360d149bf935b165619fcb03428f80320e541478b210f4600643bd84f6851f1e8c00c877b051e13de2d387cf07a61774311428f80320e7c58681b32c8e1e8c00c839f072a0e144c8877b0a4e13dc37b828e89ef2ccc16a82310f461dec5b490b9038a2a4420091d703d60db41a2816b26b6466cb0685150c7a42d2147c65303f625aa12ac6330dee194c12a41e180a2087c04341b38eea06cc3d18019072a26443bd8ad50fb60b5414785e1264a169c56b867f0f9e0f14643964f15d20eac3cb81e0851f00644c88adf072a2b543ed877515c206cc3d1877b271642e414785cf080214043c28ae923f24dfc958874515b21c1427b478599760e1438491632c4e45643f5822d0e8a203c28a47758f4600641cf839513221dec31986f70ca64e2c12a44a185a61f8a147c78507d50956ae581fb950260bc2088a9c83c32b8485c862b0ee610046a58fad226a401447e41b380320e7c4c88ad28033)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7e7b1817b20452f6e0a781431ee52f5e06a8f628e6f1a1c6aa41218292048239ac0db01aa3a3a359c7370d661cd2524c6e50eca29225dcd04520022ece0c5910292333adc7c489191fdd2ec638494090f2e34ca5d1d3350eda54f2428c1451ef50b0e10982c3028a21425ced05721222e5e0b99022972b052cad4834e970f3b847be817b1edd0b0ea5f82c2959b014c22d8086958f0d741c74abd82f63f5a55bc8ed23fe0c82556c68b0d022f6a54ec0451df92a5e06b80dd1d192a46818817b1ed92a160c1817b20592a060c1817b1ef129e602593f0918f03b44634a75855255aa538c4592d6d2996079851e94c71bec51cc77d237928a622f856f02b616ea512c1652e31286e227973094271b3436c84bc8617004c185876093cf279c5098215040e434a509c9e7218a082c87649e78412085c10990c893c3435410390ee93bb06d491449d985ee0bec85142f385e62ca24e2c15b1c3526ce10b98b89323086c0fc497b8f2a01724b4c2e517dd06ce00881b3125f05cc0bc8f02905b3a7c74581951d59004600881b31b0100467838fcb032a40ea005d30f0a7e002c008882c923f081c1098ff69233550c05249078a86125c5974905920a241c76c84911d9d241e249849522c524168ac8ed3092e45e247dd54f0996131c7b048eb8a8628a246ac9b326e235d2466c1b1167d22465a3933d15e1179616e88911642201459385e5165257f4be58b1916464e4458e489185ba1794594889117ce2caa448c2dd100a2c9c2f28b2910fa1d4c2f08b192f962c8c9a08b1c900b0b742f280191651179616e85e516561e5c43e8805129e464c930480585ba2014590875f26ee0b7458c82dd1a9a2c72402c2dd0bca2cacbd589611022615c58e45e585ba224458d880516420b7c2f28b1f284e4e24592820115da07b42f690e68bcb0b842a8813d02620b744488b1b100a2c842f2902e91231d64903480585ba1d644029207163520164488805077e2bb2402d4270eb2201436582dd164a07b414082df0402131443e82e105a21d4c26c8b1f17de528459388cd26d513660f685f3083e1362448c89115da0b7443e82df25421c6c592820128e1234e0f68f2c919b1a9c230922b2ce1231e231851e913b0d541ee487d875221f2448c759100d21f616e875907660edc57691f5165521de4c6838b139121ce078907e90df0e2c11886f3193e0d9a429c687186d1266373891311721264afa872c905f11e493147f18c46187c3c2c16301ee277a3bdc2370eeb18cc37d86de8e9708c4475430980260c2238cc6f324051bde118838b2c4d1aa6a4792908cd31b7436b892e89b302fc38c92c7258221f436384d8802b013400a442387ce227445095890845047e0a280ff05ee047a000c491089e037c28488c9118e228441280012ded027604b809d0565151e01b96a0891f0504b6b4317896a557a17ec0f908d6146212ec1b5053e0144233864f2116098c23c95f2823b156c07f811c846b05942da41fb8e3e60ca0f5d61f236a36520d9c1751b0501de040866880372b8c57d94f9168d00663bd899100320e141ca839f036607ac03b91f90f3e4d6c9ee867f046a1f6c17e83a5062e006c31986f7115e4e2c5f3920703f61d8429094290cb607043a2848f09ce151c3bb82d506ce223c44688550d522b8c12e8afa8d531f6ca43454796222c2c3548b0c89cf2c1c5a38af10eee128200dc77b036601dc3cf81eb0f9e4d6c9ee801b01022f9c2da431780ee0c5c9d043eb97360aec5f4431783d601dc3cf8019046a4d6c33f91f9070a1c6c579932d111e243c99e8b5485fb52bc03b423580320e541cf8b0303d601dc3cf935b0cfe00648fc8395070a26443ba877b271600641ca81eb115e2c9403b879f26b61a9433f877b0f9e4f748fc81b3132208d48f185b5240e0b3c0b283e1074a0fac5908b1b0d522c7a177cf751f0605ec774423597ce01de41784e703d606cc00c8395070a264403b82ef062e1e1418b82fd105e264400c8395036607ac273807705de0b543ed8523046a1e5456f8ae12a2236244b14235862e139c4c88019072a06cc0f5882f00ee08d4177431785fa264400c8395036607ac273882f00ee0bbc3bb877b15d22d9c5bc86e90a460c5c5bf87a10f9e4d6c9ee886f0b6a19fc1d2816510a60ae41f043178c560b543ed8799307a28f217ec82f132200641ca81b303d6139c03b82ef05aa1f6c3bb83850ef61bdc9f788af0b9a0c5c5748b6716e22dfc11885230b0a18b4383879930da24c43a588fb111a242c43b88cd06ce151c1fc865b2766070433f82fd0656198a18bc1eb132200641ca81b309ce20bc03b82ef070a0c5c3c2d4bb15b90c5e0f588af105e264400c83950366139c03b82ef05aa1ddc1c285230fb60c5cc3694bb15c50c5e44689632a225e9c56f42ef96562b5458f8b210fb2148c3ca951112ca25849908317164622bc592862d296d01de41784e7036600641ca838513221fc45958ad5163e0bbc592862d05a61e5429187d90ef61ddc47d88fd00ee4ec459142ef80320e543f88b2b03662c7c3ca84e70a461f643bd85e11632264456a882f0eee07ac1cf86350f4222bc3e7988d0f0a2c8cc71862b038a0c5c2008f8d214a0bbc47e47f18ef61784273882f0eee07ac0d989910fb60b543f88ae915ba2b5c291879510e62b8c3d088af26b6) (q (ReplayFast.packedGroup 6 0x69c41f8825014a3b5c0c18e92902f32c454e8817034e20fc41280a51466084c9858eb1088e3b4240bcea11d6a241c40b491980320e9451c87cd1a420d5c1e2972104f62f746dc80d111aa24645c78ae10d022a425eec019176f145474c4abd8292050c7bd4919a10a425c7c4854312311f8e229844d22a1145ea57882d27421b4c36b86cb23f2492c3cf942702ca145c55e846d0f8608d4ab88619077a0f240d597e102e209ec6e98027305e1dfc3f14abda7421b54a57879f079a1f343a89525151718642e14a1b8292053c7d2482da7421b54a578bb70b5e16c45c586190c2e286c2e5852f285204e472883cb249652bc7218b87002206cc55e8c9b1dee362c41682f71515286e00c8a1a977b3f7c0bf905c94372edc5c586170c32509c3d680030b6216bc2fc93a10daa1b5c365924b19d652bc8fc85cb0a5e50a409c83bd078e0f141d1827917b60924917892f1886282c066891f172e51f483e8eb3199a419a48fcbdb1436247c8239051042631225dbce2117174e8436a85c68fc72e2c48282d30fc52e86b448086971f2c945d08b8f2f6e2f725dac6832bde0c925c5c90511aa2edc5da8bbd09b22e2a76ecef920ed3b6637c98da9d4f11942614e919d4e05ec7484ecd9522426a764cdd5152230d43958e9a9d8b25acc1b4e5d99764c2c62484471cb93afe06a80db1d293af6197901e99f71bec67d4eb19eb605ec80d4eafb0ca3a62756c393073a4f1274cce99120a2cbc5648b329d4b0b8c01844d987661362751c09106ea05c274fc63d1d372f7c8484e998c7a45e274bd0731fde0cbc8344e8f804636e2630d2e718c13a3639591589d171cac7b64c9f8282052c803452da376130cc6d852d08ca513250dd0851d6e41b481e8c9f14352a5e0708a969d031c0413d4e7ba062400439590229cef1cac8a54e718d96588a737c337065e4432736d0171ffa0cac8034c1786aa0c6a55ecc171cda05d455e4e6d9e1a05cc77f4e6185ee443272cc3bf059d39461f187c928ce2e72727cb3b1c9713e45a54e438542490a5cecdd5159e05cc5ce8a0b0e5640c271fc223282138d671a903d1fde062483d4e3d9d823b743958ed29c6b38d471cd04f02fa3f7a71ac17727f534266848f9e8b7728242dd4d099f921cac7e04cc5959e331468481770e5644f2718c013061e1f32711d17922021cac8c34c9ba06a326c0ba81731df535968808f9f0a8643e2497c011125e359248fccb102e6247c7558a1b2035388600c85e29acb3c4c0bd8fde925f05d4497404381d6010a60bcfe91e42061c81b4a0b982e4112430cd6510c2282c9a24e07810e5bfc355802105ce25aa6fec6a1010d3756906906c9ba3416c0b990289b97049cb78802524023562699c7211926469406386cf005252e4ae48d329b6f469406386cf0052576a684cd09209a05cc80a4dafa0a605fc7ea447d898600a423e97569b331c1c3858b4691db47fc476831e9b23254466a4d8f8d9a1b6425c4d8b83663c647e74d598d9a1b642604a55863a295418c4ca188ca3562640cdfb06392a16640930b150a328254ec0471539362623283ee9ad302146b44d8380e201b42dc4d8180fe01ec2dc4d7588da1abc6b4c0810b7135964308fd89abf5e6c25e4cd582ce0d6a4a8c0852b391cde66a87370dca25443f242ff84520bfa6aecb0d16de0e245904d5797022c9c1c48b129aab2bbc2808af69a671c84ae296049a1305dc0be8fdc9a0711dcbef4cfd829e48b267dc02703c509f636686db04f933e636686db04f533de367946a99eb1b2cca54c058d161a1c67e4bdb97b63012679c15b2b7518f631e850109fa2cb2676d69325f933ae22f844098d71c0425f4c6398c613e46354ce7a006441c19b90cc99c71b3cc534c898d0e1a2c6444cdd904e5cea3d7c6e50dd21eba66acd6930963592669c7710f7532569d9846d192932c601b803b006a3a6a62dd7212ada316a5f9cbf319612a760258a9c980b30147b881451f013316662817702e63ffa662d04302fa3f325c8d92509fa2e4265bc43f2c092fce0708bf299632fcc07280dd1d6532a601b8039006a3a62651d08f03163fa2649c4eb08be324a650c4491ebd2fa65f48f20993f084c103906298cb18dc9974b97972e3192022c0470089326e785817b1fa532667ed81831de1325e0dd8030992b1abc353822531c1324e39084ef09d611fc21f4c8181c6115c9854c65a0aa05fc7eb4c498076038c6244c43808e310a630c7232799317e0b9817d02fe412a421c0e110852f6e0a48bda98bb5c8401781b52e79316e31c87609893113c9854b9585ee2e52247c0ff092e123a621c04b00923fea022c049008a3bd2282c505258530ee61d8ff105f6400a61dc2f705f23fca61cc7572db530dea7e9044986b41b4613cf3b02f6400260bd06d02e64002551cca91ea641ec0bd90168c7f2a8c31f4c158da208fc11b94b49823052c0a69110981700dcb4f4a71842e29c239bc73716d9302677381831f6d301e7f3906f065e41925ebc0e317ad30160a5814902823f82519ca331d6124667938eb70116246217fc04d05fd300e0c38ee297fb2ff48be844d22d12ff622b844922dd2fce5f980db01c63afa5f9ceb101be41aa39ac7351e2e034c7584bed97da2fcc06f80d91d192fce75980d31e412fb606d80e301aa3a425c3c1b3170d2fa67f48195211d) (ReplayFast.packedGroup 6 0x20243ab80031516276a011c0a10006006c4ed861900460244ba7873502e211ecbad40238006509c6ba970513b618642fc939905de008a050c003003603bcaaf80b313b60254066402382ca20aa001c83f27421b5436b86cb0036492c15a94af079203bc0b281ad0c3216bc25c8003004621a44af986b00521a94c1b4023aae60894011827e800720fc0b2801b01de06b492582b527421b5430c94af0f3e0f3436584b9284e1eb4001848919d64e64b5d80a0907f006c9d086d501de0594aaf81ad019b18642e340a1953a16bc2fc8d090f9a2ff464f80a10efa033420a82031d1d20b647d95e72a9d20ae00d9557284e33ac6848e23014220ac2a185b908ca459c39590f8905734240508acf02022ee4415872b04264462415c037153a2ff464f80a1019a140cad1480591f6232c07180d91e4d0ad6234861d2b29033647d88cb01b2039479d4035856a03cc312401ba8ce00d4066801b0e8b176c2d94735877a0e4ca2e46898e9a202201ac0cd2732006c2d987450e6a509c312850b19d62a74680813f14de17e46ba80351d9a3bdc3878689042e3afc985474582ca5c1475385b88e6b18942859382806b00dc01a8e9c819b519c06646898d2a1a245bd40cd8036033490387570e6a04e48d74735a84e006c9cc80cd240e1d543908c931b0236da241c2b51a650bbe3909705192603a406380290906576a066c01b019a0bbc2d985f90a2e144ca138ceb1aea2fb405088fb153a2a8c766870f07962af477b8217132a2a12398c6251d3d0bbe066816501ea0bbc30c81ac85df03341e785ba819b509c9cc801b0b6636046ba80cd05de1cc409c8ec88e633404c5f862485df4e6400d8d81019a16cc2fc94271aea35a46c18ceb02ca5c1430c808708ca0bba387cfef2132065479346559e76440c0cc90f68b772024405875711bd145e234985c8a27390c9cb924287e32ab457042ff94e6469217ec4690b750bbe7118d091c7a028448288fb0002336466b868722cd06de06e80df21f9069e0688808827311a430b85ba820703b428c40d190161d64a7b401b81a20d5400d40a1a04645ec0ca8f6280374e8436580d10026040c3f7879f295e1b5436b924b284e47e467583a5063a0c643e6875f036e0b84112867f08da1aac0ee864f05de0fdc3d7813907c60ae403b82ff1cb201ac01880a102d60b4438788050e8a0dbc447885f121e244c00d88910e62253427c8b3082734e843cf80d100261f34081846d063a1d7c36a8a8b0469040e3cf93a10da60344925813905de0d541f8831f0ebe4ddc3cf93a10da6034492594af002633cc09c82ef23f2509c1aa83f1063e0b7c10082e10ebe040c5ed83c70aba006424482e919d61eb48f1979b14da03345f9813302e202240d38c351dee2fa47488d771055069e5f98c4319522f6c77b82fd069e22149618449034d0fc618483f10a2d04e6a5783c70271123e37286e716750bf610782092139069e75e90e08273034400982e927421b4ca13924b19d652bc8fc879f0f5a00641aa855d07921f34a33846d17b604e49e0957130820bf40b89865003a144c2fc85b1034e205c07d808704063bdc1af8a32834f17e417e8bdb05d230d477b8213069e220c42081a7091e3c8a289c5e3176d04e63cf80d100260d543e6846d274252bca3383c900321b54a13924b19d647e43d681390bf2000c2e385cb102e1d7ca14831f245e310c4978a0b019a247c5cb8ca328f904e62f18b8a81a3492c09c94af07960f1c9d080d105de119436a86d70d9647e43cf85130ca212a4bf097a30a2e1df4b3697710ca9144e9258139295e0f2c1e383bd2742034417786d50dae47e43cf95910bb654d453f91e3059e59b428b8029005e61046cd4139a4964e8406882ef08ca040c09c83e302ce16d4a5783bd0e6a144c2ed95908e6b11940b385b506ae5bfcb7d81712cc504e692593a101a20bbc09c8103295e0f141de801927421b5c36591f924961e7c1d182790a2e00a4c2080cf125d145ec1b957311110bbe36a86cb1ce212f430b82ee85fb2a5c39a42efa3c65e6a09cc79f02b604e40168111021e3b12081c6d50d96040c8f18a251abd040e30c861d2b210346a13924b19d652bc1d291f90f3e1eb441696e101a2332c54e82fd102e0f3c00c83bd078e0f2c8fe85171dee2f6c5f685e30bf2246477c81a7107e20c44d982ef05ee4c9c4d8836115d6040c58849b3834e20fc4188841196226cc5488a8118123b941048c4895230bdc99389b118c62bac081c10310fd246677b8f1b1d423ad45f482f7160a124c603451788ca50a4c7198650efa319217ed4af01a24e8436a86cb24961e7c9ba83cf07965f84c3285c30ea21f3417e86251d310346a57882d2dc2509c9258ceb274247e43cf87ad0a2e0ef49e080d1102e24642fc85af0b62000c07d86d30b7e28cc54887c706ae55c46bc4a91984e03ec5f98a9d00321b5c3658bdb07c63bdc1d18213049209e49178a9126da2a1442182871ec52a461128e06946737543e481e11d2d246671080d0902f185c28a40d1a95e20b4b709427249633ac8fc83bd0a2e4e8436a86d70d961e7c068448f9d423ad42478f1f092e150c66f85f3199d123e8409089091e3fb2068d7e130ca4f0400c85c30a5e1d440b88027003a022448c87c917b60f8c1d1824904f208945db85f91b72034477b88171e46))) (q (ReplayFast.packedGroup 6 0x24447040ab8b5a02ac9be84cf0156108428b85ad08460f2432a44238846063c99c8ace8fc70f4c3e644cf9cf602ac2108517099e1cc60ca8f3a899f0654211ce8b1ec510862d68d70815716b43d185ab06e21cc42b787e31c421c3c6ea8ab3091212a405590831d6e426c84c908d210a3c9c267842319b902ae6ea801504062014262908313123adc7c4909b20da423484280dd08461084413814b20e602ac11197088843012c21047e386e21cc43d187e313664d6c2f147e38b560dc44448ab30e6215bc3d1870f0aa2122425784a9173a21043f180052206060c0c28f3b157a43da3f1d189030606147b68abd229500163f18004908326cc50d4005842a03840258cb12b02206440d8841104e22a444f88a31d9e4594a4d80a70bda00125ced16d030606147b09139157b201407684e305fd228e1f395890849222639885ad267211f2398c3710f46028444487311ba9222605087a306e22e2c398ce2104fe12bc40284e3012e13744e683770b021d44c79470f9c62549a1b8c371114638acbec8cbb07f2363c6c992c92362557c74c437186e22224398846d2e5509fe13f870e8e6322241b88abd2dea5e640ad91b12022489c9d48730972f03bc6ff48fba12e23ec7b44b8f969a17bc5a14b87832a065c7a9427f84fe5472482d0c105f23f1a444c3712dea24146ff88890ad64044aaf85c491132af44448905957a388c1b88b8702b6145c2de8465120a4a746ea4905898617fc5b6839912092e2e28b817f1cf52e1e55e83712dea37fc7118dd50d0a182c811817317be2b3c04b91b101912af61b891b12f3d24164828ce0923f149c8dd437186e2247c3e188de86e30dc448f87c907c200642d684bb035a03a449ed1452056064c7b4491f9146388c1b880190f4612ec1f08dd50a4e1f1c1aa89b30ec233141ba8abc88fb375456781790a2d0dc6c9583c90032228c3d185ab0a4e46c44268b870f86570c9b283712d7a247c49e847d1d5d247e8dd892f2b6e247a5c3c3c5074a006445187a30b560e1471187cd1a1236843b1877d31e20dccb5e84150b72150c5a88b590bde2a7255ed57127892ab63b2926a953b1c246924033878e00ca375c6eb1745168e37485a2952f1b94c004a918eae2132545d5311859076635281d88a53013470f447f88fe14a2542c53d256921ae024886a808311a402049198ed234da356c76b0d5914b638395f888fb14b423e8918950343dc8228191220529be76d8257218129b61b983e0946741a47fe817b1e65289658e8b210ba22ca24e9ce77227926ce3e388de927b1d84ab88ea2923f17246c48e98923355c4a63817091f7060c8c248df8b5a4e9a451d1b1202214520f8c1f1055d2246572815915a92186a14971b0b0120fe23480f70a3916ce7e385b3222d20ae5b68bcb2f012016076979a8fab1b6436984ee8e8b117c21e45b9a2ce3a3487c45b385f243022bec0df2921145e8bd958b2205144eaf28640896f3efc4e84035980a00d2259d26124ce2f42253c6370c6a1b6436995da890744ec8a390f4886b5c2c9ed96de85fb1b2c36882ae81f703ec5d041bdadfa0b9c0de827685df08840d942b5844259e4b748c5c812712cc049920083b3076449e42a780a65b9c21a8c96852f1c243cb826fab9e1cca0d9ca5503cd058601381b912bd008e8e4943706fd000e00181610046492c39085b9090252e209cc1391ba205e40bf8fd8827340e47f5818b21290286050903d1fde062c84c410381da4f7a050cbbd02e605e481740359cae33fa011c0032cfa00d401197010141008e0118035806a000c0b0978d284e35d408197012cfa2e72081c03500060584a138d752f1a38ac2d986192f5221343ab85c481fb11b4b3886a6819b11a40814035a7421b4c3cf884d0005006e1aa83e2802303dc30e979a8007519c00880cd0e8a509c00d8011019a12c401a84b7094e0a5cb5d8c9319d612d424485cd000652bc1e383cb077a2f6c77b81b3125e5de4180826901fa15f47668217153a3a6c3878edd1d6204e44e9860510624c9c7e341b381e211b43e1822926aa3964134865a82732a7474d8bfd10090336008801b284e0334925813919264e64b5d40cd803600d4078955f00060286289892e8023000c066826f107e509c1378489003600d40018ceb0a260a9c25684a5002203c4050401190c22e1c0d98011193636bc4518c98854f000c06687d484df033400d803501e2000c15392070e420ad43aa826f0c490ad69038755284e0bf49cc8482852f4e5c14b9598854f145c3ea427f830605fc78240358006006c13f803505de509c15a95572f16039cb5d92072e0e0a9c3aa95ad2abe35d45ce42b5a84e35d4764403584fe224446f882b11be481c3aa8721112211a400d827f000600d4a1395b70569237e4488469003609fc0018035284e33acaab85192f362a7461a8d75095a17e4766870f1d621f8c10a803b0e1e038455e930a912309fc00187d4911356dc764483f8faa20ae28585b28fab18942d942ef896204e2050c0a10e6a5d3215ac7d5016509fe925801b0f3e555c9d086d3295e000c06682b504fe3b243e1957106020de42df9364856b12c440b427fa496006caab8003125d03369d086d5003652bc1de85c701430244bad81708007000c011c3cf295e276c1e788090eae202c36a8a8a8007008c1e6880b0daa) (q (ReplayFast.packedGroup 6 0x41ea0eac17702e6404a02ed14902fa40ba01ecdd90bfa2b3c2fe888b007a36b48c2803d0bfa0c1402e947f05ba05bc0b697e108f6379c01885c31b421c441bd8757038255ac0e881d5074a0d84ab1808300f6105490093df098639c428e84f316de5cf45b4867f2fca23f48c988f886c30b7453b405d860a00f42fe847b0b865a545cb8da114e2148469d870124361c145ae8b510f2a04c402e853d1ef10c162fe991882730eec16293c907b209d467b8cf50ef631ea01ec5fd007a04e4c458a40827300f42fe8139060a44b209cc5fd007a357418281392cfa58b4707831c860b5d2c2e3403d82d617f401e884307320c1452084810b861d7c29791b92cfa2af40b880971db90c162fe816b007a29bc55e912d1452368201ed7e10bfa1a143d6884305d20d544158361007a290424085c30ebe14bcae989f7237205c46819563012e282418287c486c310c49dd81dd29d61a6c3518dfb30c609d400b8c6b0cae194201ed7e106c211ec380803d18d50d86c8c90951dae444c06d836116de2d445b48c1d1665210e2fe884311172dc42fa8b5c908717f40b58d5d2d2a222c89691290a7a3ea2239c21310850e665c38b6d2f020e646968cb308e62f1a5cbd12d22525a547d4853d16a12e1e5b69781073217d46914a41948235142f98d1a959f00643424a938d162a4a55ecb6f2eb22b7a53bd1b90d0920ae1808113020e46e44154a7196de2c341c68ade94532c845148b6e94df34b46598bc70716222a514c76f07622a721c3ca29070e0e349894a29990a31441c58b9e870f2f4c1c38cc2911734b4659888b1a5d106620c8417010a5b42513c58516c5285e50b8b569437165450bc58f169d024e07980932f1d27f643e831c831340ec0c48fec93670ebc944498f96522c541c38ae693130ea41d98aec93030eac56a48e18dca1ba457347198e322b7246fcb85142e2ba2454c47b09021452451ca2711f11e1e40895c70f0e2e6c4b78ba887371c1c1cd489f85763092430c15314e120fe3b7876d0ee231ca402c3b117851fb63cb94bc8fd7525c3ac91b88fc74eb456d4609959218223c3c38b071a313239bc38b11211c3e1c5838d1605199e594931517010ac636882b08cb71f6c4fe460d8a02173c3f6460b8b9e16544c745ff8bfe18322fec5fd0c15195611c80308c17425c8bf8603230918262e98b2e8bff58248498607212117f62fe90990c1246022fec5fb0bfe424a294cb830a3f2d6c0d88b2a89ef17bc1d896032356516a23ec0ed0a3911de78282871ff9108665d8453088e39921f8c76b0ed231da1b8c8932eb90b0e026805309d5099e34d8a6283cb2d6c5748b17167a1a645bc40fd804e668a002c00501fa18cc31a83d117e2099a07ec2c303ca03f400283a100320fc48d887eb0e4a120414c85748587079407e800507aa00641b882c30d090dc60f280192dea00141d083f10fd60dc49af829880870134021428f865a3e920f2c1e5322e00140f280fd06e20f441e3828f08ee466cbbb8097058e1c9414c84e90df215b470d847d0b5a1e1a1f8cb9300ee16f21b8c005078e0f5450c41e5800a07949d598f0861305dc8a442c3adb20b0c84885ff22f50b0e2fe860b2131079600283c707aa2a8c0ad933931e103f607e800508d219441ea91b12b36194423b84af04fe138cbb340fdab0a0014234919b0ca102ae0c78f1c800b02ac00291c301fa38ac2348371156618cc31a863900320e7c0f28e892ff20fc2002c37101561d5407e8e2b08d20b0c6a786330c6a1d3c2e683850b0663c40028e8906121cdc3f18dee861337340bf8e86800b38ac2348ab32d0a1b4c36c85511b7614a4ae284f3091220fc7148e891bde36cc733814900090b0e38796b284cf33b472640fd81565a143a786cd0c6a03f43d6881f08da5f640f086330da6604468a808718fe1d5436d875d0032099cb80822b256226041d18dff049209e41f0859900c20f0c1408e291c6e5fac161426781565a143a786cd0c6a147c07e4251a6a20a141448f3281570dc413380ab02ca5e6432d87a30f8600641e485e310121084293847b2b9655c4a638dff28c237d423e9841004e094418493a717de5c9c15686550cce13dc53787e9832e06647824667a02e2e1c8a442518e020944ab994648cb702ac13381650a3e5e62325c64b0cb606240c68f048cb73c4c0c98fde8c973d4c80b8187209d099e1b880ab100a227c325846d2dea5e64c3a955f062e4824ba6808102b61be432d82670d5e1d343a88d972b59192e1b88805015611b4bcc98750102056c35787a90c96178c43087e88c97227c05588052f32059c1f0837308da020435787a902b661d437c852708f65e742c0979f0cce12f432598f281930324497489f81562014bcc815b01411fa629387e90fd60e84184865a91132d345a48159163506ee0dd88d6908336acc3c480581561f0c46f827f0f4602ac3e180a1012e11f2184d5cb0612504228fc01931e1133e00a827e88fb55c40b883752b95108e027827e81570dc4211846901565bd42de815b02ce5e7cb96827f08d2147c25784e305fe0f82211c3710846133c0ad85710bc61fa453b4423899e20145cb80ab2dea108c23e4805899e15c40558a2902b663ecad786752562145cb7a8dff1baa1a142f786052f2245f2267c0ab0a2e39ecb7a8dff02fe3752211c10d2e9a) (ReplayFast.packedGroup 6 0x18cc2cc426d997618cc31a93551d0a3a241368db2861b32ec01d808f04f30524985406180c23762136c5431cc5018600580612e0235b207dc5a700090186030800b01f6185c3aa874f0f9a002c00286330c6a29fcbd640fb80c21d543a787cd00c22fc400586330c6a5eb407d800514fd03ee00597d91a2a207c6b6846d0b4e129c2ed85dd1a6e557c07d41c3808637bc74381831b3901860058d6d00c20f44bb987c9061a047636d86cd04f232ec1fc86331a4901866b6800b0f920c3465d83f90db218cc36686350c7218dc08e800500c257240e18b731ace38acc10891504da5df425e8bbb1ce5070e65d93291c05047600587c9061a059c65d83f90eaa18cc31a86370e9e169c2d795c9094e38ac021882d17c62d12030c7c9061a32ec1fc863317c62da2005d86710362094c2d800a80b709f465d86331a9d002e005805b2b2e018436d875d07021b343a787ef104a5a6c13e8cbb07f21b6436684bd16662af471d4061ab2e32ec1fc86d90d9a016c25e8d77104a5a6c0058633061e27e45868b3316d226b40308d2f1bf2070c08e405b904a002cacb92c90eaa1d3c3e5867f2d361b6c3ae86330c6a17342128b6f16d22dac3b68707190e0e0402d86db0d9a09dc6a2430d99760fe43aa875b0c661d3c111830d18b5209640d882497ab32ec319991f16a12a5665d83f90d9a18e411194b4904b565c0058cbb07f25a1c5a8400bb0ce002c40dc7550c6618d43a787cb152a4f422ccc9b5134610044c9400b8e9e1d5400587ce823b32ec01d881b261620946f18dcf2e6635ea005cd390bf2002c9b086330c6a2f542cc811d27a12f563d685f919762f5473f4d2f9b8634ba6bbccbb089e1144734400b997639fc22887ad197639fc7398db3001636326bac7550e9e1f3c1e28da31c822624729411d951e11143d68cbb07f239fcb438e671b6604746e64d5f86aa549a6a7cdd71bbe35ec3948dea9a8b2af47234d3986aa39e2212c6cd0e9e470c212830f0fdd34ce3a787550f9e1f2c3ad8d330aed03ee30b86190db61d7431986cd0c6a5f6435593a9045603ec1d14d378db218e431b816f1be134ce547989a9a5f37940a38db49a5b0f341bd4d23803e348a692cbe32ff22b82691c06d0249348633586a684af3b2c859825721ed28a6a8c864a93c339b41968cd68d6f08ec35b418d945227820bbc18d030205dc78940b9aa3602e4c1d8bc507c1346e07a82ce9a0733d413a8cf724ae078a21ec0830879340686f8e6f202d33fe1e7864a99f7020c042835a99f318d4240951499e700140014ceba43a10f2673c0ef21b533866f982750c7e031c67d91a482c305840fc44ed99ea33dc2764cdf8f1658443db4ccf999e45d2654c7a3195133761058a7890a3327c4284cd9806e00ec7dc494ba3ca5a54a93812b0106252a66bc33721a90cae1958ce720120cbc86b4a139d7e284c75b4ccf8e56460a666c25121ee432c1458f3a998b39bc86f4ca98b7e15ea195cce7065a0cac7fc4425825604a403d972888070f9c22384030849252e29385790af61ea44a541d58db2075221ac4c3307210d4c27456d8e9a1d442bd45698ada15a2651c7b1319127de6548ca322e6114c8a949bd93ee19bc4de4ca988aa32a2659c14b029e3e12654c44f08ae4572651c45108b2455a64dc4550a124bd464245ad8b5a16ac0434a398d3628e234fc69f1bf932663b89990816f557c62180b6992f01bc036835a93b327647c582f51f4105860da816098fb470c63e4c9388aa101a642c4550b4131fe228886b81ae21aa63ec23b0dfe33d467b86de8b6b059c2da46ef88ba5dba130c1c50dde098263bc7991af931d6b4a81290a5e46ea639d405283928563b58a14979b1e2c3b289a6913f227c5e64c6b8efa1a8c9f247d18efa1a8c53184650fa1144e371851297bb1a1c5ee4c658e161a1cb764c63aee21f4a626c2b90cfe623a5dfd5292a1653fc5df4c498e3e62c2159c71f0565310e16692e4985b037c46546a1ae4613aa217c71d085e1a7cc5841f38f421a840f996e6984f07d43509830984b1d943d94c1d873a36fc00d4c099b721f2a603c39d11393016a59927097fb1e2cc844bf3815e31aa5f6c1dd2c2d2fa600994a527fa006c2d88dbe97bf6064c28485785a6215a5eed97d3032168a193d893064e154a5edd8190e592f4e38e9830978f53345b44bc38eb21f3a5ded12b201a15648984bb98ee60fd25dbc7a10e3e219e3738866974701dc1f045678ace611a524c68714912e8633f86a8973f1e843be960a973b1e7416b89329737662457049b3a35626ca5cbc7c107c12e1e449895b1b09091612282e3037d2a7e8b58b2085130a2414590c694ef004c18e87590f9904ce09985c494e31d443ab87cc94df274c87b41d58d9e1b5423d9844831306240ea907894830c1481981971f95022e04592a49453082410990ca94273afc0698f2693ef1184b6981e0911732ec1fc8a12861733e418582749087088c0ef477b8ef616542c28c7c8ef731c42c78c7486c30d84421463f8ef608dc54f43618c7e0d82421c63f21250c26184909887df118c1f7418983aa0622415c4e92f1213aa35fc2a10785167e4e680290b3d195e1038aaa87b30f640bb8d3887b3412c0c08f1083ab075471c439981f21afa1b0d0990c02424208dc14d02350c160c581911fc9063681e8f27031a)))) (q (q (ReplayFast.packedGroup 6 0x2c5394a518016294212ec00b04b90c4e0058312840b002c10242478016091a5e5c00b22e1098e00582629787002cc914a9180162a42426c00b10992efe00595ca9777002c9d34bb580164ed25c8c00b3119027e005809e954f002c90a4aa1801663ba54cc00b2b69203e005880e952b002c55044dd8016137214cc00b05312a3e0059570854b002c152430780160c1a541c00b244129fe00595b894cb002cadb4a5f8016570252cc00b2b79290600594d29467002c9b24a0f8016489236fc00b0dbd1d86005876093f301ec076813b04fd277e3729408807f5ab440d8351007d26b63e9839128fe52941f18bb52ee1267e08e8b7c92e31e34632494d96b624568438b5691eb52dc58a48e78c5a530c619405f868e017a445c11d248a2532439cbf5183206c4609485183da28ca420c7650ede34f2412c471146a13e445988bd09a91f560ac8b38890b1b945df94a30fa902de1c980b7254500a6014802f090a366a40fc48130f1206e1c88aa48e930edcbbd424f8e92093a34ccb45160e1a6456c47ef967e2c2456d949f10c652223eacae5071a2c4a387c70f15aa0e24569475d963e0e24585475baa165384a7f8ce48eab52ccb2d474fa52e2a8a193c765327e255448087d70e0e1a1c1938ac08e974a0c4a4412987562c9a064d6ad025604a4b4a807b004a14bc8d680c88e531c1ccbc46db812e56c236cc849164d0fbe1f78c9d1a3a2d62369c84933422c9209cd1932bf502de1dd947f072602dc09c46cd890262d2182cd85129e464cbbd4015802a24ba0c4c189060a290462f8fd08d4349a4c3f463998da0d1c68f43d9b27e05de3b7876516ad02ae0bb83d90c7202ac819463982f2060c78443d987b241e231bcb83170a2d9c59e8d4716b512f6b2484bc8c6b17dc2fa8b408c67002c2df94c68b6b64fc4fa876f161116ae1d48b2a89830ec459440cb8e1220040658961098220446c245998ea62f0a2aad65d12c2204406584c11a9a4e343b88b08898313045ac40cb965a2cc40658b3689831b9c4b28961122620443968d4d1c9512f667c86a089630e940bb44358a1610d2253c595141d128e161884088e7044c7564439a53e2962212c34510a10c160bc830488430b5c6a14139872604e2079c5ab01e50ffe2f4946e87e3054c65943ef8eca0fc219ac71f184d0c3e25183ee861b1c7c4734303843a23d2164c2dd1c390a9e2a883fe84fb15b421c42778f3a0cd2127c799049d09b63a8899e84ab0bf454142278eb20a9a0e1c781192905260a7847282871bcc3a5411d8be60952079c56d153103c61c98554811f2f2c5b6406189225b5a020c0ff2d9900ee5928ae307162df200ace431c69002e00593ed3106002e00a800b0076007cad3875d0c6601048dc93471b49010601d806d003e002c1e983551a4e2614093811c807700ec005804100b718747054041b0ce002c01d80f7008211a44f840418016058c01d80f713be4d8201dcdd90076002c30c804102ca1d543a787cd2fb206b2020c00b07ae16d201dc74f0eaa1f3c00583d70db2002c3aa874f0f96626c54786d309d24e8469980150db61d7431986cd0c6a0d541e68da31a4e0dec157962d04ee545c4c4897106062d7c5b08b1f154e2b7200ac7550e9e00ec00a87cc807735d42368dd901f6002c0b282c8802b0f4c005c0f317e2002c6af80610d9a1d3c005816701e632ec1fc87550db21d743198639002a0c84a96803b09820c3c020805b2fea2f5202dc0f304da002a01dc0f30c6618e4030875d002a0c84a9686352cfe1b343a7800b044e1f240b38cbb07f21d5436c803b2cce12f40208e1b00b500ee030874f0d9a1fbc01d85e280b718d46b389b88077002c079874f02ce1d542d781c2802b0184366800b01e6089c0b38cbb07f21b64aa6805b002a599c6c78469023a5a0a00ac0f32a9a018400587c9002a60ec0a1401581e65534030800b044e059c13e80f1007611a400a803f04fd00ee00580f3044e0184aa6827d01e21f246d182c51c0237bc210808f02ce386c7168cbb007617e42d78e5d007e052202dc0f3044e002c0b383450572018465d83f90eaa1b4c36c86db0eba1b3431a874f00b6599c21284a708d2368c020801507960dec15b830c894f03cc1138cbb07f21b6436696670da61b6c44582cf1b460f2cb6f82b6884b002c3e486cd00c203ccaa6874f0fde32ec1fc875d0c660f2ca718e4717c65b92186c98d2cea33244dc4143997618cc7238e891b1a1ca4701405b80c21b343a7800b0fde016c30b85e280b71094079954d00c21b343a7800b0fde1f246d183cb1c02129c02d85e3011e002c3e48cbb07f2395401d86350c6e17e42d395c91c5a3974186814328ce367a253c6d30db6544c15b8872884b03cc030954d04fa34646b6442188425aec3ea44219ce62e4408ece471b660bec70140f380c20f8c1aa800b02ce109465d83f9023a363c6ac80f300c21b343aa86db1a4e09dc6e5800b023a109465d83f91b1e356423484210b325652210c00b0f92368c70286350c6e17e42d395c91c5a10846f7830d1b65047603083e300c21b6c3668425094e12c413d800b0f9204722dac7c91c5516668d885b4884b3764212800b0eaa1d3c3e684a708d21b3403086db0c2e299413d811d952a0472253ce2b084b018452f800a829305240a18d9e84db16bc136430f9976) (q (ReplayFast.packedGroup 6 0x2bdc8d8979d0bbe2bec5778d550dce29ea387c01116022bb4aff870f118a2bf400c8aff07d264fa387c36915ee0cec1c280130b9a1fd4b2c8afe867700445808aed0e1e00445808aed2bfe0064b1d8afe83df2bfc00c870e80231d6c0f7937f15e20da457b84fd0bda4644c95942722f64f044458ca9002209fa0f7c75b15ea0da457b8aed2bfe2bcc19d862b0c5a2be40f78afa86d32bb43ed95ff06d22bd43f3942715f61e7416b862d15e623142918afd1262492c46c811d15e11f9e5768b0102b22bf41b48af5026225241e185f50762584caff8a9d07160e2480b8ad115d654646034369ac262bb43f38aeb071257fc1d4836918d22c021b4c7e715d65f04577961315da46441b48af28fcf52843adc8c515f91c3e0ac8afc8de755ac4db465587ae2a8a319c6f30fc116d63cb8b670f1e2e0a2aac3bd2e0d14ce11e8654890b1c3c4c744738eca5952184c30920b90c162ba84eb0e3a572205bc189007e0c142ed8d8128ce173423982b5016e51fc45b848488e7062401f83051b02519c15a86e51b0235a423988410b061734a3f83bb19aa0f741c287e712aa24045c18a15162d11ce0d394a927321cd466a82cf14d910ee10e981686630f7466583e2860b00fc0c483050c2e176c6c094670b9a028413f82b52752207c004816706620e141f182a107b90cc645b875a860b000c29442b591fe02820c4c03f0b4e000c061833103122d6c2c185cd193a0ad43b88c70856b1c2464e873b12f5062601f80c30b5e16c42ed85a70006185c1828b670b9a160c00183310ede0624a3387d70a461e744a48b3d162e04c416988e7150e2dfc5bc87a10efa267c34d982d283a0ad473d433186aa14ccb80881a860b1dbc2e68c9c83130eec6e3838307be2e5c1f087c70c65032e8a4907b02fe405a061c03f0196509c3d085b10b5e169c2e68189074a26246e383350e3e0c141f08db929aa1f240618675005210ea0c4c7dd03120cc461e987d183a2ba2198c79724c2258440885b5327e30743b787e2819700fc2d38003007e16c42d780cb1b8e169c2e683c31312062419883851139032e2ed80ca86631f740c48c3d0e12597443185b4860b1f744eb8a73074a06261828330819700fc2d885af0b4e185ca33802930ca57240658c1d03120e141f187c9171637520c4c5a70c2e000ca3387ed0aaa1204275881f09d229941e186cb0dae09ec5cb83e10f8e11cc0c447ed874a0f843e48dd5030a145a2aac7dd0b9a1fb4531867f06621c242aa47ed907e1b9419889ad0fd911ce2398bb4819700fc2d380030fba00fc53989d70b4e00a4ae486170786207c0654a7387be0f841aa83a293af0e1400d870e81970e9401f85a70c2e032c28b85cd1359032e1d2803f0b4e1f742e6867f13ae032c19849d78b9a0e944d6c635066110ce6d584330061267e3be869b0df666d22b3c67f07e9128616985670941240e3c8919c91cf1e7447348f598c60f8a04dc09b0dbd1f5633f86871205189e3ea8b1887df4e1c59a403f8bba0fbc01f862701424bac2ed91910e8e04ea466c8cd1635231657981b115d918de5b18b4f03622c7a0d3c3bd034d0fbe31383ef0bb618da1f7c627007e14342878169a5d65c1c9bf942727320ef49ef8029087e34aa064d907124500fe06486270b9a176c59d803f169611c45c28b5909ea05a45c28b810f1617dc17983b7118a02ec05f8aff077628620b4c4710bee1c54a4f896512c622e446188db17c213445bb841b0a9a50744cf8b64807f2e140b48b5917021da4179803f076e2c541f783472f3a615451f41698a1e14344f89763235a12040b4979d111663020b4cb850f2e1c245ac87d916ca4a5c2fa8523026257740b48dc911ea258201fc50f0a1a14cc01f947f11ff4f7c13f4029b08200a23f7d3d904fd1a665b18b3916ae30145a44569a52e09fa299c3911c2d12c65b38b4d13ae2dfa155d383055629ca198cb6716b6475459540c98bb6032431385cd066212c44a586e507b2253c8c989551202255c45c87d709ea15a43a48b3d16b62d3458b8b832eca285429f85331b6229322b4c52709ea58fc2b488b707b112c61ec894f2326149c27a87490ad214a43d48a948663032431385cd2942153422e98c10a4e23fc3a385190662617403e80ed0dca2eec99c81350ec61df42e5802b0fbe078c4a784b119c6464c0f287ef25321a6459648ffb182149cb1f888b235918de3a386369117043499c93d7260118de36d933904fd03262ed85f90b9a03241ec895712aa253c45c891311a224048c9874913962cf44e78b6716b618dc5c18589304e1a5c34a85252126052c63c930a8193189c2e680c90dca13d444585b5116f253c8c9874891170d541db87d30cfe2ec2064cb6716b6148c3b78b3d0dca1f5c3ce813111fe2d343a385f308e204ec8128dc911162c5c06482d31ef224cc45b8a8491170d54a5287d316fe19fc44548ff96b62d9c59e850d0a1e12044f89763235a4a5c0b489ad187a2cac1d488fe8f8b244c4ef46db81da4ea20b4c50d0a1e27c44d698410fa61664a4b94a52dde143c36d81690456198236dd8412ac6041c3e286db29d647741e18ba2935b1f4c4d6969502d23784536ca6d07c5245e3168233122d15a659e8b830a5a2dfa005c00b0ad1024e005809297c7002ccaf42ff80160bfa5eac00b2b7520be005882e94e7) (ReplayFast.packedGroup 6 0x440c30e90ff0c3644042fc830f07da26dc7cf818b0082411422c91050956137c04f8195139a3cea4dbc0c522050c3e881861d21fe186c88085f921f6112c0208f9f2f52186c18785c6818b06540c58f3b208a59946e280c5144101062ac853d008126b647a906c933f2244574498fad5a400247ac8f5200205fc88148ff8912124caa490f891eb440c0c181791e76411408693d7012e068453681708b2b302c2ca8cfc90b75ab47cf48319e76065488148218bb606b23c3c5591cbd198e386868717b665f22fec1ab0352021a2b4c5d5276d10f61d98c1a87ff2e145b28b4b0a9e2df208bc1171f7614fc7b242918a7a16720b4cf33065e3c1207cc8db07fd030e00a807b079e030c0b4856901f105a695891910e3617f207cc92f1a76172a03dc6d5274100ce0988902802b01ec34280c30cc601ec07c83c7006600540b48515079e0d8413f94672b0a46420b4d075170206c45ac40f98e4203e2061c3bf19964bac921407b879e198c4289427077a030c1488002802b0efc1e783c70796198c00a816924860ef421e827e802b00cc1e583c7077e0ef41e780150b9a01ec6c2894f23ae4cb40f742918f4e0a448c8401580f60052302c72117d646ba03dc3890fba355c0d88b08802b64ac03d801502d60cc43024015a5d6005203dd92b027a04ec012807b018e1e1a21ed6ad08720c74958919105c22fbc38d9339308210f207ccd2b01f215d23c3d0772fd2181682492971db917fe53f923c8bfb222c13f42918a4e0f3c42885a52b0a00a46b141698e424bac240833109de13cc07cc0f908ba05a2061d37f00062142019c66307960f1c1df83bd079e0e942fe801900660a4441085ff018619cc47a86288bff2e4c92592430ca217fc3028b89175a5d445d346058c0a0e1c95891910e36222c76e46058dca18141c68b990f0e2f9442d94f88c0b449c83b8605226120861df85fd00321e7c33183cb077a0f3c15c8821198623fc9bf8cbd00061f3c3e9877d0cfe20c465a48ff8bfa00641de83cf077e198c1488c011042330c5c992430ca25d44656482190a219ce2d38002852300cc2fe866307960efc1de83cf074a0b3416582911b722142148c2cb059a23fc2d687d30cfe4dfc33982b906c22fec65380bf0522208459248ff803217fe3cf82b900061f3c3e987630efa19fc47f867f057232d45fb8b510e1a49ac2e685ff240e19ca47fc003131e2fe465e8cb90e1a23fa4c7c5231062330c5fd8c510fae1284425d427164920c61ff88dd11b2244c40898571802331c3868a56806717f43cf86630796004ca4e87cd045200cc16685ad000500ce2fe949d0066528400140338bfa0f2c3cf80130f9a52741df80770cfe0f1c1de83cf05720e944258033115e2c94001801926fe20c499e8c0117f62fdc3b7870711ff17449354831921624444088815106230045fd985717ed20c60f6883090971e7c54148318e260a4447f822f017e2e9a2fec83107960f1c1df83bd079e0ae4a1391fd164a212c2fe4851807e188a425c79b0de607b45ff87650d0e1b94383926b0e5e173449386231202263a379d06921ce05e40c1904106623cca2fec2b90de6212c9bf86e50e0e000c1b085fd09ea27e42e68733056a249421c88110fbe27d43b28c5290970ae43799243109617b47b580bf00211bce5b686f317f5212e5fa8cab0de71b94425421b84361bca425cbdf32f920c61b483bd1651198e1df83bd079e013c026805129ca198c59288511401198e1e583c7077e0f3c1d2899f29ca0ae4331884b106228740d88a0c90972afc0d88a88906308cc16b879b03da1c4c47f885d10b621ec8d483432512014402688308cc70b5ca728051009a00643318ac314461e6c0f68713046623fc42e885b10f646a41a192891063212c0c38f148cc700441c4879f0f5a0b5c0268233135a1e6c66481ed0e2623fc42e885b10f6493c8d483430cc64a240a2867f042e0d3c3e68881002620c451b989902e6300a4d6d4e51371267e02783cf078e013476e498f8b0630924a4c3932fa923fe1ee83e3074a4cc232cc04f26ad0c1e4b5877d0cb20154c5783071c7d231e53f813c89d313cc46384e891cf13544618c3e91a705ac54548c58006527244ec01314a1218e3d18bbe908302fc1d988d28feb1d943c599048fcf0edc919949e8c4300fc310409ba876026c06746c9a8e61b2400c8271164e474c56a93b116465804bdd8b028d9300641b4835d0a521c2431b801906d20d7429485dd2c0215941ae83b1195e25848d4815910050da6a1386c906d2006417646c986d2006436487e703de47d43a691d315ca1fb60d88ada8fcf1b241b482d700320e9c3f38ae50742474ccd891f30ec62c4c6768b75267a522cb61890b05ea4de23f3c3a703da08cc38982d7328a627c343875b922221fc40a870f830e0a4a364c36900324e640f783a70d920e9c11882bb135629741c291f316e90da695d8b25257609c48e98ad500322c9c5ee833ba73207ba176cb7b03622d520f7c01116022bb419d82ed15a20e2c0f742ed86760e140088b0106d22bdc576870f15d60e2457f801915fa2bcc3f38af10eb62bd42f384a705da2bbc6188af88fcf0da419d8aed0e1e2bac1c48aff00322bf45798bc100222c043c5838515ee07acc0385cd0a8a2be23adc33b15da1c3c575838915fe2bcc00c8afd06d2))) (q (ReplayFast.packedGroup 6 0x371a394c01d1b811c8e00e8dbe8cb300746de451b803a36e225bc01d1b5911e600e8daa884700746d442c3803a11e215bc01d1b3500c600e8030810f0074043426f803a27c2038c7070d0e1ca4b26872c80df1d9c493406d879a5d8a035c84d0639014e384826e80a31b8cb87404f8a361fea026c3b12531007600e89c906d200640268395096d013600e89c9009a00644e0836913a2013c1d291f324da268c4da934113250136036806b035a0134211404f803a27240278369003212da027c04d009e2a8c00e89c900da01ac0d692d10d92186432c401d80da01ac026804f00a201bc038801d00a6013c15b897d077612dcbbf82c2856f01bc038801d009e0a041e182b705874acc4d442b7803a27443cb870900e201bc1d2880112c62404029804f2efe19644e085830eca28543db8d23130a0d1440d406f80de01c600e89d10bde17d42fb89af1352266c32c82c30c2e46c2037c01d13a20edc8a44051835a09fa00ec01d138253944dc87070fba0144026806f12fa0efc3498723055a0adc4bc82b9048221dc524406f803a2704a7289b90d0e01bc03886af00a207b4874401da9ca26e4035805100e200744d791f903de07b43a5898d0afe1c844cd851d09fa438a3a5d4e5137247e40f781ed003a01b40358051074e28ec86f8985018652740d68cf30035007600e898d0ce61e7c036806b00de01c48fc949703de28ecb41401da496266c3cf804d0e9602fc00e48ad87760f3cb328cf519ee13ba378c6f12bbe571a3feca9713e61ff224dc70b09351e6e3cd8a2c90b7149c3d1896a9063044c75281708fe31e2cb1485728fc341ec827817922911e1e4d58b7a89d3482c274477bb0c25142398c0131bf61d8211cc70104721b7a375c681177114ce118838b170e0d9a11ec013047a14cc5078c808c7f2f0451345ff8eee630a2ecc5c70b8a1b545f5459f8e1611c427c84d489cb17dc38a80bf11cd132e2f792cc819f13140678a4e895b1dec8bf43c5911e25943604339892630b2187c14f01c2291a178d073208e05e488b42918426085c39742518bfe15c4a3341db83b61f820efd1f90d0906de1c882dd182d049e33f85832b0d00860ab801fad5a04d4170831c803b06dc7a1801d1e960f4c1878f26803b01b4038806f00d6077cc35801d01661c040db8f4300a63d840288f33009e3c1400f8021070a094409389851dde0bec1788f2b268e33a44e48389131a325ca0e833713723d4c32f948b287d0946036807100de01ac0ef986b049206dc7a180511e66013c782801f05d20cdc7a983cd1a463bbc5158837125e2264563830083bf094479381b71e860144799804f1e0a01b400f802100de0a440938eef130a0c3c7a582fb1e56077c9a391f313920e244c695eb07960cdc7a9430f836e3d0c0278f05078a05f47a9429184a206dc7a1804f05220f145514291836e3d0c1aa804f1e0a3a540288f331e96270419b83391ea60f2c020825912f209d40e081dd149626d2128c1b71e8601441eb83cd00820ab4128897c836f01440278168813f09642a3404191ea41b40209001013e23d483680412002440c0ca8f3b032e43dc1e690ef2cca0aa419790ca814f06d4b93408d8f461f3c8ca893a8083055c7d790450082440c0c78d711e75018e13a8cf519ee18fa024c1052b4d01060468063244e012409f804102764002024c9ad009243fc0209001014e561482240a7814e023405ac16b244d0126020900110b6012404691010b060104800804f0bf21fc48828459016a1544b6793d9208902d6020962d200101260469101009254ec8228063935a01047d79000809326b487781b71d820234880853d0bf220e44749753220a20d442380412002055c0778063052211ac70481e10406089486590a100920be445696c92a5e18ec87c8249095a02d2148c0412002055c04691010bf220e447490fd08aa0a442a8813a80c743bc0db8ec10082400404691010a7a17e441c88e91136018c14885511c1a411404691010bf2440c2eb84892e160c3a0dbc08d220214f42fc883911d25d4c44d8835108e20a40db84cb00c6034c1488f3b0aa2167c881855721f5132e882846b011a440402090010bf223d4836815701ee38247d781e1044a411486590a10bae5ad42ec82f9115a125c12d86ea836f20e447488351052160c0469101008240042fc90fd0c52115424a8157052226942a88c36818b085c53c408d811a43fc30c89ac811b0104800804f0b0600fc0468551014f0104a8c9000811b0104800804f0b0600fc0ab9339008240040278583007e186c26580c5208a3b0404681b721fa160c2fc8f9f029a2a041e483cd21e643bc55c8835107220a447496b5014e321446a88ff26cd132e822910314ca0c3e0c78f3a818b263c020c9ad0082027e5d99044808320c402096651b8a207c5328dc509ca027c87c845b00820314baa971a818b027c87c80410bf2186488190ff0e62440cbd48f9f21fa2994b328dc51d8213140db80c509125c6c40f40c588aa15640a08037008e232c64d8349032e43bc1e690f6813f0fe4bd4809f25ee18646b2409faf523e7c0a0804121fa027c2fc80c51062299476081b70002440430c91030f0e43fa062c4c51b8a3cec2659102813f1224249830e808317e430e861b220643fc880809f21f2114402080c51f3d0c3eb8f8ec0813f) (q (ReplayFast.packedGroup 6 0x13e436c8b4d12ae243c3ae80030c422d04a138b470f324e64a8c81ef026228b48178557204d1d7627c86d909121d7424480110c791d7631e8b4d232213d46bf8faf0c411b6627c824b116e1b62125c4f91696092c3aac0191691092e27c824b16951c661b48b4c849713e42448b3f0c7a2f9c5a6878b0bba13d49f78b450496402a09cc139129d1b666a68b3e8cb32db42f58b488c9317d48a442f9959e2dba032c7072c390036023820f05f2151c5158065106a003473a46378a3600fc32c45378c6e14dc5b286e5036e2d9c0018b1f0c9207bca4e9933161519268fc8b668c7f14bc01841b7836e1a545ae8b0b163e19240f783af0c7e2d9436c8385003249b45b191f316622d3c9a08b5e8db31e5c4f4463f836e19240f78b1f0dca1d7452241b78c9207bc58f863f036e1c645b246498e122c7c324863f036e2d9437b8adc8c932c2c3248b63163e00645358b648c93396c1dd947f0c922b741c989ae8c9351fc585864916ca22dc8d346498d2a1b245ae45138ed61a2c0e285128a6f0da432441b78fee0e740db8b630b6a396ca3f82dd0d0607bc5af92910dc62a4a0dbc1b716be2fb42188cc116c219fc35481ee836f00645b28355073a004c3b6853728fe06dc55281ef03825b0c34a8b6116ba1e8452f89a88a6f00645b2876d0c561e5c372839d0fb22c7c42483ab05ae2d3c4b2896333224c8449985370c8e0704102423dabda08f234ac6d916621a542f7801916c6129c5a746d98d2a1d244b189010bf200645b182ff2bfa2854585469596ca1b943a489611022571c5a7464996ce18fe72d801916c505462e98bcd0a021b9c38488f11246253c30786130e661cb49fa845902a2038410a95008c63186c01f45d780322c4a2d4c0190a510ce6227833880df1a2c037960686e365941d8837089f713f43c985eb2add11be0b788fe886f02b443b43fd936626b21a5ce7d09350bfe342863f142d09e66448b12828703b417f40cd8b9a4bb2038c77d0f424ff44579325305a50741ab971b18b90056339949c8023004494a97c100e2050c00a85a70b062e0c4e589cf170a2cf437298d71a9a55f44ab8b7f1172244c3d4979d109a2d3427c8a3530fe27b4238849d07fa19fc34b82b901ba027604e86170c3a033447d409d8bf2388c7e0861904f24242038c34b0f16050cbe0809d091e10dc4a3893f121e244c8c9965b31a22d2c0f7979d09021c940388b7c886f123c4e189c70f1600543b485830bf21edc3d986870d2a2df4bce8b4b1c9e17dc029830f179d027600897c10b4e050c1a5878b002a1da42d485a50b061b9404e91b12336173430c87df12aa253c48091930f6e63441a281ef0e9629b204ec78b013a250449f881123263534b2d8b2c813b1e2c3b487b30d0e02745a38755166d02763b4878b0f6619fc29387a9152a11bc0f7874b0776504c38f95b3070610dc04e816d006111be3c598d112c220441ec8a150c610d2ebe085a702862e0468288a50029050e00883950bba1fcc367923880230044a1385a70a521c243cb8143002a160c2ee8d5327de1594448834b08de308480597c110e911be59187bf33510d2e59386493351050e2d38011284e14a40a185a72f82189a0a1c5a700225e740a1834b119a2d221a5c011284e169c29480151a9a253c8c985a70db2070e3c5965a8287169c00894270ccd0046be085a702862c9c3ed8b7b0e0e18b400a8b390dce00440e185cd27de15945ba8ced15ca149c2e18d4b046211bc41141c3802a169cb008b130eee4f842ee8b4927de11c427c8b7519da0fd2008c5a716721b9c59387db0c5a00545c08d050ede070c5c187a710124dfc8fa8011074a663c5a441c382522f620a1c0150b4e050c0d887690b0609c45948b250f1a1a1c8e985e115aa2c643d986e92016251c591890f1226070cc3f85a31b122c6c0f7872500e1050e00a858302862c94abe97c10681050e0d880158b4e160c2fc89a1133a2d5c0a18b5b0f4e0da490391f525262d640088b3f1012509c58e80150fae1d94372823316aa0104c29891d0cc655f415f82bd0696175c27d889b00d1050e2d38b570f16160c1db89c916b21d944e68adb10de1ecc3db83450e121fd434389c102860e145aa8b090bca1ea4035486f928224fc8d488112326469c4378bfd1612503458e49cd8b4e2d5c4e48b59076e160c3b2870918421fc466f8b530cfe10c41a38b0893930edc2d38b570b06273456d91d30f0227224e6c5830b4e2d5c1db89cd16123084b888b53270e2c724e6d7cb139330845a949c18ed61e2c6b049b98c3206224dbd8152dc214bc8d649b5877651fc4d7c2c509e2299403149ad8e2e35023a0c74108690d9e16b836690630b0c520401d803a20c2398c01d0e6108f600e823c90a3007442845fd803a17f2310c01d0c4110ce00e84328053007401440b7803a02da01fc01d007d062600e81888f0b00743c2469f803a1a7a2d6c01d0b5926ae00e8c08935300745f4403d803a00f24d2c01d190120be00e882e8cc3007433049a3803a38ba123c01d048d09b600e826c933700744ff4993803a33424c7c01d145d0b2600e82c8931b00745214383803a0e0a4c2c01d1c3125f600e8e1692f3007470a4243803a090a49dc01d1c2123fe00e8df091eb00746f448e7803a378243bc01d1bb91fee00e8dda8ecf00748c7474b803a) (ReplayFast.packedGroup 6 0x1c2c4b29193118605442688b5108361532127c24f0962027403885f7030211c400a8489060e0f145bb82f916fa2b2437543c58baa1dbc6148b730f26269a183c4890302178c28a80710fb21eb404e84710e160054373863b060e17546a683f51cd6255c4a789590cfe22e446189131236464c4099765093a1ccc126944507f21262183c489030212c404e80710bee0cd43d1870b002a1b9c17c8b7d159213ec3c992cd0cfe013c4b285831172149cbb283f9060d093e19a87a30b4e093c3be83c4896301c419a87a3013a00542fb84710e1613940f7871f10ce25948f7424f813a01c42fb83350f46060400a84890b4e52841278b770802252c3dc915b22aa3edc07b853d22c1093e24485d508a613e2038c3350f4601b40c0809d002a2e145ad84b116fe01c46148b7880e32e145ad85d509121df4038869b16e21bc42f6824f07f2106c9df44b1830201b45c28b5b0ede175400a809d066a1e8c23886eb16f212c45b885ed049e4dec20d85832c6d12c63be87a30b4e0f1699287cf0d461ca4428433580da060404e870b002a1b9c24484d9078a2e145ad8b670baa23cc5b8833503de02fc2cf8825118210049278b79096201c6457869b06aa01c219acb5b0ede17545b384d908e2144c46e852d09a222fc45a976517c20fe45bc877d0aae15243d08335305a22bc34d93fd06aa31722a4c54916cd155ea0e8549823a2dfa296c4710836107c5bf941d1892159c5bc451388e222e44618be109a22de420d841f283a2dfa27bc5d523090f1604e806d09b206042388015078a13940f78749013a11c4385801509ed0f161e28b6489ef25944b088c31226204426889df1a9a106c33f8c491a5113662fb85f316cd114e07b917a878b11c4938951f09ca25945be8bb703dd093e238870b0dce13443fe88bf117a19fc45a8811124628d424e89e30fca1ccc1fc8b7904b2298c574424b89b204c42f9841f049d01b60c0809d0e160054373848900da17342f19427078a092c2298b7d1a9a255c4898733284e4e6417681ef164a0aec39a8ae288a7092c00a809d030201b42e684890bc60f142298b810d0e1da438586e730fe5d244938b65249e24043d3852710a5114e00a806d0b9a092c04e852d0fae1b9c9cc81ef123a08bc1198ae50e6a2c9a1fac6e70d423532125c015013a060403685cd0912178c1e28471049619cc8fc94af0c3607bca8b962f293a0f341e483330fa602fc3b1877d0cfe3d141fa96e4878b1b9c5ac845316ae19cca5783a523f207bcb17949d163a27ec584406d8302005424484f716b201b428a82f9159245e2036c3c5030213dc0368b8089f31c2c373848922f21d1c541990d07f257c4bb2877d11761f2c496963889ef027400a848909ee17546a68957117228d41fc91790bb264ac3a380032ac6643227bc4f7078a2d5c036c673274252bc36a862300da170a27bc0150912145427b8a8d16a113de2ea917889332db45b48a6315bd0f1600a86e7078a4e64a1381ef0cc62d52229cb590a5a509c5aa43c5813a06041e2801508a614b4c9594270006643c5b04453b2562d94001990e878b1754c9594271e8e2d920c0c369000b001400c87dd013a1c2c00a83c517064adc17c865916ae173c2298b750c2a100445988b9104a464c47b88010302472a229c7dd05f22d5c2e784710e1612644b294ec878b001495b83c487f748e436443c5800a00643ee809d08e21c2c00a82f9078a15142e6849912ca36540aa8528878b1f7417c809d078a2d4c3058b78878b4e444f58b5b14ce248a002c005003202741b483850e162e0c1ca83a1164e66a457240058032005424483c50a2a0da41fd800522ea2f041ca83a1073e1f7417c8b5b163a2b6c27b8b08878b17741e243fb8fba0be450d9406878b0e1400c809d08e21c2c00a8369072a0e841cf93ef08a60f1456a8b030a262c8a1e2c4710e161b9c1fd870b0bee0ec4afb955317360f121fdc7db15d22c5c5bc82310c56208c1fd4453964e2b945898b8316ea1f6c1188aa9111e659207bc515102e18c204ec09d169603dc3aa424b8ce600fa07bc7ad049622241258b4d0f1603dc04e8b4b002a1b9c2298ad9091607bca3f8b07270e5eec5a2448b85761ccc491919331a1114e1258b4d013a2d2c00a84890dfe4e1c0788b45131257da125c09d06d22d2a07bc09d16961c2438c409d813a2d243b280f708a62d3207bc09d169200543739399284e07bc3318b46813b03dc5a6824b013a5284583877108a733bc59f409d813a175459f409d9682092c07b8b4d0e1226644ca80150dce122427c89df0e6619fc10a82b90916160c59f8d4d0ede148c6118955168a2344a24854907f2114c08c8a63013a0b0456c44f98f2a1c24b20892289172d0442895192c85097ea1e8b4484971f7424485e3091214545a185d301ee2d3400a85ef22ed03de24480f70a2a2d0c54687dd0bc503de07b94273182222c8c840f78f3e00542448b410006092ca1393a10d96122c30f862301ee097c28c8653168a15a459f448b8312186c8bd91750ab2155c81191692b9a00b4221424b968200542448515168617a48bd40158eba13e436c8b4d0496005458d94a90e6a2c1c8d38ad8802b13e436c8b4d273207bca138d99168e092c244863d14762c1c24580151691122e0f687d70dce1a1c560848b122d1d7627a84890c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ad445883cd221602a40a58068849f1194c1b896b0b79085e89890490322447a054d10b0412084c10b820f03be43648799133215e02a4891424d9f5e4122057c0af225d077e885820f03be42ba057c03f015d08d60c5913081c7038c07080d5224e43cc7a5970b2dbe1c04252826509ba0a6471341dfa2160824109821721b243cc899825d005a55ca0eccfab0072070488593330632083cb6a898328a506d626284c91b8a3d2a083c2e1063504162258451224a0fb489140a9820a02a41eb910a820b0884082810723d20a7414d864a8153263c8958153068a1144012802d036a0a7c1fc8221134a63f4b3c81e3049209a4131863b1d8e076489380a90912125c1cc861b225d02a620488a1104e02a48ec8f4a83b33b1c7d5864d092607648248643151d07662be9560837311a430e823482a30fb426f84ab2e4e19bc0dc84db0dbd0526114876681e318646ff40bd9e6a065487a409d828200dc023844b1ae5023e9eb83e2801f003c59080bd03de08cc026808f015e004c17c809d0842224c4ad814916da1d94078993e829302740078b21017a07bc119804d015e1084447890f011e1e9c00983550f9a19fca13933d16d503c62e69886817b077c026409d811e013446980ae811f013400180af293a1a12026c0af001e2c8456782f916e21c2402681ef013a0b5c1d588490f2e0c5437b896312ce0e1455e887b10760b140478b5d087217d4098819b033e0cfc0d080bb029230d2047cb710f2e02740078b210e122b3c4a286c505ae21244b182f90fae1b9411683ab062a2af4057896512260e148e38b690eda24cc2908961102250f42e6804d03de0b14047801310c646c43d182e1002a263459985c706023a0204ec04d03de2dc438480af001e2c8417c86f715be02746608b68813b2dc40078b2110922584408896312ca1e5c16b816b0e120be43eb862b0eda4cd4a1e893306ca17342908d0b155101365b88709015e003c59082f90dca0a0452283af009a2d74657896310f602f41b1808f186602745b540bd96e2003c54f404d801e2c845b8916b159e003c5908b7105f21b945228abd070a08cc057816b322600545a18b33009a1f9c48f896105721734a848bc6815f003c59080bd03de2c3416a82f90ee22b3c6ae86e5015e076a05ec1df05f22c343b8800f159e3574590963b16e102be00783a91641003e17c8b510ede1a140078c9d2c5e2dc2007c00f015e0054c9e8b32801f2d7434282f90fae2d443b78523001e2dc400191f90aba15fc0f78b0d0e360ecc2508b6a815f17348d88b5d001e18145b8400f801e2b7c34282f90fee57ec1db896512c2217c40891a7161a0e44a3f81ef314203c2007c00f0726538cb39875f05ca02bc2e68978815f0be405e8b71001e50e458687711939003e05e8b710f2e1c2417c83a524be25844088151161a27d49558685015e0be405e8b7102a22c341dd87090f2e0e9492f8961102227d411d8701001e07645b48b710e121e5c1d2925f12c20be43eb8b0d1a920eec0f78b43017e2044669838513ea17345a88c750a7220f425b41d98f4217349dc877d04ce507434d86d50ce20fb4b7485c7177e070e0b7801c815f0be405e8b7102a22c341dd81ef0e121e5c1d2925f12c22044669838513ea0b4c3b8896310f62594487823b0d0a1f5c5b581ed0d5254345168c33067a0d0cb52852108362d741a2812d0df607643d1892b0af61f4439185ad04f602bc9554151817a2dc43848797074a497c4b0881112ca244c99082f90dca1a0c1cb8b690eda50f40a881c316d65a94b878f770e5e190424882b903821ad459941c3b0b2004c34282f90f421c7cbee8a8f105e4aaa0a8c2f916e21c243cb83a524be2584408943d12ca243c34281ef2f6a03c65b587a10b9a0b74009868506aa575c0358a5f177e00f205ec3bd0d0a1e7c1c991f90afe4724b39945f03de1c8438d88d716864f044208b6a813b07bc948896311b61e5c3fb83b30f42004c2a885f5026202741e188c7202d02763d08a950a42158c038c583294900560c0806d017a2e140388b810f160274238870b002a1b9c2448b590c1661bc17c8b7701e22b9c179848b03de51fc1dd85f719060edc2298b650022252c8a140f18df62e140788666817b027423880150dce122405e8151049a070c4b289611226204416d89df1a9a19fc5a984310df62c24ae88b1d01e303c4127424d8f16596c4b28961122620446a6919715b60e343f18abb281a2c220a8c0bd030201c404e84710e160054373848916ae341434c8d4d18520fd40a88957129e2dd433f88b91186244c8c99765093a1ccc1fc8011060e2b941268a530e7e596a183c70b00aa34d420d85f709a1093e27281ee817b01b45ad806d0302005424498d7017a054628a8c0c817b1b9c04e870b00da01c400a8d4d12ae244c399848931ae11c445c849d11860fd4bc88b830d2e054405e841b049e135405f81ef077614a2127c4d90a4e0044b1e40bd874a134426980bd017e063c0f7886506d6322a0a8c6e7002a027403680710912635c1fa8d4d17061c2c4ab89130e660ae423888b9093a230cbc8869702a2149c00887a90aee106c26884d3017602f405f818f033207bc432836b0e3e4964595415180da122404e801509b2114c27b40718302027400a833500e217dc1278b59133a26843a4855108e2) (q (ReplayFast.packedGroup 6 0x1b5c36e856d0cee13bc5c9844083b307640c7c759031d07661e783d50c32054c2bb951900ea59cc4c883d701bd06d6bcb898911be18d4060418f879e0f5407a945d2ce6038c1eb94e32f2e008ca3980b5816a00020a9c75f031d005e1ea83cf002e1d7c0a9818f8b7e0df20bfd1d31a35005e11485fd01ea06a46c3814901c601d41ea83cf02fe1a7416781532ce64724a7181f903c61d64172867d002e2984048803082a708a403a80f502fe0f3c97381a91b0e052430c861b01c604ac1eb815282ff03d411481a91b0e052430c861b01c604ac03a83d507ae0f3c0bf818f2a323ebc90f837d02a7242402bd10d1f66450489b9139227a054c29f83e700ae45220c7c17f00ea47ec07a82290352361c30d83d5079e0b3c353818b1aa2472411d84eb0e4e17043ba418b80ea0f5c1e789091a01029e053901682ff01d48fd80f5045206a40a4861b01c60f541eb83cf2e0e593ca2e88cf1012202ca8c82cf0d4e1d34a2782692b5e0cac0368d57165e05f60d88b1882a344348a087b12295050e01689892dca355caea8c3c80475d3c0114125821e2c4a08dc37d05ca5152087c9d914b503b6242800081c701d41ea83d7079e008410d80df83de39b41d98cc4814f0cbc86f40958cce1cdcc40407587aa000416281a90e96037c16383d707aa029c076809501c60f3cbf680f50572043c03a8b3b002a198440f8e1b0c3d01d63eb838b0fc60d0458c939931021c246a680751d06255c129848c821f2b545738adb15ae17549cc98810762451204ac5110df2103c25c84c3012a5c72082c6a30fa503b61ea8001079e4e5c2e682c501be0b1c1eb83d50352029c07197ed00261d2c15c88e1310203b49f28c6b0cfe1a745e8803b124a1e4c40884b307b21302076c2c5079e0f5406f97ed01c64e5cc4086190c36173417481a90e960f5c15c80ed020a2c744528b28820b186c1d8838b1676005440f842d0c922d92076c70915aa2b9c4b9897715b62b5c1d8876f227a44348a0926b0a062182071c0df058a0b1c0d483d507ae47cc05340df87aa4adc05480df131e0b141ea83d7079e1214b3993c925460f04bcb85992e9e02d206fc2c5058e0f5407a83d7079e02a4242967327924a8c1e097970ea61d64ba789ab016b237c05a8ad315ca0edccbd40b5876e5fca057d117247e241458940a987aa0002053ca55024a00acbe28106813b0f343e7408d8f4603ec3e7404988da0782000c001005a012483b402d831e29940008ec701ba43cc016900d22620f3c0bf4001831e02342fc8001225644c43009127013a111422580a908f90276000912b011a44c4300912701da17ec897860320ee00b45de85f9201a038c7d58141006e011c05398fd08c612a4b63809d08fa5c6c1f28819098a37dc89240a7800244ac04691310c02449c8ec85fb225e180c83b802d177a17e405384c509c2138c8928579015e109c55a865d224612a427440af805a40340718fab01fe0504ad088aa814f00b48068dc501690276231820303be058c043408d800244ac016900d01c63eac07f8141006e392472280a7020a150429a808d224a112c04e883311ca5e1408d85a105a635bc526834904224caa04ec0012256023489280e31f56029c082853d225e00b480688c9015e41dc0b990491dba05f488f8ccb0082037c04e803f178102be000912b01c63eac05381050a7a44bc05791270c36003a057c10f209213d4000912b011a449422581b50a120054275881f2cc90236000912b01c63eac05381050a7a44bcc7e802d201a03fcb8d8489095212d48938ec708aa050c08d82e9015e44c40c59049011a209c464973b0a123d2c2628dc4811b0004895802d201a038c7d58141006e2394bc2808d0b4102be0718001020a44ac7d5853d015d050e000912b01c6029c08298fd1f5614f4897971b0952449c22a802d201a050401b8047106a20e496188e91ad61684046803e820b0004895802d201a038c7d580ff2d9a115422884590896041489391232266449425584df02a2436419b832f223e442c0a187851db9029e000802d177902361a4910b07ae01041038215041a436489980a7215d0006000808c81bf081c10690d914ea42ba000c0690bf200b480680e31f56050401b804702ca187430c9127226244bcc76818b032e03a4824911f2cca29946e28ccb05523b1c262804121b2037c24a8001040e232c891844908ae44948998c8d2906442c85788d50019063e01698ec80d300b48068069005a37fc07498ec82ff065c88f410f805a08d480640e3811a5ea407141018c364df2071c02d201a08d482440b583164122046c02d201a01a683b817f2261012ea02920b232a556cb3d8bd28093036c0718ec6805b00b483b913131fe05e482493d9066100b602491311f5e41240168ec714ca063c7a5402d805a54642a8912b00d2449c22a91310c023eac7d7904902025b34c7e814d006e037c05a971509125c6c892804b0322447c1e6910b011a07640ef8ca3215e55a489940b5904e00b48958069224e1154a8c8551226218047d5814d11ca16847d79049106662640c8911f079a0d1c88540a989c24492034c069049a186c05a951880d3055c9be402da8ce00440ab937d2262519c2b79125224e131c2248faf009615ac2b8855102ae48f4b56802d021e3eac01b8217079e0104072824f2246) (ReplayFast.packedGroup 6 0x20ec4b188db10f6259448985f10f2a1c544bd81311536066c2c58587033e014ca04830f01c202fc10a82d8821f2c1c0078b0901fe2c5c2f5876f0ba21e5c4d340ff81fe2c1c0878b0b02361e7c3d28b1316225d24584411b86d22c5407f8015160a043c5858b070be647d40f780bf0236003ca55966282372c1c58588f3161103fe49c833b16221fdc92583b3162603fc34380d31605043e9c481ef26fe2c1c05f810f001e17b427e87a7256220248bd8f6b0d960aaa087d37f002a5f0458240ff962e03fcb1a8b1081ff2c5c5898155077a2c543b2833b17ba614c56983450726018207ac015167503b61d180ec81c701d42e140dfa1ba43d41438f4e81a70b5c119871303da4cf43ad9304819f1d4c0dd40c18fb62e7205ac3cb0ca902be1d0994e81530e5c16440a7884611ba03ac6170c6101861ed800d07b9015e67b8ce080ab0b0c123402d873a26a2011c1691e8500862f1803c802f3f1417b9114801b005c07a80b1001900764f08d00801b00741ea83d7079e015c010881b2ce6008c016910d193e405c680829513220a7402a837f058a3d4c859974f1d965fcc069800c80473ebc08d402180420b1402b801707aa03d41e7929d1bfe008c03a80610f5a4994973802d22822f0404a8b1c80eb0f548f980192f29018601082c507aa01d403080ec80eb008c00b929d00420b141e7926525ce029c054402381ea005c0d681571bfe008416282c700ae0f541eb83cf0fa6054401191f300ea0c740548759100e029e04a8b2680eb0f541eb83cf1626121408780550655008e1778a550249008602b801d002e0f5407a83d7079e00848f98019035a51846ff815702fe004cc3b815100462c4c730832a8043015c1eb83cf221a0f5400081ef00ae007400b83d507ae0f3c03a802105ee314462a82f7014e315c97391fb28e22c92053c2f703421e5cbd585ef12c2259c408883b015e437c053832f03da54640ce8b25250a02fc62540af857207a4ab5899123b642cc01581af0d7608bca2a95c72b7e405caae811e80eb007417b814b03de015c07a83cf00ea02bc05a956b132242cc01581af041e515480b89b1106a20dc42388872b7e0d3c124815906a502d617b814b21be029c10481ed1f5e5464a2a904f004a2ae406388371ea6221c1a78159191e4a1405f8c6e815f4b9c8fd80a72c9e546203ac05707aa0f5c1e7802184360084053406187aa0f5c53b898f0fd5015e1ea80f507ae0f3c02b806100ea02bca2a8025018e43547a1828b03dd02be1e783d707aa015c030807519ae401a03ac99123f659cc973890880c30f54000805707aa0f5c030802100e901861628057003a0f5c03082fb21520154bcb90d500560cdca2a900680c30f5c1ea806100eb401c19b90d5053a064c7a14057803a0f541eb83cf065a262416280a905ee018402b881b2ce64a8c1e097972e9e048c7fa825b1d55015e1eb83d51312007405482f700c20cb400b8057271247e48fa8759063a2c4c1d48c51189e000c9b440578152007417b805707ae0f544fe40619f5e546401092a32712015e1db83a918ad007600e801701ea2b2a02ad56b058a59e200ec3cf003a3eca011d1f300320c8c092401d9ef60f5c14740178352038c03a80f507ae0f3c00b94af003a346c28d859929c6242409580f50a361f4c47381491b0e015a00ec3cf002e52bc00c81a901c604ac03a83d501ea0f5c165822104521f4c2d380ed004600044c4810f01822c2c2fa88de802f038c1ea80170596015406740178352005c03a83d5079e17f468d801d0b4a264c232845f2a32000c0309673288e1d7c172897880c306a4071812b00ea0f5c1e78909227244347d9913d202e451489b842501fe018200ec017079e16ec0d480170c3e24ec03a8d1b0aca038c1ea83cf05720074b39942b028500762fe80170c3e117423181a900ea346c05780e3079e264400e921f0a56538c3a6972102a500761e783d5002e5464bf0818b288e4724b35801c815f263c473861e80ab51cc1e783d528ba59cc07180f507ae008cbcb80b4802f02bc02a80170c320f3c06f818f2b4a1a240a9418f815e015400b86190352038c095807507aa0f5c1e7815325ce262408782792295054e0d480e3025601d41ea83d7079e242408781511625037e02a80e307aa033e95b80ec815f08842fe80550c3601d407a83cf015e593c06f9455004a031ca2581ef0a52033c44440df844217f403a8055002e186407181a901ea15e42b68acd085a5c8492180fd19fd02be03a956b07ae0f3ca8c80de80ab005c30c861b01c601d41ea80f5079e59cc6a8899102a607640c781df0ea60b94a2a857b2dd20154b2491bd015e088462d40af87aa0f3c30d96730c32005c0a981d9031e077c172805508f203d403a8d5109de1b5c1bf9649035202bc4109842815f0f3c1ea80f528e6517407183d7004602d202ad473031e0f3c1ea81530c32186c00b81d903be0b94a2a857b00ea59cca2e80f50352038c095966b0bb602cc02a81b5000101561ea897d079e59cc211966b11fe51cc0ec818f002e01d44c881530c32186c0ef82e528aa15ecb74875328ba03d46a885cd0352038c09583d705721c8c165805508565c840578aaf03322c4c13c8aad1a2e32420ccc10f032e066461d8ede83bf01d41ea83cf2ce6264407a8d510ec2538c1be837b1f5e))) (q (ReplayFast.packedGroup 6 0x184bd4881b077655ac532803d049241d4079802f03a603dc6fa929d0d0a12ec09f84150002038c5599011002e12b207bc1a91276176c30f40f380420244b8f80ef04765c0c054806103aa5ea440d83bb2ad6299401e824903c600c40ab840d2fc24ddcbb98df50d0a04fc071c04119b203c4071917b21ce3dac22a886a81e3457c8728f6722ea113c43540e38c02438c8ac8c7f1ec502a60b183cd044650e41ad403d804203bc11d803d239e257a01ec97d00425c7c0b28df501de03c4bf0805b04e600f46508086807b073c0534021807a008411d8e8118fa33dcaf5827512fa05b491e80a90b8605440ab85b10b5e073c2fe84cf0c4902a64be809f007a008411d8e812bd609d4c7185bf015218641f189d50f8255e43e38c5a815308ec13a95eb19ee31f47408150807b02a411d95eb04ea31ec1bd83cd007a18841b0800e8153008407180a907c5038e13a96732872511c6818225315d02a611d80210b320e04054803d0c3e173413a87d3044a19fc1d281531d0231f404f93c9035217f445681ab1f5e4b14b3287670d3e361c07980e3105a319c6888c991a25038e19a811b1662148c07185f3022d038e3eb84e6815300f4010823b19ea57ac13a87d30b3208941c0809f115a3ebc19181e3261200bcbe4929d294d00f601080a90fa609d4af5823b007a31ec696403d815200843e982752bd608ec74081530042038c63d823b07024f64428851504fa00f2071c23b1d0231f401f85e2815357ac13a822508d608ec35581531d0231f405485fd2edd02a642885150bc65e7401e409f8042006cc2c802101175ea4aeb402181160084552823b01521d641c097a907c5022e11d80a90eb20e040108169047602a43ac8381279200841f196650eae3a0467b8cf5011603dc27980e30ddd022e11d80a90eb20e0401083e31f5e09d4af5832327925994020808b084a00040bf89e7008a1d5c7408c7d19ee03fc2e185e30c3210644fb8e3d1a120bdc04f40f784763a0467b80f70b8505fe11d80a90eb20e049e4802107c6599413a95eb0646070413d8c7d0cfe0894a82972f02fe17342758041105a022c31c8fc31689022e0008ec321aa022c7a1417f81521d5c67b85c282cf40bc88b832f21cd02a60b386b7015105a696283e282cf33dcc2c827503a22a540abd1cf11fe16fcbf040a984ea57ac67a8021154a0c8c19486a7015233b488c40a980422a94af5823b1d02054c13a832319ea0ca40258ced01520eec12a40a983de0d1c5c186a916f5008611d95eb04ea31ec1bd838127b20f349e4802101522f1415a402184ea57ac67a8c7d04763a040a989d518f60dec1c0802127b21eac0ab841331c615e20abc15304ea57ac67a8c7d04763a044ea8c7b06f60e0401087ab27920f349ec827f056a4f045e2847f03a2029a010cc7b279255ac1e683290f5200840b394f1001219e2010c851004102a60098a8f04fe025c0544103a7be4f04081807f196d054e67a83bd2542511a0a8c1c112fa05b48e785e32fc2170c01887510eae07445c8852702a22d3c5b28b5f12ba2cc20a8c00f0bd2149c2f197e1082e34ec09890291d523de448390188213485c9e5810906f9052e3138b3c829351dc1c74143954a049617b804a82470034740411fb1ae2e1208dcb3119b63434607854f1a0d043ec32841108c6187a07fc0e501ba3b4a070c0b70c490316593838b1701014e0088622809703840078053018a1d9407f8b170f16012c08791b12f3a173458889a7327e55f434389570c021f12087c0e1001e031407f8b171616280c58440e181c22c2402980c501fe2c5c2ed8b0528363532070c0e1018b03fc58b80530f16012c58a80c527c217745858b090b1210149f78b0520162c3a062c053018a177c582800f161203fc58b804b021e5e7458893bd161e4e1c810410f801e014c0628b090bbe2c1407f8b171616179c25340c581fe2c5c007804b23622c2c2f380530b1e49bc5878545072a4082029cb1300a6006458a4053818a1f7402980e181fe2c5c02591b1161657ec4b0881109022c246a68b050a1610d4503845b07e62994baa40c59626006458a85cd01fe2c5c4528b0880a7003c5848b150dca012c07f8b172b8e280c4a78b0b23265e742658b108097012c00a8b048097012c58a8053001e5f04364405380962c542eb804b162a2c1c02980ff162e36544b2891313d64e1c587405381fe408458b404b81fe2c5c583871512fe00543728b05021e5f042ed8b0b0f2a17c4938896312c2234446d89011022012c58987652e8e64fc5848c750a4648142c494991a1e609c97780e10a9628ac41a8837018a226427f8053058205641c740e18a863f1a025c0ff162e2c1c00a8b05021e5f04585927112c220444b188db12ca244c42f85f10f2a176c23d86e50fba1c544bf8983161231d43b785232cae64fc0708b032d7a1214380811b2c6607bc1d7804b083a047c2b18fc7028228ac41a812317a2493439984ff19b9048e15e82bf2585047e93889650a7a156c6d88f7b2c3204dc2668eee8097148c2b085830a7a14ec7de804b1f71046e07f8b17160e49c44b188db0be22c44675841f18ee14f47de40e181fe2c5cbe08b0b0be21c54372879516121dbcb2b838524e2176c4b188db096e05ac070811d1621038607f8b17076e17e4372897f13061974291927112ce) (q (ReplayFast.packedGroup 6 0x145bb418d89e2039c03141858fc20c240c281912079055631a84d9169902f6cbf91fb090602f480790150e563ffa05ec195017a3d443958f4c809305940244137826e055207cd85701f225520c5d3832a2e18a20c0c0050975057e240815e828f179c0a3417f8bda2e3a0bec15b17a905a629181638ee603020b0c4810e4a090a0afc5c70b8614bc5f14103a40e1e940814157878601820aad3c11c69053627e88a28297089c33a414787565e9c8d588f880cb1e340324141802a2cba064c70901921cb2032c68700c904aea4694df03ee384a07fc02b004a2a3c15b40ef850e0d0a06fc39310a202be0068022814700d4077406d80da2ce202ec0a300ba4262051c197030a3fba023c74b2eed00d600880350d9e48e403a85dd0b9a02bc05198c12f82149c2fc85512a8215ec2bc9533007e5c6cb8f97a901be003473d804713ee32c402085b91a1239ec07f8ccf028e14fc5978407042a369a06fd7a90d964ac436886cf08c21abc4de8d21045608943ba81bf01da05b40b7843301bd00d605780a331825f04293812b2e3e0044aa0856d0af615e40a080752f525c6cc048d21006a5ea46d38d3102921cac07b41499f82456429f9174806b2cbc01a91831f9214fc8b34141afc246c429395410af25d8430f412f82fa2ce2095c01110a102bebe08527235a489c8c885dd0b9a037a051d7c10a4e02bc2e685dd014646b48c880de825325f41e4838281bf005407a8b3d114a2cba057d7c12362489c7d7958502be4ce2051cfaf2b0a2142047c96f10f2240a02bc05701bd0166134822100b101be3d0867a803351540474005880a04ac002801901461a2c1f74019814604a4002806f03de1e2c00c8ad705761ba41dc84b280331bfc1d0806f000a04a43fb80a30032052c11d9387100a53d459a406f800a04a400c806f0c4e01bc051812f009604a4002878b270e0eec59a80af068e2b5c0e28a4a80df01bc12083bb25ad01be0948019122a04a4051812f009601bc0078bc10bbe05042f390110a6d0506cbb896312022852097d47f2bfa04ae09480050032189a037c5dd000a01bc0958b19072a11d2095ca1f04e21782037c12902b2028a002c06f0f02004c3a880a302521fdc0028141270a0132037c06f270e01bc9d88129001e17bc09480a30032129c48a406f830204a4051801902560e7cb00878b0d0a1b9c0978b532e6a21f4037412b82520064095868501460506025812f16a61a2cb03892712025f0a097c5010dce18349c88a7b16be5e745b9412ba75e1b3c2ee83fa82530da40aa85a882074dfc390848125d600a40818575197e34aa051c129143e0064afe8b130dfa41d49c585df08f60e141d087510f0246ec0b5827115ca2dd411882d506da223c99088552346028c1304129803204a40959473164d04ae00c8b3916ae04a4593839523e62dd42008b6d06d22e0c2f7850122f657c48b2412982520d7400c836916722d5c5728b830742474c2b291f30ec617342ee8b7516da1bb4200812b0a020502094c35d003204bc37a836916ae2e0c09497cb1aa658045ba85cd16da001428087730802050635e839b0a6e5e745bd412980320da45c18b57025e09241ae8b1302822dd461588fd23ae04a4401414180322c4c1b48b8327de17745b697af32c904be00c8b38825700645a48369002a1c2c5c18b390bd604ac00c95fd16260da45c1907507420dc4572412b8032005459c8a1f164d04260fa82ac81df000c42840dd844a021a06bd7a9154902e601f923880af0a2479782851e6d011600683d303560f3402b898902a203741e683d3001a058cc268241027e035c022835a80af0f4c00083cd0356003402b967301ba012c0848fb305f642cc4218223017203ba06ed6732fda0b740f78d510f06333202bc3d30002003402083cd0356058c02b835501ba267c12c8ecb2e3a5d3cb6f802527ae192a06ec163001a0f4c0d583cd00ae0d442fe844505d2000402085f9049202e4765827501ba0c447d9812b2ace238c0a09141025e405c99c904f2d6a540cc4c412f826204bc2ce85a1036205220a0c5a508da06e4537412b829a05048a090170b4a519a05cca6509e207bc0b08ccc80af02e402b8a6509e207bc666821d02c1015e031827519ea27540f7956b00ae333205cc04b01da04ac00c926d044602e42948257112104ae00080ed23e604ac0f381539f660bec8594151876e16aa09fd84d0482605a08dc2ad022f33340f74115952a00a43984091af8212042ed86f92cc64ddc93f8a070a1612fcbf08091022a103c52c898507e608fcb5d40f7801a0102079c6cb056103c6abd80a681df59cc68140e3855a5e2c15740d780fa10ea054cdc5012e63ac8d7408183f248c44864045801a0f34b3981f903fa090495182b31b8a03a421780868047008411d803d010202a407797032e3e008cb39943900c228c4635826e8047008411d803d010202a40779703079a1f4c11297a92ec60eecab58faf2e3e299412481d501ee170c6fa83172ee604fc06b804119b2008c0788045032a115481140d78492038c9fb8b5081530dfc1c083cd0b3102064be802101de08ecb8180a90102073c6fa80212e3e03bc0ea815726ed02a60b680a8808b01040c68cd90046011488b90e7084a21aa022c04501ae06547bd847718222aaa054c02101de08ecb8180a92e3e) (ReplayFast.packedGroup 6 0x2c6458e8d4d0682307c4ab8955129e2c8c48988d11202464c05985370faa026c5e1833b0ef6168c56a40b38a4a1b0cc13409b96561e2c384925f0eca5e74369405f870a0ba411f805f00ca0e241388b25013607dc0598b19002a2c746a68341183e255459188d112021bec96c81b70faa34fa059c38505d208fc032838900be2c9404d81f701662c6c3c586e5163a0324007820d1782280c23987d5036d032638e87010bb6057a059c2e9047e1c041c280650712017c592809b03ee09c4059804d2f8214dc93885f112c61ab44808b23163a609c17b996081671e2c0598b1c813709c4174871b0f4a032458c87011272026caac8bbf27fe030c08981bc81372c6c3d2871b0a6e47d404d81ef068e0a9a066c8f3163903263d29207002901960e781b10389017e1a382e90cba017c07781f7047e1dacbfe81e90d2607b40f7405f8d0e1dac372838900be0194080800f068e624c4a389411226204454b87df019a2c6a032c05f0712262c4c386e505d208fc3b581f701920d1cbfe8065050a0ae40f78237023d032637287d70f1a1a1c383876b0191017e1c4898b130e1b943eb878d0d0e1c1c3b583a500be07dc064c57319e22f6425980c9147e1fc40c58963040e181c072834d05d6154c649405f874a0efc02f81ee83171f5c343876b0ae62f6451f87f112c614c417594dc823f1a1cbfe98932a8a07a44a382af121e244c3928971163503be0dd868701de05640e786a903de51fc08f804b037217dc49a411f82b2073c240868728fe0eec3928bcb00961b842af890f1226627cc2881e9057201ca077c1bb0d0e1eb43b5804b0fee090c354940c813f25bc4b083890d824b4c8cf4023823e2d6a00ec023162607bc0ea8771013e122400a801d16da174c5088555170500760ea81ef003a2e0c1da8d053321027e0118b1301ee0b4c0f7839316720ecc04f8b6d003a00d42ed8b8303162d8c2da84b712c6259c2fa813102d621ec41d80ef033d027e07b8393057208ec59c8e812d761c044a4956b00462c4c0ea8771013e17445ab409f83aa32745c183bd0235008e15c80f70726027c01196bb07c61fbcc2c415d876604c42f4982b258d03de07b8ae4803b0ef400e40f782ba03da0c5c743170503de124818b070a080407b804100c241fc0758a18840303dc06283c3031601041e58251070a031410086e9170607bc0ea89bb137e1c243cb9291096608bc1c689651626217c489821b0d1a0a343998e9701760354105845719fa3bda128c3852d5a2a94589838d03a9062e124818b01ee0944020807701564ce45514251808201dcbbb80eb188e38d2100c3b7076631120c5c001078e0102062c20103de0aec0c587a506ba03143c3418b84020d740f7822f0576062c00e8b6d0dd25b6c0628b49074e0d2c1b3420183de062c00e8201164e0344b6d420196da08045b18b4903aa23cc5ab4201ae262db45a4822f05761ba424d80bf124621641d9868c834f004c128418b818601040aec2bb03dd04de61c91ac822f01040618101a72e00762dd964f2e0e007430c813714310076b83810125ce593c03a803f101252bc0ae801d3082110c00680fd105a080466688728203062ca8b803e81a30ef400e407b837601ec0dc40bd8e9e02aa00ec0d1003a4e64b8387a50f4e1d5c94b93c1034e00340d4880b0daa170c080811732fe02f428b81971cf5045e0d3800d2e0e03449cc93c1022d069eb8380d127324f043d3874e832744347a18193200d057651480aa803b1e7c00e868482430f7cb328ccc803b069c0908391077a1e9c94b815d04ce4e6400e42678f3e1e9c6c88bc519f65c1c28e8360803b04843d3929702ba0ef43d2801d14d905761de87a528c20f4c95f815c803b47ec00e426580064dca131c3bd29c5098634386e532fa198c0f6890f1582251c3038c2484bb07bc0ce8b2b1212539a12dc2d716b6148c0ce876f10e2096c06098c50c562dfc5bc869b305a1df40e087cd068a2e344f2804a84b706743d08b7f05ae631212cc19d0d0209643928a41167a281493489e284b31a043838355073a06743b681ef2d864cf40f681c1121624441928c1723522054595890905a208cc490870f10fd092e007819d0eda2d3454b89251022079cc9f40b38ede17ac2e889a680f707b4389824a80f302cc03c807b0d0901e612c80b31152120423d807922f5096624086d50bda17a49588ca481671b54958800310a2509c59293a110161204243847b01864e640d583c9008207bc05982bb19ee2ea45d38bab2e922eba12bcf5b032a406a0aec1ff003902c605881ab23c502c60588a910c320574ab185c484ab0d540304121877a5172033c06705ee2e542cd812082ff05fc00742538f9e1e143e540ed8c7e1cc2002c00501d9031600280c4823f001408f424f800a1822126c00531010256002809481eb001407a4247800a0ffa121c0050ccd08fe00284848077001401d4235800a237a113c0051879088e002848e826700140994217800a316210ac00511c108460028386841b00145124203800a1eba0fec00512d907de0028c2e83eb00141a941e7800a36820f1c0051591077e00298f083b300144e141d5800a2e020e9c00515cd07460028b64839f001459441c5800a2d620ddc00516f906e60028b4a836b00144e3419d800a2e120ccc0050bc506460028702831f)))) (q (q (ReplayFast.packedGroup 6 0x1944cf8079011e04e4c9b408f80ca2ba40ce8079011e64dc5ad408f80ca0934574894f23ae01e4118808f06cd026e0328079018a0274051819d17061d9404d40a3813a031403c80a302ee0322051c06504860276062800f0146027410a8065033a01e4a88896123520eacb0194bb05ae258c3ed811f0376521c29181c4823f54444b2885f1226047c0f7896311b621ec38485e70f2a06d40ec87ad024e07a419e8343052205141a78885026e19fc624841b23be071209bcbd111460b0428241278e3e1e840fd8677031e19fc53e411f8576168cc508929093619fc0dd81e917a606e204ec0a3018a019403c80c90716027431940c9871618cc4a791932a22003a051c0c5001e019403c80c9023e0e2c3b680a2823f03240c787730389032603c80c504620194064819d0e12251408f800f00ca03240ce8079018a049c11f94ba824f54444b188db042a179c39c8127025f16dc0e2412786aa0ba4a888965121e179c0ec863b0e761eb40978779024e160c2c8858d0ab62e7c0dd8665126e31041608507052d049ea8889671026258c46d85e7024d04bea8889671026258c46d85e70e761614093ca690c21047e0648079018a08c4032819d0e12003ca88896512c6236c42f85e70e7217340e2858523be16dc0f1841b0df2251408f81b918ee50740dd411f82d601e4118816103de085c0c3868c81cb17240b58944819301e4062800f07161dbc0a3806516b50316007806503a62ba45018ada8147051c5bc409b83ce4922047c0650b5501c603c81d3037208c4047823f038a01e41d58ded12c6236c118808f0be21e542918071083e06eca0580e503f9023e1d58ac5248101c61aa896311b6148c3ca939d247601c40dd407b8e4a176cb3194310152613a036c5f903420604308406580f20b5c1d4807b0dca023c0f78a3b009601b43b28bc903b60e1403287ed0146026a036c07b00f2023c0f783a9019228ec02580c515ca0e7408f800f0146040c036411f81f22d5a064c6e50aa22314bdb804a8137026c007408f877e040400785e9026201e41d48551011e491c09b408f80f60efc080800f01f247e45ab807b077e040400780f9026201e41d4855100061d94047858f01922f24025911b073a2b6a03dc07907521544001807b23f20efc0ea8101001e17a42c7913e80f707bc081942700f503963158162819b174456d40b3801e58ec3b797ff15b5027612d895480f302cc08f8b2b00f2003c07281cf013a06240668271002a000c58c83330c4214444d1411f81ca14dc059811f0f422c940668b1b083e17c40e794ef2e6e258c13b8b1c823f033408f80151631047e03c800f0166033458d80e50a6e17c43ca8715039e02740c482710dca53bc4b28913163a1dbcb2b838508f6047c3e68c4d07c5047e1ab835906aa24ec11f8bf30c6d027604e8079001e033400a85db163102760598079001e09c408f8b2b02021e7c01a80030139047e06680b300f2003c00a8b19035606a458d82710fee17dc0228123016601e4007811f0b5e38ca091c7a10d3e1f3208fc0cd163602cc59292cd12c6236c08f87a3255e14da08fc0cd163602cc03c800f04e21f3c58e85830b4e31dc29b40cd819a01e400780b3039e048c4dc862500f2003c059924b1656047c29b80cd024617d42d78271001a01142fe8517043e1ef40be8166824701e400780b3023e14dc066924b165618840d4813b2c85047e0668079001e02cc92582710b4e1e8c31080450f9d033603c800f00ea03348d88536819b01e400780b324962cac0e7850b16322c7409c8d4c8167033458d8079001e073c593876501661eec4a79193023e14dc9388b2b12ae243c427884a823f01e400780cd002a5f0458c40cd819a14dc072c079006a003a066c0cd16561c24593878b039e1b943b28079001e57ec2fa9657070a019402f804b0bca2a4c0488b22819b2c9c0e79427240e4dfc59287570a6e1914193407981ca2cac066827100f2047c29b87a723362efc07f80fd0bca0b9a08fc0e51656047c593855104c901e607280791655047e0728b2b0f3e481c066c1cf023e03343b78b1c823f1b940e740cd963617b40728b2b019a2c9c3cf8271039e2c742e89857299e255c2c189130c5e1f2a066cb1b01ca2cac0e780cd1632389419d40cd963617b40e780cd08f6073c3b285f92472173458e8bc1299d03963cb80e4822f587c093980081cb2c740e7876f0bf208342f789a6819302cc007805f0096004c06485e516362944066c0cd0a6d03261c587ed00ca11ec3b2805f0096004c55081ef0192294491c8a8b05a221f42e6816b327e4b4c94440c98166003c4668065154211ec3b2805f00961eb429b82ff11e625d49f58b5305da514438d87a5280a08e49fc40b381662c6c3c880e51656040408b83bf03de0aec0648ad481cb017c02585e50dca01940098385006a14dc93889631526240459186f9163a609c3619960816703943d680b281cb0e2c3f680c980ca0e14051d6630146176c9bb852f060219a4091409b8aa204c4001843926d1019603287ad0136005409781408137026c064853701ca1eb40d88915064e14a4a1382ec81cb026c0d8809b0b9a032429b878f0716088c02f804b070a2b6cb5e91af29d61d7c3ab8b53240e2a4cafd8b5a8193026c3d6937f01670564294409b80be012c00983850bca) (q (ReplayFast.packedGroup 6 0x546400285fd009607bc0008041001608d42fa954a801716cc10c8166800b11142368465009607bc0008017008234242dc8e7b057a0afc475400380060f3408080448007382c00589db07a601a4001800502ca536c00580b1015a0f343e3835506ae01f403195190082274c73d833726d9018eab581f9060621a4b3981f500c608442f7914880fb03a4025811b131255ac05140038016000a002c00b01620594a6d80ad079a001497388070eb21e7cac689511b22119463083d3156e01f2002c3d30016276c1aa806902ca536c02080ad079a001415682fd01d20d5c043813f08ca03044e981c9076e07d2002c7c102ca536c05683cd000a0874b3992a327920b94b3f92310102025c0a5993080fb0304190400b816601f41e9816529b602b41e6964f14de004c484948524460b7400596652eea20b41db843c816701f40b294db079a37fc0748bc50f8e1f0408d80cf10c5018e40281f4800b339c031800480fb02cc1e9816529b60f34062807d01d2063415680052ce60202062c0b302ca031404283570b7903162d68cd481830bf460a82af01c609ec39294b5004e64c2059c165035a0d54b7a40ad88da05943e485bc8147054c000403d872600f204fc3550722018204ec5eb0299026e8c89427111501ee1de810080d71f4c453810501b9019614d92292b560f0a02ec05d01950136032806b001a0d84026406b818652ba032c00d10a100ee552804a8037006c29b4015803614dc01d805b003614dc01d94a106aa005400780790762006c29b87a300265eac032896512c2259c48991a91022204c10a870900d608c41c5886d02d6149c4c6919b01ca06e42e6811680d708540e995c715b5019600797ab12c246a4bd380b303a500ee03c87a3293a47e407d800113ca07bc4c4884d040a19fca1381cb2f5a0774069803a802b0274660806b003614dca50800f00b601e4ba0896710262584408896512260d543d180130a4e2634032816b002901ae37286e3031d005602d809d19820b1400d85372942003c03c974112ce204c4b088112352259448988c3264217bc1db8355073a1e8c38480130a4e2efc4c682d105c20dbc35d86c700ca6104180817110ee028c13a830b012e03cc0e081d711da1974bce801501ea2cb431e8b3530ae13443b684030c8d0196293919b0b92173408b825f0371016e00d85370a3e2e0ca50835500f20b5c02d8909013601940ce405b80f20b5c00d85370a3e2e0ca50819d0026016c5bf806b15d2079c299887d10c501aea50800f0f4633045bc86810496149c4c6825880b7006c29b851f1706004c431807905ae006c29b851f170652840ce887d00b6019657481e70a65016e17082df0e3e20c459e979d0029006e03d80650a52006c03d8065001e0674016c0f916b5006e03580650aa2006c0068045035206ac01681512a3204c404f8029235e622c80b87510a5e5d8c05483c902460c0402d95c909d9027e032802d02a201ec00d81ab035201140ce855100f226e403a87d30cfe1a7c5bf80d303de00a4b91881e8037006c016c07b00ca1e7403c82d7002a2cf45a6819d00d61f6c5ad825b0a461dbc44680ad00960974b198b7f0c5a24c446c811c803701ec035806500f2096c00d888d0e0e027c0168b7e80370194035815100f601e412d885d111a027c1ce802d00362dfc15c82c503de07b4926409f80f601945ad806b02a2067403c804b044e09748ea8725154e008a03dc07b00d6027c06080c9031e33042188bed018a07ba064c09f00f221244b181c50c5605a2060c09f00f201ec03580650096030407a87011092258c16b87db019207bcb1981bb0bfe0712064c7950aa2091c0e285230cb6063c6398a388183012c04f80791092258c16b807b0f2a01ac3ed80c1038a148c2ff865b0376063c38e93b8818b2e840dd40c1813e01e442489671076258c43d83ab0f2a01ac16282370bea04c46ad81e9101e03cc37d80bb031e067c32d816b0a4246b2051c701286a10dc018409f80f601e4535804b06aa01ac1ce83ab0f2a019404f870924c21b944b28963122602b4062800f1406179c23d879501462d4c4d3862b0b9a5d1406040c5802607748e3966f047902b62ed96bd013a176c23d870106aa0e7416294d707c602b408589a4813f01ec03c8a6b00960eac16b806b013e07bc1628cc1014603140649991165e0d541ce85cd0ba6003c10283e30282075c0d481ab0cc2146c30f40c98c56148c060896310910316051879516a62cd429185d52365028e3b6876f16a5027e03d807914d6012c0358065050202761aa809b873a055a047c061008a0f7a03dc79500f201ec0f783af0e2e497c4b0806b00ca154412183c312de012c1ce84390262405a03dc065048601ac03c83b70bea027c0258cc10f2a1ffc4b1806502b22dd43b6862b0182148c4a6407181de0752035c08f00f201c403581d315b62b5c1f48d4c80d701ec002835500e2023c03c8231013603d438499a9128a0e140b591ad0ebe1d5c03597628137023c051807880f7023c0328079133e028c121407180ca0274121809d011e1c2403c81d301360194038800506aa66a41c2806100f60f0a04ec08f00f2027456d80a38e121bda04ec08f00f21dbc406809d000a0d5403c808f0f2a1dbc29187db13024984c8282d712c62584c628931007618ac4578ae0813b) (ReplayFast.packedGroup 6 0x472401c8c4327be286204ac08d015d00ce0198b4e812721444db8092803308ec1cb922330b251fc00f816d0032025415a827f01ce008204ad85902da08ec1cb9223079a569c55240939b020ad2046c39d0119024600a8028811b0e4c0144089ab064f5a043c04b03de1c5c04485f7017e021a044c1b915b227045a440879e7e0bdc775406f88d64ddc28c405f9cf6145c0cb8a6e80af00d4a3340298012006c293804b00f2021c02b819d0f4e00a48fa81d503de1dac02f83ad0e1a65d4447888d121e240442988570375015e007807900960b5400d85ef0e120dc40e9806f233646c40b583fd00ae07ba037c70900f2003c2f7837103a65d044b091a912ca244c1d8801b0a4e0b540dc80f509fa1c04037816b278e0ff49ca838500be07bc11681d5058a58cc13d87a303760c04028811312d6063a037c00f037213f407a974112ce204c4b28913121e230c42f8709076217bc29391bb0b9a0714309860f0b26068c0d28583178207543d1808903de08cc27280bf0d720a4c26b980103d2106c32f867f00de06ea044c1d3036a07641409633037601440c7877d0f9619fc4a186570d65021e0258079010e0e24372877100360b540ef816b02a25002043c04b00f228ec0f793890035008e01d8022810707bc15d81d28103149ccc19636806300c421484eb0946031a030d2bf00c207ba03bc00f019a074a030c281252a01dc2aa83bd04c60e4c97391c924b6018494b93c1016a048203bc0d1240e01ec94a8281001e01dc02082bb15ba074c56c88f315b501de1de800d248602f2033c61d04a501960f2819c80b317a48a4405795320662014d4af077a492c3cf809b0a4e35fca13858100521d1201ed4af077a006a01dc5db01221d02015c02b07c500e61c989b4806f04c40e8402b803e0182013c81b078500962d380b8803f01dc01c80c3078e0f2c00f8ccb05422ac49218027004a026435f96ad027a2a941c0979704d60a944b4401f801a0f1c000808300ee007c06183cb00565ab41e181431f1100ae1e380010106007c015811905ee030c1e383cb00760f0a015c02b030602047e3401f807201dc1e383cb058a00dc0ad923d003e022201bc0772d5a00ac00680371f12060c7e34037801a01dcb568083078e00ac16282a3007a00e411083cb0366277401b90930306460201bc00105ee5ab41f8800700ae00dc10486f2806f0bdc01b80670b2e164c1af4037806e16549854057806e0fc483480570412193c84292e908a2302a01ec0d501b2284c0499090805700e403b89dd0442020c1e3800101860f2c0068f27007a3ccc0a7820900560eecb5681b31dde0bdc02c8f67010e284c0328bd680b3056c00f804a8057020c01c807713ba3ccc104800d1e4e053c01e8221078e000406183cb00b25ab41e181b31dde2a9417b9797010e00ac91e8f6680b30164509408980565e5a043c037000e21847b6864f1eb6114429f8c0a807b020c0068f27029e001c03b803904420f1c0008249058a0b341348a131d2a55ac7998209010e3d844e28f672d5a3bbc17b854700ce559c2cb803c810f020c01c82c52ad63ccc10482691d2a003450982491e4e053c1e3800101023bbc17b95671102001c2a3834f089a111c3d68f6d2ad23d6a040d6ad00ef003403b82cd058a0ad203bc039044201dc040800d04fd020607582ce80ef0034150827e80730204041800d007241841e38095000100e604183c7000200e417a8081009501961e182a3012500e601c82a11e56060c8604039807201dc0328f2b01d6332c063903f004a05cc09a8ff480cb05ec7fa933902ea40fa01cc083078e00041e5800d04920b2c046835d064a019400380870112053c06a8039014604947cb40a3ad5a05ec7fa4039800200e417a820f071e22544418845103a0d3c05181cd2a5e11143d68691035e18ec35897fb21d102260008f2b05ea0e3c44a8845014654bc0d797fb1e65021e000906105ea0e3c44a8845014654bc0d797fb20d1019604683cb064a0d7416682c50492020c1e380010186003466580c7010e019404480a5012a418406d8eb8814b0294830903f02f24302052c2f5071e225444b8845105254bc0528eba81470bd410781c6812b0bd40254081878e0202046c2c501860f0a040c0c3040a0202043c2a12d75020e1e5800d20e6445c178818319963d0a040c0810486020400682b90106000400d8529129a1e5c04a86e50e120b140f7994112ca258448988110e660f64ae384f50b9a003c0088628810701e4040c7110816041c1e592da809b018402683e080fb077c094801a80d304440994063a52e34ec8d64057a0e6424c430909a809b01341e3800d030a4a5c02e404d809a0f1c006805c809b149c1e3800d009a172c8cd8487259602aa026c04d0d0a015c00693392b0a28241b04057a022013434283c7001a015c9d28a1880af0434006839306ee04d4ac2808300ee0d8432884af101d013629383d10f4603ec04685770fa61df423082290d565e74328804c80931b4436581f0807b22041a740038006549200bc1c30ff5002e5d291488007000c004c0350035000e01a80030792003403d81ab0c3218740b292a906ee5f840058155090220ac053845f1c3610fc0f980088017145c02498172cca015c0f74005844a0912001c619001a00f405880030c3a01ec40d80610776))) (q (ReplayFast.packedGroup 6 0x4c41db80590776007c0f78041057601dc1c984b702d6066c0cf81a1050e532c01540098002006c0028003001e1a54a88896710762584408896310f6127c47789f5070a1cf4025947f06aa027c0f7802b003e06840ae8040800f0014001800f2a22258440885e70002006c00c8215179a0084a3f80f6800b000400d806116ce0674001802d001d000601a800f0a4e0004002819d000e07543c580712f3a03d40dc847b0bd636544b1896112ce24048d48813038a2f043da81eb00da0d142e6804d005617241d2801f011a05ac53681d310da01e2003c5270f4600040488a95009600140ce8035001e17bc16983b7000e5e740dd91490ff250fa003c035001e0004002819d01225eac4b1887b076e149c3d18a9500960b4c3cb81b909fa001c00481ef04820eec186913d25360132004c4fd2f56259448988c3076e17bc384828309ca02fc4a986b909ae07a4336809c800f00d40078001037213f407a8005033a0244bd589651226258c1db87970bde149c3d18a95009607143bb87090fb206eca868051031e1df442d8b9105c60b9402a872707763ecc29c8535009d001601a800f25624e24030871b03de06ec0e293e901220752000c005006a003c003894f2326000401480792e82016a000c0350a4e04cc01a800f000a001c4ab8913129e464c00493212f5600040f780112f3a002c5bf401183de2d3405f817f2955002e01a800f0ba2255c48789190f362e0c20d87a3010100060b6816f006a003c2e8947f0072012c11a8ae900020dd40058b7f123228f45c1885b16f1002e01a800f02565e7433f8a971699002601a800f2f562d6a003c6e5006a003cae38007009627d42e69011049d001e0028007006a003c293801305ba2a54a3f88632a0e1e240f78b5704c22d52003c029002a2532002d38900c2593cc95919103de00a403c83a50b9a22740b5823305a20dbc449895b002a0f62001c007000a00d40048011007a06a40d580032f52005caeb80df008a1f4cbb1806b00de1a7c9bb861f2b26170400585fd03c21a9412280f08017564c0088e0d1b8a021423383f7014e09140ff83bb0015005e01480fd292e0d543f587590fa60c7c046822b0efe04142fe4009806a001c00280112a323714005800900220dcc000801106e60e9400280071b8a006403d83bb079a005c96280870469005e06b80068017002c3f48f53032a405a003c035000e0014008955727521b6c03f801701c203d200bd3770bb63b644f784c2800f09fc94b8010800b00140808555077e040a002c017006a00ec002801101260034bd48041000e0e941e48003079a00040138029003200fc11a857312c6258443d8811003a00cc1f5401db2362cc46a68082800f008c01a8017000a024c0d580111c1a5ea4006966500765c7c24084c50aea592441587050e3a5c6c00398090d4e017a003ccd90006003402080070bf21d8c0098029011e011400c801d070a064c3c88425042600949fb814904ae07bc19c97390a7e3b52012c203113e0edca0a81c4804700d400b80050126004470697a92cca00ecb8f80752fc2043c49e8023076e3ecc89b89071d95005e01a848100c6005c36691dd04fe01d428697e1235e10fc3af8757004a003408485fc804b14341dd85fd07920c4c0144017806a005c1dd801a802f001401a806300ba004404b8725000600340d4801700ea16fc40f802500a61eac335805e804b0034039921100bd005e008809709025f84054861f179623fc0248660800b0044002802f2e02120400b80252bae006a002c005005e16bc2d88481002e009401494fd0062015c0c4804306e62a8c02380371cf5015e00b862500630014017807511ea46bc1ab8a70800b00bc2d785b1006200a402b8075000a5f8405340578902005c012802f0f861ef42d8803100522f5431285bf14660de402e4031890200bc3e187bd01fe5c0400b8025006218942df8a952b3e61041824031805e01d447a91af0ebe08aa017c01710a10016287866103c2001200bc07d002e01d4286850f04da46ba00bc017005200d4008807d308203f4240802f01d2025c41580ed0f425c8c9f3402f802e00a401a80112f5201f403498410aea1b5c12a84bd07a61f4a00bc035002e00bc0088e0d00ce01d403e8065007605bc0b684810356003406f803100ae17f473d86a503222f2c044c0830081005e0088e0d2496019c03a807d00ca5ea4240899b014e005c0d5800d0352575c06f882b00ae01140358e7b242206fa033c07d235e1d443ab80670c3d0196032807d8b4e000a032c07d002200ec9258481035606a402280df0fa65d8c8d780751056361c352883f0b9a3274032407d81160042034c3c90fd5015e09698c1006d010e2d785b100560d5c3e087c70cc218942df876106f20f7c0218aa280a704540144021932e1f7a008c01100120082008c129002100f601a803c807f0eec00e401180422144008892f00ae0082008c011007e008403a8052802300fc01080110c4100fe01f802900d201f44be808d005238d4010801f0776189405b8083141501f6034802128ce1882034c02100ea47642e3403f807e006c1c884b6807f028401081a7007d008603e80a100d2077c09e40198132023400f802114ca025411d802b00320224497401980320254046802b178a02641dd93d90569026604a808d0032) (q (ReplayFast.packedGroup 2 0x64005800700ee469c025947f076e07bc15d868f008202ec00f800d1431002e00080050006003c34a800b076e0162005c0010036002400c83bb003e0222004c0050006003c00086952a22258c46d87950bde002401b812e8013000400d80050006003c34a951112ce20ec4b1887b0f2a17bc38480090b9a) (ReplayFast.packedGroup 0 0x400d8003001e001434a951112ca258442f88110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41322 : (runProg 6 (evenMask 217) (s41322,get4 s41322 0) p41322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h56 h64 h78 h91 h96 h106 h109 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s41322 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3235 u64 64),(R (R Z7237 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),Z4200,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1729,Z5233,Z1729,Z1729⟩,⟨Z2459,Z6394,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z171 68),Z3582,(R Z7465 u111 111),(R u68 Z171 68)⟩,⟨Z1129,(R Z4565 u106 106),Z1129,Z1129⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5397,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u56 Z2667 56),Z6694,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z392 1),Z3778,(R (R Z7684 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1312,(R (R Z4783 u14 14) u78 78),Z1312,Z1312⟩,⟨(R u56 Z2044 56),Z5696,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2789 117),Z6913,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z3986 u14 14) u78 78),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u15 Z713 15)⟩,⟨(R Z1498 u125 125),(R (R Z4901 u14 14) u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2241 u111 111),Z5990,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2977 121),Z7071,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,Z7278,(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4246,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,(R Z5274 u106 106),Z1787,Z1787⟩,⟨(R Z2502 u111 111),Z6470,(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨Z225,Z3635,(R (R Z7511 u64 64) u128 128),Z225⟩,⟨Z1163,Z4602,Z1163,Z1163⟩,⟨Z1950,Z5531,Z1950,Z1950⟩,⟨Z2701,Z6749,Z2701,Z2701⟩⟩,⟨⟨(R Z466 u14 14),Z3823,Z7746,(R Z466 u14 14)⟩,⟨Z1339,(R (R Z4819 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u117 Z2846 117),Z6940,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z758,(R (R (R Z4011 u14 14) u78 78) u106 106),Z758,Z758⟩,⟨(R u96 Z1541 96),Z5083,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2267,Z6114,Z2267,Z2267⟩,⟨(R u121 Z3027 121),Z7119,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,(R (R Z7331 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),Z4303,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1816,Z5306,Z1816,Z1816⟩,⟨Z2582,Z6550,Z2582,Z2582⟩⟩,⟨⟨Z304,Z3683,(R (R (R Z7565 u64 64) u111 111) u128 128),Z304⟩,⟨(R u56 Z1198 56),Z4702,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R u53 Z2729 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3859,(R (R Z7790 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u27 Z1366 27),(R (R Z4850 u14 14) u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2152,Z5799,Z2152,Z2152⟩,⟨(R u57 Z2921 57),Z6990,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z864,(R (R Z4040 u14 14) u78 78),Z864,Z864⟩,⟨Z1594,Z5136,Z1594,Z1594⟩,⟨(R u109 Z2330 109),Z6213,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3088,(R (R Z7162 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3542,(R (R Z7410 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1101,Z4418,Z1101,Z1101⟩,⟨(R u68 Z1854 68),Z5357,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z6638,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z351 4),Z3725,(R (R Z7617 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),(R (R Z4762 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2010,(R Z5665 u106 106),Z2010,Z2010⟩,⟨Z2753,Z6885,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z587 68),Z3882,(R Z7812 u111 111),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z4871 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2210,Z5851,Z2210,Z2210⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7021 u64 64) u128 128),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z913,Z4143,Z913,Z913⟩,⟨(R (R u96 Z1657 96) u128 128),Z5191,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2388,Z6322,Z2388,Z2388⟩,⟨(R Z3180 u64 64),Z7191,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3260 u111 111) u125 125) u128 128),Z7248,(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R Z4213 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,Z5252,Z1738,Z1738⟩,⟨Z2467,Z6406,Z2467,Z2467⟩⟩,⟨⟨Z175,Z3589,(R Z7471 u111 111),Z175⟩,⟨Z1137,(R Z4572 u106 106),Z1137,Z1137⟩,⟨Z1924,Z5403,Z1924,Z1924⟩,⟨(R u56 Z2672 56),(R (R Z6710 u64 64) u128 128),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z421 65),Z3784,Z7689,(R u65 Z421 65)⟩,⟨Z1319,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1319,Z1319⟩,⟨Z2052,Z5701,Z2052,Z2052⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6923,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z3994 u14 14) u78 78),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u15 Z717 15)⟩,⟨Z1507,Z5059,Z1507,Z1507⟩,⟨Z2245,Z6022,Z2245,Z2245⟩,⟨Z2999,(R (R Z7081 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R Z7287 u111 111),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z4258,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1792,Z5279,Z1792,Z1792⟩,⟨(R Z2506 u128 128),(R (R Z6490 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z251,Z3642,(R (R Z7521 u64 64) u128 128),Z251⟩,⟨Z1172,Z4619,Z1172,Z1172⟩,⟨Z1961,Z5536,Z1961,Z1961⟩,⟨(R Z2714 u120 120),(R Z6761 u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3829,(R Z7760 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1344 27),(R (R Z4824 u14 14) u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u121 Z2123 121),(R Z5758 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u56 Z2865 56),Z6957,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4016 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z5105 u106 106),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,⟨Z2275,Z6134,Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R Z7134 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3495,(R (R Z7361 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z4311,Z1076,Z1076⟩,⟨(R u4 Z1825 4),Z5328,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2598,(R (R Z6567 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R Z329 u79 79),Z3691,Z7576,(R Z329 u79 79)⟩,⟨(R u96 Z1216 96),Z4722,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1984,Z5576,Z1984,Z1984⟩,⟨(R u53 Z2736 53),(R Z6853 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3863,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z557 4)⟩,⟨(R u27 Z1403 27),(R (R Z4856 u14 14) u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2159,Z5804,Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z6999,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z887,(R (R Z4044 u14 14) u78 78),Z887,Z887⟩,⟨(R u96 Z1635 96),(R Z5151 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6221 u111 111),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3098,(R (R Z7172 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,(R (R Z7422 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1114,Z4494,Z1114,Z1114⟩,⟨(R u68 Z1862 68),Z5366,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,Z6654,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z365 68),Z3732,(R (R Z7632 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z4767 u14 14) u78 78),Z1288,Z1288⟩,⟨(R Z2024 u111 111),Z5673,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6895,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z595,Z3886,(R (R Z7822 u64 64) u128 128),Z595⟩,⟨Z1470,(R (R Z4883 u14 14) u78 78),Z1470,Z1470⟩,⟨Z2217,Z5860,Z2217,Z2217⟩,⟨(R u57 Z2949 57),(R (R Z7033 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z917,Z4162,Z917,Z917⟩,⟨(R u1 Z1666 1),(R Z5198 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u15 Z2408 15),(R Z6338 u111 111),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3203,Z7196,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,Z7260,(R u1 Z16 1)⟩,⟨(R u4 Z986 4),Z4218,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),Z5257,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2477 u64 64),Z6422,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3595,(R (R Z7478 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1154,(R Z4581 u106 106),Z1154,Z1154⟩,⟨Z1935,Z5417,Z1935,Z1935⟩,⟨Z2680,Z6725,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z428 65),Z3792,(R (R Z7726 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1328,(R (R Z4794 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2067,(R Z5715 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2818 53),(R Z6929 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4002 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1527 96),Z5071,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2249,Z6054,Z2249,Z2249⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7089,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R (R Z7292 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z4275 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1799,Z5292,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6513,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3651,(R Z7536 u111 111),(R Z275 u78 78)⟩,⟨Z1178,Z4682,Z1178,Z1178⟩,⟨Z1965,(R Z5542 u106 106),Z1965,Z1965⟩,⟨(R Z2718 u120 120),Z6781,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z3835,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u27 (R u15 Z512 15) 27)⟩,⟨(R u27 Z1352 27),(R (R Z4840 u14 14) u78 78),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2137,(R Z5774 u106 106),Z2137,Z2137⟩,⟨(R u56 Z2882 56),Z6969,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4025 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u15 Z1569 15),Z5113,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2287,(R (R Z6165 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3072,(R Z7142 u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3528,(R (R Z7376 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4385,Z1082,Z1082⟩,⟨(R u4 Z1833 4),Z5333,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,(R (R Z6597 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨Z334,Z3710,Z7582,Z334⟩,⟨Z1235,(R (R Z4751 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1998,Z5654,Z1998,Z1998⟩,⟨(R u117 Z2741 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3874,(R (R Z7802 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2189,Z5815,Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7007,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z895,(R (R Z4048 u14 14) u78 78),Z895,Z895⟩,⟨(R u96 Z1643 96),Z5173,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2360,Z6254,Z2360,Z2360⟩,⟨Z3102,Z7179,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3566,(R Z7441 u111 111),(R u68 Z163 68)⟩,⟨Z1119,(R Z4513 u106 106),Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R Z5373 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,(R (R Z6669 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z372 68),Z3758,Z7644,(R u68 Z372 68)⟩,⟨Z1294,(R (R Z4773 u14 14) u78 78),Z1294,Z1294⟩,⟨(R Z2028 u111 111),Z5678,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2761 53),Z6901,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z3935 u106 106),(R Z7834 u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1474,(R (R Z4888 u14 14) u78 78),Z1474,Z1474⟩,⟨Z2225,Z5867,Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z944,Z4166,Z944,Z944⟩,⟨(R u65 Z1694 65),Z5207,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨(R (R Z3207 u125 125) u128 128),Z7204,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z7269 u111 111),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),Z5265,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2493,(R (R Z6446 u64 64) u128 128),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z213 65),Z3603,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u65 Z213 65)⟩,⟨Z1158,(R Z4585 u106 106),Z1158,Z1158⟩,⟨Z1945,Z5525,Z1945,Z1945⟩,⟨Z2690,Z6734,Z2690,Z2690⟩⟩,⟨⟨Z440,Z3805,(R (R Z7732 u64 64) u128 128),Z440⟩,⟨Z1335,(R (R Z4814 u14 14) u78 78),Z1335,Z1335⟩,⟨(R Z2079 u120 120),Z5735,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2822 53),Z6935,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4007 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1533,Z5077,Z1533,Z1533⟩,⟨Z2258,Z6082,Z2258,Z2258⟩,⟨(R u57 Z3013 57),Z7098,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,Z7303,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z4289,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1808,Z5297,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6534,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3675,Z7542,(R Z280 u78 78)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨Z1971,Z5552,Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3841,(R (R Z7781 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R u27 Z1361 27),(R (R Z4846 u14 14) u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2143,(R Z5781 u106 106),Z2143,Z2143⟩,⟨(R u57 Z2914 57),Z6980,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4032 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1573 15),Z5131,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2292 u106 106),Z6190,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3076,(R (R Z7151 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3536,(R (R Z7391 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1090,Z4410,Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5352,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,(R (R Z6625 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u4 Z341 4),Z3718,(R (R Z7596 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4757 u14 14) u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2003,Z5660,Z2003,Z2003⟩,⟨(R u117 Z2747 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3878,(R (R Z7807 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R Z7013 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z903,Z4133,Z903,Z903⟩,⟨(R u96 Z1653 96),Z5182,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2371 u14 14) u45 45),Z6298,(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7184,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,(R Z7458 u111 111),(R u68 Z167 68)⟩,⟨Z1125,Z4545,Z1125,Z1125⟩,⟨(R u117 Z1903 117),Z5383,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2662,(R Z6678 u111 111),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z379 68),Z3762,(R (R Z7666 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1302,(R (R Z4778 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u56 Z2033 56),Z5691,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2785 117),Z6907,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z3980 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R u15 Z709 15)⟩,⟨Z1485,(R (R Z4893 u14 14) u78 78),Z1485,Z1485⟩,⟨(R Z2237 u111 111),Z5966,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2972,(R Z7050 u111 111),Z2972,Z2972⟩⟩,⟨⟨(R Z964 u91 91),Z4189,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1712,Z5226,Z1712,Z1712⟩,⟨Z2454,Z6370,Z2454,Z2454⟩,⟨Z3230,Z7217,Z3230,Z3230⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3237,Z7238,(R u1 Z7 1)⟩,⟨Z970,Z4206,Z970,Z970⟩,⟨Z1734,Z5234,Z1734,Z1734⟩,⟨Z2461,(R (R Z6398 u64 64) u128 128),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z172 68),Z3583,Z7466,(R u68 Z172 68)⟩,⟨Z1132,(R Z4566 u106 106),Z1132,Z1132⟩,⟨(R u117 Z1913 117),Z5398,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2668,(R (R Z6697 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z395 1),Z3780,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u1 Z395 1)⟩,⟨Z1313,(R (R Z4785 u14 14) u78 78),Z1313,Z1313⟩,⟨(R u56 Z2046 56),Z5697,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2805 u120 120),(R Z6914 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z3987 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R Z1499 u125 125),(R (R Z4902 u14 14) u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨(R u121 Z2979 121),Z7076,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R (R Z7282 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4248,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1788,(R Z5275 u106 106),Z1788,Z1788⟩,⟨(R (R Z2503 u111 111) u128 128),Z6474,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z228,Z3637,Z7513,Z228⟩,⟨Z1164,Z4613,Z1164,Z1164⟩,⟨Z1951,(R Z5532 u106 106),Z1951,Z1951⟩,⟨Z2706,Z6752,Z2706,Z2706⟩⟩,⟨⟨(R Z487 u78 78),Z3826,(R (R Z7747 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1340,(R (R Z4820 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u57 Z2086 57),(R Z5754 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2847 117),Z6942,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1551 u78 78),Z5087,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2268,Z6122,Z2268,Z2268⟩,⟨(R u121 Z3028 121),Z7120,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,Z7334,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),Z4305,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1817,Z5310,Z1817,Z1817⟩,⟨Z2583,Z6562,Z2583,Z2583⟩⟩,⟨⟨Z317,Z3684,(R (R Z7566 u64 64) u128 128),Z317⟩,⟨(R Z1203 u32 32),Z4704,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1976,Z5570,Z1976,Z1976⟩,⟨(R u53 Z2731 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3860,(R Z7791 u111 111),(R u4 Z551 4)⟩,⟨(R u27 Z1367 27),(R (R Z4852 u14 14) u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2154,Z5800,Z2154,Z2154⟩,⟨(R u57 Z2922 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z879,(R (R Z4041 u14 14) u78 78),Z879,Z879⟩,⟨(R (R Z1605 u79 79) u91 91),Z5137,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6214,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3092,(R (R Z7166 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3543,Z7412,(R u4 Z154 4)⟩,⟨Z1103,(R Z4473 u106 106),Z1103,Z1103⟩,⟨(R u68 Z1857 68),Z5358,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,(R Z6642 u111 111),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z352 4),Z3726,(R (R Z7622 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R Z4763 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2013,(R Z5667 u106 106),Z2013,Z2013⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6886,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z589 68),Z3883,(R (R Z7814 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1453,(R (R Z4873 u14 14) u78 78),Z1453,Z1453⟩,⟨Z2212,Z5852,Z2212,Z2212⟩,⟨Z2946,(R (R Z7026 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z914,(R Z4150 u106 106),Z914,Z914⟩,⟨(R (R u96 Z1658 96) u128 128),Z5192,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6326,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3181 u64 64),Z7192,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7254 u111 111),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4214 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1741,Z5253,Z1741,Z1741⟩,⟨Z2469,Z6410,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z176 1),Z3591,Z7472,(R u1 Z176 1)⟩,⟨Z1146,(R Z4577 u106 106),Z1146,Z1146⟩,⟨Z1926,Z5407,Z1926,Z1926⟩,⟨(R u56 Z2677 56),Z6715,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3786,(R (R Z7696 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z4790 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2058,Z5705,Z2058,Z2058⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6924,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z3995 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1509,Z5061,Z1509,Z1509⟩,⟨Z2246,(R (R Z6025 u64 64) u128 128),Z2246,Z2246⟩,⟨(R u57 Z3000 57),Z7086,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R (R Z7289 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4266,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1794,Z5282,Z1794,Z1794⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6494,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3644,Z7522,(R Z254 u14 14)⟩,⟨Z1175,Z4651,Z1175,Z1175⟩,⟨Z1962,Z5539,Z1962,Z1962⟩,⟨(R Z2715 u120 120),(R (R Z6763 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3830,(R (R Z7762 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u27 Z1346 27),(R (R Z4825 u14 14) u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u121 Z2125 121),(R Z5759 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u56 Z2878 56),(R (R Z6958 u64 64) u128 128),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4022 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u27 Z1566 27),Z5106,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2276,Z6142,Z2276,Z2276⟩,⟨(R Z3050 u91 91),(R (R Z7136 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3498,(R Z7367 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1077,Z4374,Z1077,Z1077⟩,⟨(R u4 Z1827 4),Z5329,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z6578,Z2600,Z2600⟩⟩,⟨⟨Z330,Z3696,(R (R Z7577 u64 64) u128 128),Z330⟩,⟨(R u96 Z1219 96),Z4726,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1986,Z5585,Z1986,Z1986⟩,⟨(R u117 Z2737 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3866,(R (R Z7796 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u27 Z1404 27),(R (R Z4857 u14 14) u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2160,Z5806,Z2160,Z2160⟩,⟨(R u57 Z2929 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z888,(R (R Z4045 u14 14) u78 78),Z888,Z888⟩,⟨(R u96 Z1637 96),(R Z5155 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z6222 u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R Z3099 u128 128),Z7173,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,Z7428,(R u68 Z160 68)⟩,⟨Z1115,Z4505,Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5368,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,Z6657,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z366 68),Z3746,Z7633,(R u68 Z366 68)⟩,⟨Z1289,(R (R Z4768 u14 14) u78 78),Z1289,Z1289⟩,⟨(R Z2025 u111 111),Z5674,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2758 53),(R Z6898 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z599,Z3906,(R Z7824 u111 111),Z599⟩,⟨Z1471,(R (R Z4884 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2219,Z5861,Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z926 27),Z4163,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u1 Z1668 1),Z5199,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2409,Z6342,Z2409,Z2409⟩,⟨Z3204,Z7198,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3337,(R Z7262 u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z4226,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,(R Z5258 u106 106),Z1761,Z1761⟩,⟨(R Z2478 u64 64),Z6426,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R (R Z7482 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1155,(R Z4582 u106 106),Z1155,Z1155⟩,⟨Z1937,Z5521,Z1937,Z1937⟩,⟨Z2681,Z6727,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R Z7727 u111 111),(R u65 Z430 65)⟩,⟨Z1329,(R (R Z4796 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2071,(R Z5716 u106 106),Z2071,Z2071⟩,⟨(R u53 Z2819 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4004 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1528 96),Z5072,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2253,Z6062,Z2253,Z2253⟩,⟨(R u57 Z3010 57),Z7090,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z7298,Z35⟩,⟨(R u53 Z1038 53),Z4277,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1802,Z5293,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3671,(R (R Z7538 u64 64) u128 128),(R Z276 u78 78)⟩,⟨Z1179,Z4683,Z1179,Z1179⟩,⟨Z1966,(R Z5544 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2721 53),Z6787,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z523,Z3837,(R (R Z7768 u64 64) u128 128),Z523⟩,⟨(R u27 Z1353 27),(R (R Z4842 u14 14) u78 78),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2138,(R Z5776 u106 106),Z2138,Z2138⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z6970 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4026 u14 14) u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z5114,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,⟨(R Z2289 u106 106),(R (R Z6166 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z7144 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3530,(R Z7380 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1084,Z4386,Z1084,Z1084⟩,⟨(R u4 Z1834 4),Z5337,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,(R (R Z6598 u64 64) u128 128),Z2607,Z2607⟩⟩,⟨⟨(R u4 Z335 4),Z3712,Z7586,(R u4 Z335 4)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z4752 u14 14) u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2000,Z5656,Z2000,Z2000⟩,⟨(R u117 Z2742 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3875,Z7803,(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2191,Z5816,Z2191,Z2191⟩,⟨(R u121 Z2934 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z897,Z4122,Z897,Z897⟩,⟨(R u96 Z1644 96),Z5176,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2362,Z6270,Z2362,Z2362⟩,⟨(R Z3103 u128 128),Z7180,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3568,(R (R Z7443 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1121,Z4517,Z1121,Z1121⟩,⟨(R u53 Z1883 53),(R Z5376 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2659,(R (R Z6670 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z373 68),Z3759,(R (R Z7651 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1296,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1296,Z1296⟩,⟨(R Z2029 u111 111),Z5679,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2762 53),Z6902,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z3977 u14 14) u78 78),Z7835,(R u15 Z706 15)⟩,⟨Z1476,(R (R Z4889 u14 14) u78 78),Z1476,Z1476⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R u57 Z2954 57),Z7042,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z947,Z4178,Z947,Z947⟩,⟨(R u65 Z1698 65),Z5223,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2419 15),Z6358,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7205,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7271 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z4242,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,Z5267,Z1765,Z1765⟩,⟨Z2495,Z6454,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z214 65),Z3613,(R (R Z7488 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1160,(R Z4586 u106 106),Z1160,Z1160⟩,⟨Z1947,Z5526,Z1947,Z1947⟩,⟨Z2694,Z6740,Z2694,Z2694⟩⟩,⟨⟨(R Z461 u14 14),Z3806,Z7736,(R Z461 u14 14)⟩,⟨Z1336,(R (R Z4815 u14 14) u78 78),Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z5737,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2843 117),Z6936,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4008 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1535,(R Z5078 u106 106),Z1535,Z1535⟩,⟨Z2259,Z6086,Z2259,Z2259⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7100,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3465,(R Z7304 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),Z4290,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1813,Z5298,Z1813,Z1813⟩,⟨Z2560,Z6538,Z2560,Z2560⟩⟩,⟨⟨Z281,Z3677,(R (R Z7545 u64 64) u128 128),Z281⟩,⟨(R u56 Z1186 56),Z4692,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z1972,Z5556,Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R (R Z6817 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3843,(R Z7784 u111 111),(R (R Z544 u79 79) u91 91)⟩,⟨(R u27 Z1362 27),(R (R Z4847 u14 14) u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2147,(R Z5786 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2917 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4037 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1581 96),Z5132,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2293,Z6194,Z2293,Z2293⟩,⟨(R Z3078 u64 64),(R Z7155 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3538,(R Z7392 u111 111),(R u4 Z149 4)⟩,⟨Z1093,Z4413,Z1093,Z1093⟩,⟨(R u68 Z1848 68),(R Z5353 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,(R (R Z6626 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z345 4),Z3719,Z7601,(R u4 Z345 4)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2004,Z5661,Z2004,Z2004⟩,⟨(R u117 Z2748 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3879,(R Z7809 u111 111),(R u68 Z581 68)⟩,⟨(R Z1444 u91 91),(R (R (R Z4867 u14 14) u78 78) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2198,Z5845,Z2198,Z2198⟩,⟨(R u121 Z2942 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z905,Z4134,Z905,Z905⟩,⟨(R (R u96 Z1654 96) u128 128),Z5184,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u109 Z2376 109),Z6302,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7185 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,(R (R Z7460 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1126,Z4546,Z1126,Z1126⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5384,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2663,Z6682,Z2663,Z2663⟩⟩,⟨⟨Z384,Z3763,(R (R Z7672 u64 64) u128 128),Z384⟩,⟨Z1305,(R (R Z4779 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u56 Z2036 56),Z5692,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2786 117),Z6909,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z3982 u14 14) u78 78),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u15 Z710 15)⟩,⟨(R Z1495 u125 125),(R (R Z4895 u14 14) u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2238 u111 111),Z5970,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2973 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z966,Z4190,Z966,Z966⟩,⟨Z1720,Z5228,Z1720,Z1720⟩,⟨Z2455,Z6378,Z2455,Z2455⟩,⟨(R Z3232 u64 64),Z7220,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7245 u111 111),(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z4209,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,Z5247,Z1735,Z1735⟩,⟨Z2463,Z6402,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z173 68),Z3585,(R (R Z7467 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1134,(R Z4567 u106 106),Z1134,Z1134⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5401,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2669,(R (R Z6698 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z415 65),Z3782,(R (R Z7687 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1314,(R (R Z4787 u14 14) u78 78),Z1314,Z1314⟩,⟨(R u56 Z2047 56),Z5699,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2806,(R (R Z6916 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z3988 u14 14) u78 78),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u15 Z715 15)⟩,⟨Z1500,(R (R Z4903 u14 14) u78 78),Z1500,Z1500⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨(R u121 Z2981 121),Z7077,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,(R Z7284 u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4249,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1789,(R Z5276 u106 106),Z1789,Z1789⟩,⟨(R (R Z2504 u111 111) u128 128),Z6478,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R Z249 u14 14),Z3639,Z7514,(R Z249 u14 14)⟩,⟨Z1165,Z4614,Z1165,Z1165⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨Z2707,Z6753,Z2707,Z2707⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3827,(R (R Z7753 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1342 27),(R (R Z4821 u14 14) u78 78),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R u57 Z2091 57),(R Z5755 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2848 117),(R Z6943 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4013 u14 14) u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1553,Z5103,Z1553,Z1553⟩,⟨Z2273,Z6126,Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R Z7127 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,(R (R Z7342 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4306,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1818,Z5311,Z1818,Z1818⟩,⟨Z2584,(R (R Z6565 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨Z323,Z3686,Z7567,Z323⟩,⟨(R u96 Z1210 96),Z4707,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1977,Z5571,Z1977,Z1977⟩,⟨(R u53 Z2732 53),Z6846,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3861,(R (R Z7793 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1394,(R (R Z4853 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2155,Z5801,Z2155,Z2155⟩,⟨(R u57 Z2926 57),Z6995,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z882,(R (R Z4042 u14 14) u78 78),Z882,Z882⟩,⟨(R u96 Z1633 96),Z5146,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6215,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3093,(R (R Z7169 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3546,Z7415,(R u4 Z156 4)⟩,⟨Z1105,Z4489,Z1105,Z1105⟩,⟨(R u68 Z1859 68),Z5362,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6646,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z353 4),Z3727,(R (R Z7626 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z4765 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2016,(R Z5669 u106 106),Z2016,Z2016⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6888,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z590 68),Z3884,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u68 Z590 68)⟩,⟨Z1455,(R (R Z4874 u14 14) u78 78),Z1455,Z1455⟩,⟨Z2213,Z5855,Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R Z7028 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z915,Z4154,Z915,Z915⟩,⟨Z1659,Z5194,Z1659,Z1659⟩,⟨Z2406,Z6330,Z2406,Z2406⟩,⟨(R Z3182 u64 64),Z7193,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3263 u111 111) u125 125),(R (R Z7256 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4216 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1744,Z5255,Z1744,Z1744⟩,⟨Z2472,Z6414,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z180 1),Z3593,(R (R Z7473 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1151,(R Z4578 u106 106),Z1151,Z1151⟩,⟨Z1928,Z5410,Z1928,Z1928⟩,⟨(R u56 Z2678 56),Z6716,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3787,(R (R Z7704 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1325,(R (R Z4792 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2061,Z5707,Z2061,Z2061⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6926,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z3996 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1518,Z5066,Z1518,Z1518⟩,⟨Z2247,(R (R Z6026 u64 64) u128 128),Z2247,Z2247⟩,⟨(R u57 Z3001 57),Z7087,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7290 u111 111),(R u65 Z32 65)⟩,⟨Z1023,Z4269,Z1023,Z1023⟩,⟨Z1796,Z5283,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z264,Z3645,Z7526,Z264⟩,⟨Z1176,Z4668,Z1176,Z1176⟩,⟨Z1963,Z5540,Z1963,Z1963⟩,⟨Z2716,(R Z6776 u111 111),Z2716,Z2716⟩⟩,⟨⟨Z493,Z3831,(R Z7763 u111 111),Z493⟩,⟨(R u27 Z1347 27),(R (R Z4838 u14 14) u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5772 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u56 Z2880 56) u64 64),Z6962,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4023 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u15 Z1567 15),Z5108,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2278,Z6146,Z2278,Z2278⟩,⟨Z3052,Z7137,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,Z7368,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,Z4378,Z1079,Z1079⟩,⟨(R u4 Z1828 4),(R Z5330 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,Z6581,Z2601,Z2601⟩⟩,⟨⟨(R Z332 u79 79),Z3707,Z7578,(R Z332 u79 79)⟩,⟨(R u96 Z1222 96),Z4727,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1990,Z5586,Z1990,Z1990⟩,⟨(R u117 Z2738 117),Z6861,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3868,Z7797,(R u4 Z561 4)⟩,⟨Z1410,(R (R Z4858 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2161,Z5809,Z2161,Z2161⟩,⟨(R u121 Z2930 121),Z7003,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z890,(R (R Z4046 u14 14) u78 78),Z890,Z890⟩,⟨(R u96 Z1638 96),(R Z5156 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2348,(R (R Z6230 u64 64) u128 128),Z2348,Z2348⟩,⟨(R Z3100 u128 128),Z7176,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,(R (R Z7433 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1116,Z4506,Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5371,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2648,(R Z6662 u111 111),Z2648,Z2648⟩⟩,⟨⟨(R u68 Z367 68),Z3749,Z7641,(R u68 Z367 68)⟩,⟨Z1290,(R (R Z4770 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2026,Z5675,Z2026,Z2026⟩,⟨(R u53 Z2759 53),Z6899,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u109 Z644 109),Z3930,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u109 Z644 109)⟩,⟨Z1472,(R (R Z4886 u14 14) u78 78),Z1472,Z1472⟩,⟨Z2223,Z5862,Z2223,Z2223⟩,⟨(R u57 Z2951 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z935 27),Z4164,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u65 Z1689 65),Z5201,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2410 15),(R (R Z6345 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7199 u111 111),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,Z7263,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z4229,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1762 u106 106),Z5261,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2480 u64 64),Z6430,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3601,(R Z7483 u111 111),(R u65 Z208 65)⟩,⟨Z1156,(R Z4583 u106 106),Z1156,Z1156⟩,⟨Z1939,(R Z5522 u106 106),Z1939,Z1939⟩,⟨(R u56 Z2683 56),(R (R Z6730 u64 64) u128 128),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3801,(R (R Z7729 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1330,(R (R Z4797 u14 14) u78 78),Z1330,Z1330⟩,⟨(R Z2077 u120 120),Z5718,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2820 53),Z6933,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4005 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1530 96),Z5074,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2254,Z6078,Z2254,Z2254⟩,⟨(R u57 Z3011 57),Z7091,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,Z7299,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),Z4278,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1803,Z5295,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6529 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z277,Z3672,Z7540,Z277⟩,⟨Z1180,Z4686,Z1180,Z1180⟩,⟨Z1968,(R Z5549 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2722 53),(R Z6790 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3839,Z7771,(R (R Z540 u79 79) u91 91)⟩,⟨(R u27 Z1355 27),(R (R Z4843 u14 14) u78 78),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2140,(R Z5777 u106 106),Z2140,Z2140⟩,⟨(R (R u56 Z2884 56) u64 64),Z6973,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4028 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u27 Z1571 27),Z5127,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2290 u106 106),Z6174,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3074 u64 64),Z7145,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3531,(R Z7385 u111 111),(R u4 Z145 4)⟩,⟨Z1087,Z4397,Z1087,Z1087⟩,⟨(R u4 Z1836 4),Z5338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z6606,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z339 4),Z3713,(R (R Z7587 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),(R (R Z4754 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2001,Z5657,Z2001,Z2001⟩,⟨(R u117 Z2744 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3876,(R Z7805 u111 111),(R u68 Z574 68)⟩,⟨(R u96 Z1433 96),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2193,Z5838,Z2193,Z2193⟩,⟨(R u121 Z2936 121),Z7009,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z899,Z4125,Z899,Z899⟩,⟨(R u96 Z1646 96),Z5177,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2365,(R (R Z6290 u64 64) u128 128),Z2365,Z2365⟩,⟨(R Z3104 u128 128),Z7181,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3569,(R Z7450 u111 111),(R u68 Z165 68)⟩,⟨Z1123,Z4529,Z1123,Z1123⟩,⟨(R u53 Z1887 53),(R Z5379 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2660,Z6673,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z377 68),Z3760,(R Z7657 u111 111),(R u68 Z377 68)⟩,⟨Z1299,(R (R Z4775 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z6904,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z3978 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R u15 Z707 15)⟩,⟨Z1479,(R (R Z4891 u14 14) u78 78),Z1479,Z1479⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R u57 Z2955 57),Z7047,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z950,Z4182,Z950,Z950⟩,⟨(R u65 Z1700 65),Z5224,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u15 Z2420 15),Z6362,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R Z3209 u125 125),(R (R Z7214 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,Z7276,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4244,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1770,(R Z5268 u106 106),Z1770,Z1770⟩,⟨Z2498,Z6462,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R (R Z7500 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1161,Z4597,Z1161,Z1161⟩,⟨Z1948,Z5529,Z1948,Z1948⟩,⟨Z2695,(R (R Z6747 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R Z462 u14 14),Z3808,(R Z7738 u111 111),(R Z462 u14 14)⟩,⟨Z1337,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1337,Z1337⟩,⟨(R Z2081 u120 120),Z5741,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2844 117),Z6937,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1537 96),Z5079,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2264,(R (R Z6098 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7108,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3467,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),Z4291,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1814,Z5302,Z1814,Z1814⟩,⟨Z2576,Z6542,Z2576,Z2576⟩⟩,⟨⟨(R u15 Z296 15),Z3680,(R (R Z7556 u64 64) u128 128),(R u15 Z296 15)⟩,⟨(R u56 Z1189 56),Z4698,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z1973,Z5557,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z6818,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3854,(R (R Z7786 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨(R u27 Z1363 27),(R (R Z4848 u14 14) u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2149,(R Z5787 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2918 57),Z6983,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4038 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1583 96),Z5133,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2294 u106 106),Z6206,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3086,(R (R Z7157 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3539,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u4 Z150 4)⟩,⟨Z1098,Z4414,Z1098,Z1098⟩,⟨(R u68 Z1851 68),Z5354,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6630,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R Z7602 u111 111),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),(R (R Z4759 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2007,Z5662,Z2007,Z2007⟩,⟨(R u117 Z2751 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3880,Z7810,(R u68 Z583 68)⟩,⟨Z1447,(R (R Z4869 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2200,Z5846,Z2200,Z2200⟩,⟨(R u121 Z2943 121),(R Z7019 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z908,Z4141,Z908,Z908⟩,⟨(R (R u96 Z1655 96) u128 128),Z5185,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u109 Z2377 109),Z6306,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,Z7186,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3577,Z7461,(R u68 Z169 68)⟩,⟨Z1127,Z4551,Z1127,Z1127⟩,⟨(R u117 Z1907 117),Z5387,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2665,(R (R Z6685 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z387,Z3775,(R (R Z7677 u64 64) u128 128),Z387⟩,⟨Z1310,(R (R Z4781 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u56 Z2038 56),Z5693,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2787 117),Z6910,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z3984 u14 14) u78 78),(R (R Z7842 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R Z1496 u125 125),(R (R Z4896 u14 14) u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R u121 Z2974 121),Z7053,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z967 u91 91),Z4197,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1723,Z5229,Z1723,Z1723⟩,⟨Z2456,Z6381,Z2456,Z2456⟩,⟨(R Z3233 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3259 u125 125) u128 128),(R (R Z7247 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z976 4),Z4210,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,Z5251,Z1736,Z1736⟩,⟨Z2465,Z6403,Z2465,Z2465⟩⟩,⟨⟨(R u68 Z174 68),Z3586,Z7468,(R u68 Z174 68)⟩,⟨Z1135,(R Z4570 u106 106),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5402,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u56 Z2671 56),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3783,Z7688,(R u65 Z418 65)⟩,⟨Z1316,(R (R Z4788 u14 14) u78 78),Z1316,Z1316⟩,⟨(R u56 Z2050 56),Z5700,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6917,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z3993 u14 14) u78 78),(R (R Z7851 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1505,Z5057,Z1505,Z1505⟩,⟨Z2244,(R Z6018 u111 111),Z2244,Z2244⟩,⟨(R Z2998 u106 106),(R Z7079 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7286 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4252,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1790,Z5278,Z1790,Z1790⟩,⟨(R (R Z2505 u111 111) u128 128),Z6486,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),Z3641,Z7517,(R Z250 u14 14)⟩,⟨Z1169,Z4617,Z1169,Z1169⟩,⟨Z1959,Z5535,Z1959,Z1959⟩,⟨(R Z2713 u120 120),Z6758,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z490 u106 106),Z3828,(R (R Z7758 u64 64) u128 128),(R Z490 u106 106)⟩,⟨(R u27 Z1343 27),(R (R Z4823 u14 14) u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5756 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2857 u120 120),(R (R Z6945 u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4014 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u27 Z1564 27),Z5104,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2274,Z6130,Z2274,Z2274⟩,⟨(R u121 Z3037 121),Z7128,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3493,(R (R Z7352 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4309,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1822 4),Z5312,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,(R (R Z6566 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R Z328 u79 79),Z3690,(R Z7575 u111 111),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),Z4721,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1982,Z5575,Z1982,Z1982⟩,⟨(R u53 Z2735 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3862,(R Z7794 u111 111),(R u4 Z555 4)⟩,⟨(R u27 Z1398 27),(R (R Z4854 u14 14) u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,⟨(R u57 Z2927 57),(R Z6998 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z885,(R (R Z4043 u14 14) u78 78),Z885,Z885⟩,⟨(R u96 Z1634 96),(R Z5150 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6218,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3094,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z7417,(R u4 Z157 4)⟩,⟨Z1110,Z4490,Z1110,Z1110⟩,⟨(R u68 Z1860 68),(R Z5363 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,(R (R Z6650 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z361 68),Z3729,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),(R (R Z4766 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2022,(R Z5671 u106 106),Z2022,Z2022⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6893,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z592 68),Z3885,(R (R Z7817 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1469,(R (R Z4875 u14 14) u78 78),Z1469,Z1469⟩,⟨Z2215,Z5856,Z2215,Z2215⟩,⟨(R u57 Z2948 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z916,Z4161,Z916,Z916⟩,⟨(R u1 Z1663 1),Z5196,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z6334,Z2407,Z2407⟩,⟨Z3183,Z7194,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,Z7259,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4217,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1750,Z5256,Z1750,Z1750⟩,⟨(R Z2475 u64 64),Z6418,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3594,(R Z7476 u111 111),(R u65 Z202 65)⟩,⟨Z1153,(R Z4579 u106 106),Z1153,Z1153⟩,⟨Z1931,Z5411,Z1931,Z1931⟩,⟨(R u56 Z2679 56),Z6719,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3789,(R (R Z7711 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1326,(R (R Z4793 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2065,(R Z5708 u106 106),Z2065,Z2065⟩,⟨(R u53 Z2817 53),Z6928,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4001 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5068,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2248,Z6042,Z2248,Z2248⟩,⟨(R u57 Z3002 57),Z7088,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4274 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1797,Z5284,Z1797,Z1797⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6510,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z270,Z3647,(R (R Z7530 u64 64) u128 128),Z270⟩,⟨Z1177,Z4674,Z1177,Z1177⟩,⟨Z1964,Z5541,Z1964,Z1964⟩,⟨(R Z2717 u120 120),(R (R Z6778 u64 64) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u27 (R u15 Z505 15) 27),Z3833,(R (R Z7765 u64 64) u128 128),(R u27 (R u15 Z505 15) 27)⟩,⟨(R u27 Z1349 27),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5773 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z6968 u111 111),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z811,(R (R Z4024 u14 14) u78 78),Z811,Z811⟩,⟨Z1568,Z5112,Z1568,Z1568⟩,⟨Z2285,Z6162,Z2285,Z2285⟩,⟨Z3066,Z7140,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3505,(R (R Z7369 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1081,(R Z4382 u106 106),Z1081,Z1081⟩,⟨(R u4 Z1831 4),Z5331,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z6594,Z2602,Z2602⟩⟩,⟨⟨(R Z333 u79 79),Z3708,Z7579,(R Z333 u79 79)⟩,⟨(R Z1231 u120 120),Z4729,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1995,(R Z5653 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2740 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3873,(R Z7800 u111 111),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),(R (R (R Z4859 u14 14) u78 78) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2162,Z5814,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R Z7006 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z891,(R (R Z4047 u14 14) u78 78),Z891,Z891⟩,⟨(R u96 Z1640 96),Z5163,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2359,Z6234,Z2359,Z2359⟩,⟨(R Z3101 u128 128),Z7178,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3564,Z7436,(R u68 Z162 68)⟩,⟨Z1118,Z4508,Z1118,Z1118⟩,⟨Z1871,Z5372,Z1871,Z1871⟩,⟨Z2649,Z6666,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3756,(R (R Z7642 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1291,(R (R Z4772 u14 14) u78 78),Z1291,Z1291⟩,⟨(R Z2027 u111 111),Z5677,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2760 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u109 Z645 109),(R Z3934 u106 106),(R (R Z7832 u64 64) u128 128),(R u109 Z645 109)⟩,⟨Z1473,(R (R Z4887 u14 14) u78 78),Z1473,Z1473⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨(R u57 Z2952 57),Z7037,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z940,Z4165,Z940,Z940⟩,⟨(R u65 Z1692 65),Z5205,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2411 15),(R (R Z6346 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R (R Z7264 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4230,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1763 u106 106),Z5263,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2491,Z6442,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z212 65),Z3602,(R (R Z7485 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1157,(R Z4584 u106 106),Z1157,Z1157⟩,⟨Z1942,Z5523,Z1942,Z1942⟩,⟨(R u56 Z2684 56),Z6733,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨Z436,Z3803,(R (R (R Z7731 u64 64) u111 111) u128 128),Z436⟩,⟨Z1334,(R (R Z4798 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2078,Z5723,Z2078,Z2078⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4006 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1531,Z5076,Z1531,Z1531⟩,⟨Z2256,Z6081,Z2256,Z2256⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7094 u64 64) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,Z7301,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),Z4288,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1805,Z5296,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3674,Z7541,(R Z279 u78 78)⟩,⟨Z1181,Z4689,Z1181,Z1181⟩,⟨Z1970,(R Z5550 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2723 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3840,(R (R Z7775 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u27 Z1358 27),(R (R Z4844 u14 14) u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2141,(R Z5780 u106 106),Z2141,Z2141⟩,⟨(R (R u56 Z2885 56) u64 64),(R Z6979 u111 111),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4029 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z5129,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,⟨(R Z2291 u106 106),Z6186,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3075 u64 64),(R Z7149 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3534,(R (R Z7387 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1088,Z4398,Z1088,Z1088⟩,⟨(R u4 Z1837 4),Z5339,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,Z6622,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z340 4),Z3716,Z7588,(R u4 Z340 4)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z4756 u14 14) u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2002,Z5658,Z2002,Z2002⟩,⟨(R u117 Z2745 117),(R Z6878 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3877,Z7806,(R u68 Z577 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2194,Z5842,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7010,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z901,Z4126,Z901,Z901⟩,⟨(R u96 Z1649 96),Z5181,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2370 u14 14) u45 45),Z6294,(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7182,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3570,(R (R Z7452 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1124,Z4543,Z1124,Z1124⟩,⟨(R u117 Z1900 117),(R Z5380 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2661,Z6674,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z378 68),Z3761,(R (R Z7659 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1300,(R (R Z4777 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2032,Z5688,Z2032,Z2032⟩,⟨(R u117 Z2784 117),Z6906,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z3979 u14 14) u78 78),(R Z7837 u111 111),(R u15 Z708 15)⟩,⟨Z1481,(R (R Z4892 u14 14) u78 78),Z1481,Z1481⟩,⟨(R Z2236 u111 111),Z5962,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2956 57),Z7048,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z956,Z4185,Z956,Z956⟩,⟨Z1706,(R Z5225 u106 106),Z1706,Z1706⟩,⟨(R u15 Z2421 15),Z6366,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3211,Z7216,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R (R Z7277 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z4245,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,(R Z5272 u106 106),Z1782,Z1782⟩,⟨(R (R Z2501 u111 111) u128 128),Z6466,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3633,Z7501,(R u65 Z219 65)⟩,⟨Z1162,Z4599,Z1162,Z1162⟩,⟨Z1949,Z5530,Z1949,Z1949⟩,⟨Z2700,Z6748,Z2700,Z2700⟩⟩,⟨⟨Z464,Z3809,(R (R Z7740 u64 64) u128 128),Z464⟩,⟨Z1338,(R (R Z4817 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2082 u120 120),Z5750,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2845 117),Z6938,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1539 96),Z5081,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2266,Z6102,Z2266,Z2266⟩,⟨(R u121 Z3026 121),(R (R Z7117 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),Z4294,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1815,Z5304,Z1815,Z1815⟩,⟨Z2581,Z6546,Z2581,Z2581⟩⟩,⟨⟨(R u15 Z301 15),Z3682,(R (R Z7560 u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u56 Z1192 56),Z4700,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z1974,Z5558,Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z6823,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3858,(R Z7788 u111 111),Z546⟩,⟨(R u27 Z1364 27),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R Z6989 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,(R (R Z4039 u14 14) u78 78),Z859,Z859⟩,⟨(R u96 Z1588 96),Z5135,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u109 Z2328 109),Z6210,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3087,(R Z7160 u111 111),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3540,(R (R Z7397 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1099,Z4417,Z1099,Z1099⟩,⟨(R u68 Z1853 68),Z5356,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6634,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z347 4),Z3722,(R (R Z7604 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),(R (R Z4761 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2009,(R Z5663 u106 106),Z2009,Z2009⟩,⟨(R (R u117 Z2752 117) u125 125),Z6884,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),Z3881,(R (R Z7811 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1449,(R (R Z4870 u14 14) u78 78),Z1449,Z1449⟩,⟨Z2207,Z5850,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7020,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z911,Z4142,Z911,Z911⟩,⟨(R (R u96 Z1656 96) u128 128),Z5186,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u109 Z2382 109),Z6310,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3179 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3579,Z7462,(R u68 Z170 68)⟩,⟨Z1128,(R Z4553 u106 106),Z1128,Z1128⟩,⟨(R u117 Z1909 117),Z5388,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,(R (R Z6686 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),Z3776,(R (R Z7681 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1311,(R (R Z4782 u14 14) u78 78),Z1311,Z1311⟩,⟨(R u56 Z2040 56),Z5695,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2788 117),Z6911,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z3985 u14 14) u78 78),(R (R Z7845 u64 64) u128 128),(R u15 Z712 15)⟩,⟨(R Z1497 u125 125),(R (R Z4897 u14 14) u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2240 u111 111),Z5978,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2976 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z968 u91 91),Z4198,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1726,Z5232,Z1726,Z1726⟩,⟨Z2458,Z6382,Z2458,Z2458⟩,⟨(R Z3234 u64 64),Z7229,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41322 ok41322)
