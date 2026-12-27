import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37169 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 6789194530728616263694) (lf 90117)) (node (lf 127005875314855) (lf 927843786880041018) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489772093574) (lf 102260219002924) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 1026938369496236116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187973) (lf 3318163) (lf 1153018271696814102) (lf 1187973)) (node (lf 131953274978448) (lf 131950455947348) (lf 131953274978448) (lf 131953274978448)) (node (lf 1071970524325265550) (lf 139646433132590) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194319) (lf 1022405085738827788) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 12214902838) (lf 6936768495413189017636) (lf 1204243)) (node (lf 105015642742935) (lf 15301640236) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 9371981916323250487348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 846764697520144416) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 138547525812268) (lf 1153024871048380472) (lf 12550627467)) (node (lf 34638576148527) (lf 117661569302606) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612367) (lf 9298185936127558189114) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 140752723607612) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 3391803) (lf 1153030365788028942) (lf 1597573)) (node (lf 7046832169) (lf 112155823800327) (lf 7046832169) (lf 7046832169)) (node (lf 118760746303684) (lf 1080977167783411756) (lf 118760746303684) (lf 118760746303684)) (node (lf 811051) (lf 1135032458745249876) (lf 811051) (lf 811051))) (node (node (lf 1812062219) (lf 3309929) (lf 6789194537325686030362) (lf 1812062219)) (node (lf 1482805) (lf 1080983766396960858) (lf 1482805) (lf 1482805)) (node (lf 12396716473472877395984) (lf 1144046255204073518) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 958547) (lf 1022408384407977998) (lf 958547) (lf 958547))) (node (node (lf 46732801155093) (lf 14630838362) (lf 6789194543922755797030) (lf 46732801155093)) (node (lf 101717107974297) (lf 16107044910) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 8265069186607118663734) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 1022435873675477028) (lf 1024123) (lf 1024123))) (node (node (lf 846764701211852940) (lf 125353251864622) (lf 8191246184813662093372) (lf 846764701211852940)) (node (lf 4228259873) (lf 125358687682646) (lf 4228259873) (lf 4228259873)) (node (lf 6510288929) (lf 8265105227498765598796) (lf 6510288929) (lf 6510288929)) (node (lf 3195149) (lf 1022439175700070488) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3342661) (lf 7231862348601457147924) (lf 565253)) (node (lf 26941055131661) (lf 1080976069681348684) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996997) (lf 1144039658134208556) (lf 5167996997) (lf 5167996997)) (node (lf 1663147) (lf 9371981935014948159574) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270128132100) (lf 3539315) (lf 7010555469509138186272) (lf 9887797121270128132100)) (node (lf 101716973625493) (lf 1035953267547095140) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 918833285667848244) (lf 5704818709) (lf 5704818709)) (node (lf 2056419) (lf 846758100450377748) (lf 2056419) (lf 2056419))) (node (node (lf 963870386017198214) (lf 17046741118) (lf 1153030367398641702) (lf 963870386017198214)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107603021) (lf 9298194941127789690934) (lf 6107603021) (lf 6107603021)) (node (lf 1153060609606910140) (lf 1130506872374657072) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11476967587) (lf 981883683873701940) (lf 1153030369411907652) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 126459138850916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 9371981929517390020684) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 8191093036038052151308) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598023) (lf 3424599) (lf 7305766418486741418004) (lf 598023)) (node (lf 91277957943850287122169894) (lf 1026933971449659397) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 112155823800366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980484325) (lf 8855473106447699329120) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973581) (lf 3506559) (lf 846764697855688736) (lf 1140973581)) (node (lf 30239992635415) (lf 1144046255673950320) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881991) (lf 8412679166894570913844) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 1022439171270885398) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 9060384812) (lf 7969849220534656024624) (lf 14563877015)) (node (lf 4094074925) (lf 125356808634426) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701911) (lf 9298086856935755857978) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106302) (lf 1022424879901212728) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905424130211) (lf 918834388602028086) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878649892996) (lf 123151745138732) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1062975421309026468) (lf 8412697195586731589710) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178789) (lf 7010429358823966933006) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155655) (lf 3309873) (lf 7305703364793423233038) (lf 155655)) (node (lf 8486322021408760414342) (lf 1026922976333217797) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 598087) (lf 1144016568389681196) (lf 598087) (lf 598087)) (node (lf 62129454227497) (lf 1144031961552699476) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1253521) (lf 3391845) (lf 1153022669743390742) (lf 1253521)) (node (lf 3959857203) (lf 139646433132549) (lf 3959857203) (lf 3959857203)) (node (lf 7583948877) (lf 1026940568519524398) (lf 7583948877) (lf 7583948877)) (node (lf 1144046262788341966) (lf 1022418279878557708) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10134659219) (lf 12483354682) (lf 792723701350400036) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 17046683692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 7600896327959819272246) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001657) (lf 1022425977802244128) (lf 17249001657) (lf 17249001657))) (node (node (lf 120409073868939) (lf 98964972404782) (lf 999900279326097464) (lf 120409073868939)) (node (lf 140200551866551) (lf 138552290541646) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621479638) (lf 7896134317226884448332) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3416479) (lf 1022435875420307518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3522875) (lf 140747018665998) (lf 1597575)) (node (lf 12416524455) (lf 963882479503720524) (lf 12416524455) (lf 12416524455)) (node (lf 6107553867) (lf 131948912214060) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 1135039055815114836) (lf 1941731) (lf 1941731))) (node (node (lf 10403029131) (lf 3457387) (lf 1153024869035114522) (lf 10403029131)) (node (lf 33538661720085) (lf 1026943867054456839) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 8486322028001467220020) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 1022424877082640398) (lf 974899) (lf 974899))) (node (node (lf 10182981059645284720644) (lf 15301910628) (lf 6936804525309719674918) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 102266661453876) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 1144014369366638646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072827) (lf 846767996055027750) (lf 2072827) (lf 2072827))) (node (node (lf 103364428988556) (lf 138547391594542) (lf 999902478349353020) (lf 103364428988556)) (node (lf 3825606689) (lf 139652339056726) (lf 3825606689) (lf 3825606689)) (node (lf 123710025179297) (lf 8486484170782192386124) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326221) (lf 5903597691702104670220) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3260743) (lf 7010555462912068419604) (lf 1613957)) (node (lf 33538124849165) (lf 1144026463994478597) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996941) (lf 1144052852273938476) (lf 5167996941) (lf 5167996941)) (node (lf 8389533805) (lf 8855446081551400173658) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 3219847) (lf 8191147090228696973344) (lf 13758505101)) (node (lf 6936804533563976614036) (lf 1135032459349426276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 8855355988668131672116) (lf 52232775721031) (lf 52232775721031)) (node (lf 9224480056518695862450) (lf 1022435872601735188) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797335) (lf 98964972404780) (lf 8191183127821809025072) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 123157516910646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402709) (lf 7600977394952135344186) (lf 8389402709) (lf 8389402709)) (node (lf 14093884496544902529086) (lf 882802292242808880) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013887651) (lf 1026919680013271092) (lf 1153043563685855302) (lf 12013887651)) (node (lf 55531042086981) (lf 131956831289446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 963883575726997582) (lf 1876069) (lf 1876069)) (node (lf 3326231) (lf 7231916387398939181068) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3211609) (lf 6493974572352735019030) (lf 204817)) (node (lf 3288719405) (lf 1135020364855738446) (lf 3288719405) (lf 3288719405)) (node (lf 5302214671) (lf 113255335444526) (lf 5302214671) (lf 5302214671)) (node (lf 7584211047) (lf 9372026976508780085344) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 98965106622469) (lf 855771897110446112) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 1144052852273938439) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441649815) (lf 8486484157588052852788) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1022407285701640218) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 119855827861548) (lf 882802290967740464) (lf 12416458905)) (node (lf 12685107381) (lf 139650460008506) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 1080966172667183162) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067261) (lf 855787289937690684) (lf 17249067261) (lf 17249067261))) (node (node (lf 1026913085091496068) (lf 100064618512438) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 918833285130780716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427989127207) (lf 9371927887421373104206) (lf 65427989127207) (lf 65427989127207)) (node (lf 3309861) (lf 7305586271203111387150) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 1153018271159943182) (lf 548875)) (node (lf 2751782949) (lf 1080966174076698682) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1008918473160097836) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960214593576) (lf 1135026961187029076) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1646745) (lf 3539301) (lf 8191201127926667378710) (lf 1646745)) (node (lf 12148170915) (lf 1008923973335646294) (lf 12148170915) (lf 12148170915)) (node (lf 7583948817) (lf 1080987063388209198) (lf 7583948817) (lf 7583948817)) (node (lf 140753663541484) (lf 1022425976460066828) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403111059) (lf 688133) (lf 7010609514903689986084) (lf 10403111059)) (node (lf 1515577) (lf 13690830894) (lf 1515577) (lf 1515577)) (node (lf 12691792317210304249880) (lf 9371783759039157452854) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443449529) (lf 140752723378208) (lf 16443449529) (lf 16443449529))) (node (node (lf 12684894363) (lf 113258623778862) (lf 7969849227131725791292) (lf 12684894363)) (node (lf 17047216314) (lf 15033172052) (lf 17047216314) (lf 17047216314)) (node (lf 1843297) (lf 9371873843126332932172) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 1022435875822960708) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3473729) (lf 6051252713483388846100) (lf 1335443)) (node (lf 828759099802173604) (lf 1008918475777507404) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14698520779) (lf 1008926169741606956) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 8855419057754612645974) (lf 1958115) (lf 1958115))) (node (node (lf 11476787339) (lf 3441009) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 103916265447603) (lf 1080987063388209157) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 837768492375031860) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 124804100063246) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 16107044869) (lf 1153022670817132582) (lf 1237015)) (node (lf 32439015923739) (lf 119858847760436) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868874) (lf 8265123229802647207990) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 1022425978204897318) (lf 2072701) (lf 2072701))) (node (node (lf 1297089471455625232) (lf 819754097288069172) (lf 1153029269497610302) (lf 1297089471455625232)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 123709958062240) (lf 8412724216084984234060) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3178833) (lf 7010591491709087449108) (lf 319495)) (node (lf 90673421184014633310388236) (lf 113258623828046) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 630797) (lf 1080962874132037678) (lf 630797) (lf 630797)) (node (lf 7315693645) (lf 9371972930014716657754) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 3441021) (lf 7010591498306157215776) (lf 9961593089371192508422)) (node (lf 9002857884217955877012) (lf 1080990363332509798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 8855364995867386429492) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 1022408384944848918) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 102263507337260) (lf 7231970450385677025328) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846489043028) (lf 8412634134196832010298) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 141304358953183) (lf 124806381764656) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528357404707) (lf 1035926879402246196) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681115943860034904068) (lf 139654083887216) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 64328208785445) (lf 1135020364117213262) (lf 64328208785445) (lf 64328208785445)) (node (lf 3277083) (lf 7010609501709550452748) (lf 3277083) (lf 3277083)))) (node (node (node (lf 598041) (lf 3359067) (lf 1153009475603660822) (lf 598041)) (node (lf 3288703017) (lf 119852807913477) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 1135020364117164078) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523735143) (lf 9372081021903331885156) (lf 8523735143) (lf 8523735143))) (node (node (lf 270353) (lf 360453) (lf 8191327234213792120864) (lf 270353)) (node (lf 105015777091751) (lf 12214255660) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 8486511179185817124916) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1022424877887946778) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738707987) (lf 125351036813317) (lf 1153030368069730352) (lf 50031738707987)) (node (lf 138551150198964) (lf 119860458373196) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025195735) (lf 9298122885732774887482) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249067233) (lf 891816086956720188) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368103) (lf 1035927978779656246) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 1008905279020367916) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563297027211302) (lf 9298167932724164952142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 6936696425724523053070) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 7305766415188206534670) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 927853682350473292) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 981897974504865836) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 1080987063388209236) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3178857) (lf 1153043560464629782) (lf 1006739467)) (node (lf 12282388627) (lf 1008926172358901850) (lf 12282388627) (lf 12282388627)) (node (lf 7584096329) (lf 1135032458745249838) (lf 7584096329) (lf 7584096329)) (node (lf 140753663541424) (lf 140752723214348) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161240211) (lf 14362001413) (lf 7969849213937586257956) (lf 14161240211)) (node (lf 3825655833) (lf 14630469678) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 9371864823832450269238) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913395896) (lf 846766896543399972) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10805747853) (lf 117656670355502) (lf 7969876248729490063420) (lf 10805747853)) (node (lf 4228358193) (lf 16912449620) (lf 4228358193) (lf 4228358193)) (node (lf 6510338137) (lf 1035940071327039564) (lf 6510338137) (lf 6510338137)) (node (lf 3260681) (lf 1022435875957178438) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3195205) (lf 720657311219318804) (lf 1089541)) (node (lf 3959808043) (lf 1026932874287022156) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1035951066443415596) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 8855446079352376918102) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 7969741125347505913888) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 1135030260460388448) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385285) (lf 8855274923874838855732) (lf 5973385285) (lf 5973385285)) (node (lf 2007219) (lf 1022405086275698708) (lf 2007219) (lf 2007219))) (node (node (lf 118209782145171) (lf 16912523388) (lf 7231979452087373643814) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 131953475846196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 8486511180285328752694) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 1022418282294476848) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1335331) (lf 918833285130780679) (lf 1153040264614051902) (lf 1335331)) (node (lf 14161584323) (lf 126458870415456) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 9371954907919625748556) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 6936651388628737638412) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3342673) (lf 7969840197942238478356) (lf 1368199)) (node (lf 34637904994343) (lf 981897977390645326) (lf 34637904994343) (lf 34637904994343)) (node (lf 129756131049668) (lf 1080963973643681838) (lf 129756131049668) (lf 129756131049668)) (node (lf 7315497005) (lf 9372081016405773746266) (lf 7315497005) (lf 7315497005))) (node (node (lf 927820697673220230) (lf 3383707) (lf 1153022670414479392) (lf 927820697673220230)) (node (lf 34638441930791) (lf 1144040758115811430) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 1135006070466052148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072821) (lf 1022420479572934678) (lf 2072821) (lf 2072821))) (node (node (lf 5973155865) (lf 112159246352428) (lf 846773493948710960) (lf 5973155865)) (node (lf 8389107771) (lf 12482936890) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034775) (lf 8043708259921224646714) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358756543) (lf 140754334122032) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414891845003001860) (lf 1144013270325116980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 113254932529196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076771388835266596) (lf 8855401038958056620110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 1153025967607234572) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3342685) (lf 6936768487716607623190) (lf 1187975)) (node (lf 11879645328) (lf 125353251864660) (lf 11879645328) (lf 11879645328)) (node (lf 131406606491847) (lf 123151745450030) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735087) (lf 1022395190134030348) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 1089582) (lf 6789149506826970382372) (lf 11879456911)) (node (lf 135802102669479) (lf 688172) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8855464075059188760628) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023607) (lf 1022407286104293408) (lf 2023607) (lf 2023607))) (node (node (lf 1270064576834265106) (lf 131950321729580) (lf 140749300367408) (lf 1270064576834265106)) (node (lf 8523341883) (lf 131955086458956) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 9371927876426256826426) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224686305) (lf 999902478013808700) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88859811120682653817520134) (lf 1144014369836744758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 918834384642424876) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365720846502) (lf 9298194954321929224270) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391789) (lf 1153011674090078222) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 6936768483318561112078) (lf 155653)) (node (lf 127005875298467) (lf 102260219002885) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 981886979388424236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 1035945568885194836) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1253509) (lf 3342687) (lf 6936804516513626652694) (lf 1253509)) (node (lf 131953274978448) (lf 138547391594580) (lf 131953274978448) (lf 131953274978448)) (node (lf 1071978770998050958) (lf 1080981565829988398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17114718439) (lf 1022407284762116108) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 12214919222) (lf 7010555471708161441828) (lf 1543675923)) (node (lf 135801968320663) (lf 15435874348) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 9372026952319524274228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 1022420480244023328) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 139646432804869) (lf 8191210153817619808312) (lf 14698111115)) (node (lf 69823216705591) (lf 119860592590926) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579599) (lf 9371972912422530613306) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195139) (lf 140750105829436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138823) (lf 3440955) (lf 8191327224318187470862) (lf 1138823)) (node (lf 7046897705) (lf 112159246417996) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 117653516222508) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1144039658134208596) (lf 614443) (lf 614443))) (node (node (lf 2885804043) (lf 3342697) (lf 6936768489915630878746) (lf 2885804043)) (node (lf 33538930286629) (lf 1135026961925505114) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716473472743178256) (lf 1144052852273938478) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 958515) (lf 1022413881966198798) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 15033475168) (lf 6936768496512700645414) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 16912449582) (lf 12416639157) (lf 12416639157)) (node (lf 6376087579) (lf 9298086854736732602422) (lf 6376087579) (lf 6376087579)) (node (lf 1040507) (lf 124805576458276) (lf 1040507) (lf 1040507))) (node (node (lf 87971266199692) (lf 126452763508782) (lf 1153030368875036732) (lf 87971266199692)) (node (lf 4094107697) (lf 126458199326806) (lf 4094107697) (lf 4094107697)) (node (lf 794657) (lf 8855401037858544992332) (lf 794657) (lf 794657)) (node (lf 3244301) (lf 124809066119256) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3162439) (lf 738671709728833556) (lf 1155205)) (node (lf 33538393350181) (lf 1080976069815566412) (lf 33538393350181) (lf 33538393350181)) (node (lf 630859) (lf 1144040757645852716) (lf 630859) (lf 630859)) (node (lf 9224444023323630321834) (lf 9372081014206750490710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 7231916398394055458848) (lf 9887797121270329483268)) (node (lf 134702591025317) (lf 1080989262411497477) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 8265060178308352278580) (lf 7852433429) (lf 7852433429)) (node (lf 1859795) (lf 1022420479438716948) (lf 1859795) (lf 1859795))) (node (node (lf 963870385950048390) (lf 17046757502) (lf 6936804530807277813808) (lf 963870385950048390)) (node (lf 103916399648923) (lf 113261912113206) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389353557) (lf 9371981917422762115126) (lf 8389353557) (lf 8389353557)) (node (lf 1139548161054703804) (lf 855780692867924016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013838499) (lf 1008905279020367877) (lf 140750642544708) (lf 12013838499)) (node (lf 1613893) (lf 131956697071716) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 9298239989218691383372) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 1153011673955860492) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139269) (lf 3473751) (lf 7969849205141493235732) (lf 139269)) (node (lf 91277957943850287122169870) (lf 1035941173053407310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129756131000460) (lf 1008918473160097838) (lf 129756131000460) (lf 129756131000460)) (node (lf 15906676941) (lf 9298194964217533874272) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731791) (lf 3539327) (lf 1153024869437767712) (lf 2214731791)) (node (lf 34638307581975) (lf 1144046255204073479) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653084887) (lf 9298122882434240004148) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 124804636934166) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 117653515894789) (lf 8191210149419573297200) (lf 10805780629)) (node (lf 8389107765) (lf 126456320278586) (lf 8389107765) (lf 8389107765)) (node (lf 69825498701903) (lf 963872580610719802) (lf 69825498701903) (lf 69825498701903)) (node (lf 9445881521099733975230) (lf 1022439173552586808) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229436579) (lf 927841587856785462) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 138546786975788) (lf 1630279) (lf 1630279)) (node (lf 1099004218327990436) (lf 8486484171881704013902) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195173) (lf 1153002877996924942) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 7969786151448175050766) (lf 548871)) (node (lf 1035927981128999046) (lf 1026922978548154426) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286983) (lf 927853678659469356) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 1008926169741606996) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1384593) (lf 3424613) (lf 7010609507207108591638) (lf 1384593)) (node (lf 3959873587) (lf 139646903238740) (lf 3959873587) (lf 3959873587)) (node (lf 7583948873) (lf 1080983764853276718) (lf 7583948873) (lf 7583948873)) (node (lf 1974385) (lf 846753702403866636) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 13691297868) (lf 1153018272636338212) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 12080021550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103971162662587912732344344) (lf 837769591886659638) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577667257) (lf 1022435873407041568) (lf 16577667257) (lf 16577667257))) (node (node (lf 981886983751221386) (lf 100064484048942) (lf 1153043562746331192) (lf 981886983751221386)) (node (lf 12819316918) (lf 139651802185806) (lf 12819316918) (lf 12819316918)) (node (lf 1144037465621479630) (lf 8043708269816829296716) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3482023) (lf 124807321288766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3350935) (lf 5903633724897170210836) (lf 1204363)) (node (lf 11879653541) (lf 981896877879017548) (lf 11879653541) (lf 11879653541)) (node (lf 99739700883462732043010058) (lf 138546787287084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 1144046255204073556) (lf 2056429) (lf 2056429))) (node (node (lf 11476770955) (lf 3285391) (lf 1153025968546758682) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1026943869403299936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 9371765743541136310324) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1022425976594284558) (lf 811059) (lf 811059))) (node (node (lf 12147925139) (lf 15301927012) (lf 7010591501604692099110) (lf 12147925139)) (node (lf 12416622745) (lf 113261777895476) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 8265105215404137693238) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089211) (lf 1022420480646676518) (lf 2089211) (lf 2089211))) (node (node (lf 103364831641740) (lf 139646903238702) (lf 1153043563014766652) (lf 103364831641740)) (node (lf 1441185969646010416) (lf 123159932829786) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 141302345490593) (lf 8855419052257054507084) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162383) (lf 6493893502061884063756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8191147083631627206676) (lf 1105927)) (node (lf 59926403915789) (lf 1144026464464650316) (lf 59926403915789) (lf 59926403915789)) (node (lf 630853) (lf 918833285130780718) (lf 630853) (lf 630853)) (node (lf 7584194637) (lf 9298167939321234718810) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 3375485) (lf 792721502327144480) (lf 918813498284261508)) (node (lf 9002857885867424759972) (lf 1144039658134208517) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 9371864822732938641460) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 124804502716436) (lf 2007157) (lf 2007157))) (node (node (lf 3825410071) (lf 100064484048940) (lf 828759095439196208) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 125356540198966) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402701) (lf 918836584202731578) (lf 8389402701) (lf 8389402701)) (node (lf 14093884496544902398014) (lf 1022425978875985968) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8338730055520019054755) (lf 1026919677798285319) (lf 140750776762438) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 138553901154406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328477483045) (lf 981897974504915022) (lf 64328477483045) (lf 64328477483045)) (node (lf 3162395) (lf 8191147079233580695564) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335889) (lf 3227993) (lf 6789122477532624715798) (lf 335889)) (node (lf 26941189365777) (lf 1144027564110495822) (lf 26941189365777) (lf 26941189365777)) (node (lf 6375989319) (lf 1008919572671741998) (lf 6375989319) (lf 6375989319)) (node (lf 8523751535) (lf 9372081019704308629600) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 100064618266629) (lf 1153025968949411872) (lf 3288473613)) (node (lf 105015777091763) (lf 1144052852877934716) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415255) (lf 8855419039062914973748) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 846761398985261082) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942553) (lf 123151745122309) (lf 1153029268558086192) (lf 14563942553)) (node (lf 139100906021045) (lf 113263388508236) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1135009369000935482) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304359002353) (lf 1022421581634715708) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526037914533249156) (lf 1008906381149601846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 927840484519739436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8412724217184495861838) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 1153003977508569102) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 1153022669206519822) (lf 286739)) (node (lf 3288670247) (lf 1135009369605242938) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 1035940071326973996) (lf 7047028805) (lf 7047028805)) (node (lf 909421) (lf 1144034160575987796) (lf 909421) (lf 909421))) (node (node (lf 1646761) (lf 3359079) (lf 1153024868766679062) (lf 1646761)) (node (lf 12148170899) (lf 1026938371845161046) (lf 12148170899) (lf 12148170899)) (node (lf 7583932489) (lf 1135030259721961518) (lf 7583932489) (lf 7583932489)) (node (lf 1153054011731837104) (lf 1022435872064864268) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013723795) (lf 1089620) (lf 8191201135623248773156) (lf 12013723795)) (node (lf 3825655861) (lf 13825065006) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 7600977392753112088630) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248755897) (lf 1022408385884373028) (lf 17248755897) (lf 17248755897))) (node (node (lf 10403094669) (lf 113258757996590) (lf 8191210156016643063868) (lf 10403094669)) (node (lf 17047216310) (lf 15301640276) (lf 17047216310) (lf 17047216310)) (node (lf 6510338137) (lf 981896874993287244) (lf 6510338137) (lf 6510338137)) (node (lf 3178761) (lf 1022439174357893188) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3522881) (lf 6493974571253223391252) (lf 1597587)) (node (lf 1400875) (lf 1026932871938015237) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1080983764853276716) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 9298140915524447191126) (lf 2056431) (lf 2056431))) (node (node (lf 13624270987) (lf 3457393) (lf 6936714450018637217824) (lf 13624270987)) (node (lf 101716973740197) (lf 1080987064797626464) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 7896044232040197341236) (lf 14698569923) (lf 14698569923)) (node (lf 2056437) (lf 140752723230734) (lf 2056437) (lf 2056437))) (node (node (lf 10256632912558071889926) (lf 16107217008) (lf 7010609516003201613862) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 123157382692916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868826) (lf 9298140897932261146678) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389566525) (lf 1022435873809694758) (lf 8389566525) (lf 8389566525))) (node (node (lf 15100813465) (lf 837768495663366196) (lf 8191246185913173721150) (lf 15100813465)) (node (lf 4765294659) (lf 138553095848026) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 8486511192379956658252) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326223) (lf 6493920523659648335884) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3211601) (lf 828743702276407316) (lf 581639)) (node (lf 90673421238059478307651596) (lf 113258758045774) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167947789) (lf 1135006070465789998) (lf 5167947789) (lf 5167947789)) (node (lf 7315693613) (lf 9298194960918998990938) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 7969822190140798730272) (lf 81605370723237347941498886)) (node (lf 9002857885867424645268) (lf 1135033558861054054) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 9298086853637220974644) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 1022413882503069718) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893717) (lf 102263641554988) (lf 7305757426680649449520) (lf 5972893717)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 1567320846489043020) (lf 8855355991966666555450) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 141304358953151) (lf 140749300326448) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 29140078370853) (lf 1080962875541815348) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907571876035) (lf 139654889193596) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304280644) (lf 1144027563506171982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 7969840193544191967244) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598057) (lf 3391835) (lf 6936723451720333836310) (lf 598057)) (node (lf 3288702993) (lf 119855827861588) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 1144027563506122798) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 9372081023002843512934) (lf 7449927759) (lf 7449927759))) (node (node (lf 401425) (lf 1089580) (lf 1153040262600785952) (lf 401425)) (node (lf 105015777091735) (lf 12482723884) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 8855446060660679245876) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089207) (lf 1022425977399590938) (lf 2089207) (lf 2089207))) (node (node (lf 50031738707979) (lf 125353251864620) (lf 8191327243009885143088) (lf 50031738707979)) (node (lf 1564735) (lf 123158993305676) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 8265123232001670463546) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304358904033) (lf 1022425979681292348) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 56628540203047) (lf 1080963975053443126) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 1080962874132037676) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 9371954909019137376334) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7969714093854136991758) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 8191210130727875624974) (lf 1138821)) (node (lf 3825541157) (lf 927853682484691020) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 1008919572671741996) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1135030259721961556) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3211625) (lf 140747555536918) (lf 1812045835)) (node (lf 12550824099) (lf 1026940568519524357) (lf 12550824099) (lf 12550824099)) (node (lf 7584096273) (lf 1144039658134208558) (lf 7584096273) (lf 7584096273)) (node (lf 140753663525040) (lf 1022398488803180558) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 1153025969217847332) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 15033172014) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 927841584434233398) (lf 15101272265) (lf 15101272265)) (node (lf 135256306548920) (lf 1022420480512458788) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12684894357) (lf 119852807602181) (lf 8191237177614407335996) (lf 12684894357)) (node (lf 4228358177) (lf 17046683732) (lf 4228358177) (lf 4228358177)) (node (lf 53332690018337) (lf 1080976068271833164) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293449) (lf 1022439174492110918) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3227973) (lf 1153009475469443092) (lf 106501)) (node (lf 12550758563) (lf 1035940073407561804) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1080987063388209196) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 9298167937122211463254) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 3424627) (lf 1153012774809681952) (lf 1155085)) (node (lf 99517816152213) (lf 1144037459110920197) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385237) (lf 9297996781644673400884) (lf 5973385237) (lf 5973385237)) (node (lf 2023651) (lf 1022407285298987028) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 16912449543) (lf 7969849215037097885734) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 138550545711156) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510305365) (lf 8855446061760190873654) (lf 6510305365) (lf 6510305365)) (node (lf 1153060609606975724) (lf 846773493613166640) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 2617548835) (lf 918833289090400308) (lf 1153043563148984382) (lf 2617548835)) (node (lf 13624729795) (lf 131956428636256) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 8486529206778466173004) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 6493974566855176880140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3424597) (lf 846758100785922068) (lf 1630343)) (node (lf 26941189316623) (lf 981897977524863054) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713499443340) (lf 918836583665713198) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175177957) (lf 8855464099248444571744) (lf 16175177957) (lf 16175177957))) (node (node (lf 113259362508934) (lf 3408255) (lf 7010609512704666730528) (lf 113259362508934)) (node (lf 34638441930775) (lf 1144040758250029158) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110882003) (lf 1144013269855010868) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 1022424877619511318) (lf 2007269) (lf 2007269))) (node (node (lf 10268893333) (lf 113258757996588) (lf 1153024870511509552) (lf 10268893333)) (node (lf 33539064504365) (lf 117660227125306) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034767) (lf 8265069188806141919290) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204310257855) (lf 846777891659677752) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88255274414894044026257412) (lf 1144013270459334708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 5637521452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 9298122896727891165262) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326241) (lf 1153029266142167052) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1253511) (lf 3162463) (lf 7010555464011580047382) (lf 1253511)) (node (lf 16107577512) (lf 125351037140999) (lf 16107577512) (lf 16107577512)) (node (lf 122609439662223) (lf 125351037141038) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 1022398488668962828) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 1105966) (lf 7010510435711887654948) (lf 10805715085)) (node (lf 135802102669463) (lf 14362001452) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 9298185932829023305780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1022408385615937568) (lf 17114783975) (lf 17114783975))) (node (node (lf 1270064576834265098) (lf 131948911886343) (lf 7010609525898806263864) (lf 1270064576834265098)) (node (lf 4228309039) (lf 138552156323916) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862863) (lf 8855446063959214129210) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248952545) (lf 103361073143868) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120685952419553286) (lf 1144014369970962486) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7896134315035445444742) (lf 1008906378532012076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108012517094375590) (lf 9372026966613175435342) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440941) (lf 6936723447322287325198) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 7010555459613533536270) (lf 548869)) (node (lf 819747502366670982) (lf 102263507550266) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1646665) (lf 1008908577555300396) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1080981565829988436) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1384581) (lf 3514795) (lf 7969822184643240591382) (lf 1384581)) (node (lf 1466419) (lf 138546787287047) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 1135024762163740718) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 1022408384273760268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 12482723845) (lf 7231916400593078714404) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 16107044908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9372080995515052818484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1022421579755667488) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 139646903238700) (lf 855785091249979448) (lf 14698373275)) (node (lf 69823216705583) (lf 123159127523406) (lf 69823216705583) (lf 69823216705583)) (node (lf 9371954918371161194702) (lf 9372026955618059157562) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227907) (lf 140754334220348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3473723) (lf 1153040261392826382) (lf 1204359)) (node (lf 11342766245) (lf 963882476215304197) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 119852807913516) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 1135033558256894036) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5033287691) (lf 3359083) (lf 7010555466210603302938) (lf 5033287691)) (node (lf 33538930286613) (lf 1144034160575987717) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 7600878312461798129716) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 846754801915494414) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 15033171975) (lf 792724800862027814) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 17046683694) (lf 12416639145) (lf 12416639145)) (node (lf 6107586587) (lf 963870381587464246) (lf 6107586587) (lf 6107586587)) (node (lf 1007707) (lf 140752723410980) (lf 1007707) (lf 1007707))) (node (node (lf 103364831690900) (lf 131950321729582) (lf 8191327249606954909756) (lf 103364831690900)) (node (lf 4094107681) (lf 131955757547606) (lf 4094107681) (lf 4094107681)) (node (lf 6510288929) (lf 8265123241897275113548) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 124809468772446) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3211591) (lf 6789194534027151147028) (lf 1220741)) (node (lf 26941055082509) (lf 1135019265209892940) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996941) (lf 1135039055815114796) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 8412724223781565628506) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3449251) (lf 7305703374689027883040) (lf 9731940491)) (node (lf 134702591025301) (lf 1080989263820882020) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974708232082422267924) (lf 8412634130898297126964) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859763) (lf 1022421578950361108) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 8925855788) (lf 7010591507102250238000) (lf 1253401)) (node (lf 105015911276699) (lf 12214501430) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389353549) (lf 9372026953419035902006) (lf 8389353549) (lf 8389353549)) (node (lf 2089087) (lf 1022421580829409328) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1008905281503756340) (lf 8191327255104513048646) (lf 11476983971)) (node (lf 55531042021443) (lf 138553766936676) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 9372026965513663807564) (lf 1859779) (lf 1859779)) (node (lf 3227927) (lf 6936768482219049484300) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204805) (lf 3490135) (lf 1153025968144105492) (lf 204805)) (node (lf 91277957943850287122137102) (lf 1080977169192976462) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1080976068271767598) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 9371981940512506298464) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 1105925) (lf 7969849211738563002400) (lf 3288473615)) (node (lf 65425170161703) (lf 1144046255808168048) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 9371909858729212428340) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023543) (lf 140752723296278) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 117656804573228) (lf 855780693203468336) (lf 12416393365)) (node (lf 8389107757) (lf 131953878499386) (lf 8389107757) (lf 8389107757)) (node (lf 52232909938767) (lf 981886979388637242) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099197104318) (lf 124806918635576) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229469349) (lf 100061195714565) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834057990211) (lf 139646432821292) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074083391570215076) (lf 8855419053356566134862) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 6124994650483552600078) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 8191147080333092323342) (lf 155659)) (node (lf 1035927981061849222) (lf 1035930177802911802) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028807) (lf 112155823800364) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 1035947767908483156) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646737) (lf 3457381) (lf 7305757412386998288406) (lf 1646737)) (node (lf 12282405043) (lf 139647037456468) (lf 12282405043) (lf 12282405043)) (node (lf 7584096335) (lf 1135026961187029038) (lf 7584096335) (lf 7584096335)) (node (lf 7584161841) (lf 1022421578413490188) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 13691314252) (lf 7010591500505180471332) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 12214255662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 8264979114614571089974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248985305) (lf 1022439171941974048) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805797013) (lf 102263507337262) (lf 7231979464182001549372) (lf 10805797013)) (node (lf 139650796044470) (lf 14362001492) (lf 139650796044470) (lf 139650796044470)) (node (lf 1144037465621446862) (lf 8265069198701746569292) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3514795) (lf 140754334236734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3375425) (lf 6789077440436839301140) (lf 1335435)) (node (lf 12416524453) (lf 1008918475643289676) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 139646433132588) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 1144052852273938516) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 3375473) (lf 140747823972378) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 1035951066443415559) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 7527109350565335220276) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1022435872199081998) (lf 679987) (lf 679987))) (node (node (lf 12147957909) (lf 15435874309) (lf 7231952430489609371686) (lf 12147957909)) (node (lf 833265998702641304) (lf 12080283700) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 8486466144289054965814) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056411) (lf 1022421580158320678) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 139647037456430) (lf 140750105673788) (lf 1318945)) (node (lf 1441185969646010400) (lf 125358956118106) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 141302345441441) (lf 9298140910026889052236) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211535) (lf 1152999579327774732) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3342663) (lf 1153018271562596372) (lf 122887)) (node (lf 90671650296583557193433100) (lf 1144026463994478599) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7315497029) (lf 98961684070446) (lf 7315497029) (lf 7315497029)) (node (lf 7584194605) (lf 9371954915616207143002) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3391869) (lf 1153018272367902752) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1144039658604183652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 8043708256622689763380) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 1022405086409916438) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 100064618266668) (lf 1153022671488221232) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 126456051843126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389304397) (lf 8043699252721969889338) (lf 8389304397) (lf 8389304397)) (node (lf 14093884496544365527102) (lf 1022435874480783408) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 1026919680147488820) (lf 140751984722008) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 139653412798566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1035941170838667342) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195163) (lf 792710507210866700) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598033) (lf 3277145) (lf 7969714098252183502870) (lf 598033)) (node (lf 62125695688749) (lf 117653516222469) (lf 62125695688749) (lf 62125695688749)) (node (lf 5302181903) (lf 1035941170838618158) (lf 5302181903) (lf 5302181903)) (node (lf 7584211023) (lf 9371981942711529554020) (lf 7584211023) (lf 7584211023))) (node (node (lf 139277) (lf 9060384773) (lf 882793494874718240) (lf 139277)) (node (lf 101717107957927) (lf 376876) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 9298140896832749518900) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 1022420479841370138) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 123154228576300) (lf 8191246178216592326704) (lf 14564139161)) (node (lf 16980091067) (lf 13690896460) (lf 16980091067) (lf 16980091067)) (node (lf 12913153249393756520526) (lf 1144016568389894202) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 141304359002337) (lf 882808887701962812) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1026919682161262724) (lf 1026920777309929477) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 98961684070444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 8486511193479468286030) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211559) (lf 1153006176531857422) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3178809) (lf 7010609502809062080526) (lf 548883)) (node (lf 3825541159) (lf 1135009369739460666) (lf 3825541159) (lf 3825541159)) (node (lf 729161) (lf 1080976068271767596) (lf 729161) (lf 729161)) (node (lf 893027) (lf 1026943867054456916) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 3424615) (lf 7969849206241004863510) (lf 7379454317793767374980)) (node (lf 12550856883) (lf 1080981565829988357) (lf 12550856883) (lf 12550856883)) (node (lf 7584096333) (lf 1144037459110920238) (lf 7584096333) (lf 7584096333)) (node (lf 132507124990128) (lf 1022439170599796748) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161207443) (lf 688135) (lf 846766896878944292) (lf 14161207443)) (node (lf 31339772813353) (lf 688174) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 8486421108292781178934) (lf 15101272279) (lf 15101272279)) (node (lf 140753999134936) (lf 1022413883442593828) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12684845205) (lf 5637521413) (lf 855787290273235004) (lf 12684845205)) (node (lf 139650796044470) (lf 15435874388) (lf 139650796044470) (lf 139650796044470)) (node (lf 794719) (lf 1008918473160163404) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 124807723941956) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3547567) (lf 6789122476433113088020) (lf 1597603)) (node (lf 3154485291) (lf 1026932874152804428) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1135026961187029036) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 9371927891819419615318) (lf 1958091) (lf 1958091))) (node (node (lf 11476885643) (lf 3482023) (lf 1153011675298037792) (lf 11476885643)) (node (lf 101716973740181) (lf 1080987063388209159) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 8043618184630142189620) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 140754333843470) (lf 2007267) (lf 2007267))) (node (node (lf 10256777027746147745798) (lf 16107233392) (lf 846767996390572070) (lf 10256777027746147745798)) (node (lf 94905178124558541550665754) (lf 125356405981236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 9371927874227233570870) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389500989) (lf 124805710676006) (lf 8389500989) (lf 8389500989))) (node (node (lf 15100813457) (lf 918833285130780677) (lf 1153030369009254462) (lf 15100813457)) (node (lf 13356277955) (lf 139652607492186) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668512) (lf 8855446073854818779212) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178773) (lf 7231790286609372577804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3244369) (lf 7010609506107596963860) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 963883575726948357) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1144013269854748718) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 9298239996915272777818) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 8191183119025716002848) (lf 9961593105863934074886)) (node (lf 1499191) (lf 1135033558256893959) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 963869282075836468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 1022418280549646358) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825475609) (lf 112155286667269) (lf 7969840213335401267248) (lf 3825475609)) (node (lf 4094124085) (lf 112162668904506) (lf 4094124085) (lf 4094124085)) (node (lf 1567320846488993868) (lf 9371864826031473524794) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 141304358887647) (lf 140752723509296) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894341157) (lf 1135006071070359604) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 98959536537644) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 8043744299713359953998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 8191201122429109239820) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 7305658333195195957270) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 123154362794068) (lf 7583703085) (lf 7583703085)) (node (lf 122609439695047) (lf 117653516222510) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449927727) (lf 9372081028500401651824) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 1105964) (lf 999887085186564128) (lf 9731956877)) (node (lf 135802505339063) (lf 13690830892) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976533143) (lf 9298167918430513791028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 1022435873004388378) (lf 2023655) (lf 2023655))) (node (node (lf 1270046982567772170) (lf 126452763508780) (lf 1153040263674527792) (lf 1270046982567772170)) (node (lf 4228341815) (lf 125358016593996) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862875) (lf 8855419042361449857082) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249050865) (lf 972880880249536572) (lf 17249050865) (lf 17249050865))) (node (node (lf 88858040197222780681601030) (lf 1080963975187660854) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 1135006070465789996) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805189808295) (lf 9298185947122674466894) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 720654012684435470) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 1153025967741452302) (lf 1204357)) (node (lf 7046766629) (lf 112155823800325) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1026933971449659436) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1144037459110920276) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3228009) (lf 6493974574551758274586) (lf 2885787659)) (node (lf 12550824083) (lf 1080983764853276677) (lf 12550824083) (lf 12550824083)) (node (lf 12396644405983100600336) (lf 1135033558256893998) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 974965) (lf 1022405085873045518) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 14362402902) (lf 1153029267752779812) (lf 1220629)) (node (lf 3825639449) (lf 15301640238) (lf 3825639449) (lf 3825639449)) (node (lf 15101272217) (lf 7896134305132256542774) (lf 15101272217) (lf 15101272217)) (node (lf 140753998905528) (lf 1022424878559035428) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12684894349) (lf 119855693643822) (lf 1153029269363392572) (lf 12684894349)) (node (lf 4228325425) (lf 119861129461846) (lf 4228325425) (lf 4228325425)) (node (lf 6510338081) (lf 1135019264605585484) (lf 6510338081) (lf 6510338081)) (node (lf 3326217) (lf 124807858159686) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3260741) (lf 6493992585651732906004) (lf 172037)) (node (lf 12550758539) (lf 1035940073541779532) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1135030259721961516) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 9371954913417183887446) (lf 2056395) (lf 2056395))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 6789194540624220913696) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 1144037459580928096) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 9371783757939645825076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1022413882368851988) (lf 2023635) (lf 2023635))) (node (node (lf 963853893275631750) (lf 16912539772) (lf 1153025969352065062) (lf 963853893275631750)) (node (lf 105016045559987) (lf 139650057355316) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510305357) (lf 9371954895824997842998) (lf 6510305357) (lf 6510305357)) (node (lf 9445872513900345131196) (lf 1022420481317765168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87650737709102135901454371) (lf 927840488345157684) (lf 140750239891518) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 138553498501216) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 8855464088253328293964) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 6493992581253686394892) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204807) (lf 3490133) (lf 1153024868632461332) (lf 204807)) (node (lf 34637904994319) (lf 1008919575154917454) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 1144016568389681198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980517101) (lf 9298185957018279116896) (lf 16980517101) (lf 16980517101))) (node (node (lf 113259295359110) (lf 3441023) (lf 7969840204539308245024) (lf 113259295359110)) (node (lf 65425170178103) (lf 1135039056419192944) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441748167) (lf 8043744285419708792884) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 1022425977131155478) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 5637505029) (lf 7231979457584931782704) (lf 10805780631)) (node (lf 68723570860085) (lf 119859250413626) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 8412643141396086767674) (lf 69825498701915) (lf 69825498701915)) (node (lf 140203773386943) (lf 1022420481854636088) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044227608580) (lf 837769595174993974) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 117653515911212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1099008066820260036) (lf 9371909873022863589454) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359011) (lf 140746884448268) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1384583) (lf 3244383) (lf 7231916392896497319958) (lf 1384583)) (node (lf 131953274978448) (lf 131948912214021) (lf 131953274978448) (lf 131953274978448)) (node (lf 1071978770998051014) (lf 131948912214062) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 1022399588180606988) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456909) (lf 12080021509) (lf 1153012775078117412) (lf 11879456909)) (node (lf 105015642841255) (lf 14630469676) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 9371972909123995729972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1022413883174158368) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627475) (lf 131950455947308) (lf 8191201146618365050936) (lf 12550627475)) (node (lf 8523341879) (lf 139651667968076) (lf 8523341879) (lf 8523341879)) (node (lf 122610245099727) (lf 9298167921729048674362) (lf 122610245099727) (lf 122610245099727)) (node (lf 1157564759124345056) (lf 124807187071036) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 100616656707747) (lf 918836587491065914) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486430125394151096454) (lf 1144014369366392876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870067985174806694) (lf 981902372551442516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 7305658328797149446158) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 7231916388498450808846) (lf 90119)) (node (lf 1035920284480454790) (lf 1008908577555300357) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1135009369000722476) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 1135024762163740756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646725) (lf 3375461) (lf 828744801788035094) (lf 1646725)) (node (lf 3691421747) (lf 138547525812308) (lf 3691421747) (lf 3691421747)) (node (lf 6510207053) (lf 1008926169741606958) (lf 6510207053) (lf 6510207053)) (node (lf 17114718415) (lf 1022413881831981068) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 12483338298) (lf 8191147092427720228900) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 16912449580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7527109351664846848054) (lf 1777753) (lf 1777753)) (node (lf 17249001689) (lf 1022424878290599968) (lf 17249001689) (lf 17249001689))) (node (node (lf 120409073868947) (lf 139647037456428) (lf 1153025970560024632) (lf 120409073868947)) (node (lf 69823216672815) (lf 131955220676686) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973774) (lf 9372080998813587701818) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260675) (lf 1022424880303865918) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3506491) (lf 1153043559927758862) (lf 1335431)) (node (lf 11879653543) (lf 963882479369502796) (lf 11879653543) (lf 11879653543)) (node (lf 6107537483) (lf 123151745450028) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 1144040757645852756) (lf 1958125) (lf 1958125))) (node (node (lf 9597722763) (lf 3391851) (lf 1153018271965249562) (lf 9597722763)) (node (lf 31339638464533) (lf 1144034160575987719) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 819754093865517108) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 1022421578547707918) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 15033491552) (lf 1153018272770555942) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 100067638165556) (lf 12416639129) (lf 12416639129)) (node (lf 6107521051) (lf 1135007169977679926) (lf 6107521051) (lf 6107521051)) (node (lf 1007675) (lf 1022418281623388198) (lf 1007675) (lf 1007675))) (node (node (lf 103364831690892) (lf 131950455947310) (lf 1153040264479834172) (lf 103364831690892)) (node (lf 4094042145) (lf 138552827412566) (lf 4094042145) (lf 4094042145)) (node (lf 141302345490649) (lf 8412697194487219961932) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293453) (lf 17181728872) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3227975) (lf 6936768486617095995412) (lf 1351813)) (node (lf 33538393350157) (lf 1135019265344110668) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 1144046255204073516) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 8486511200076538052698) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 3187075) (lf 7969786161343779700768) (lf 13758472331)) (node (lf 103915996881045) (lf 1080989263955099748) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 8486421107193269551156) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 1022424877485293588) (lf 1728691) (lf 1728691))) (node (node (lf 1677910037) (lf 9060073516) (lf 7231952435987167510576) (lf 1677910037)) (node (lf 105015911211163) (lf 119858981978166) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510256205) (lf 9372080996614564446262) (lf 6510256205) (lf 6510256205)) (node (lf 14093884496544902529118) (lf 1022424879364341808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013854883) (lf 1026919677798285317) (lf 972886378143219782) (lf 12013854883)) (node (lf 55531042054213) (lf 139653278580836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 9372081008709192351820) (lf 1859747) (lf 1859747)) (node (lf 3277079) (lf 7010555458514021908492) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335877) (lf 3178841) (lf 140747421319188) (lf 335877)) (node (lf 1450033) (lf 1080977169327194190) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 1144026463994478638) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 9298240000213807661152) (lf 1957999) (lf 1957999))) (node (node (lf 139279) (lf 9060057093) (lf 8191210140623480274976) (lf 139279)) (node (lf 93696104730989123407855654) (lf 1144052852743716988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 8265123228703135580212) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 1022405086678351898) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 119852807585797) (lf 1153025970023153712) (lf 14563877013)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 1008908577555513402) (lf 69825364451415) (lf 69825364451415)) (node (lf 9408965512754617893054) (lf 140752723574840) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810740302977712260) (lf 100064484294710) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687948871) (lf 837768490630152236) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 9298140911126400680014) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6493929531958414721038) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3473717) (lf 792711606722494478) (lf 286731)) (node (lf 1384489) (lf 1080966172666970117) (lf 1384489) (lf 1384489)) (node (lf 598085) (lf 981896874993221676) (lf 598085) (lf 598085)) (node (lf 13282160193960348811304) (lf 1080983764853276756) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1384601) (lf 3506533) (lf 7969840199041750106134) (lf 1384601)) (node (lf 12550840499) (lf 981902372551442437) (lf 12550840499) (lf 12550840499)) (node (lf 6510206993) (lf 1144034160575987758) (lf 6510206993) (lf 6510206993)) (node (lf 13577312605488510992432) (lf 1022424876948422668) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 13825531982) (lf 828752498369429540) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 12482723886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438467608) (lf 8855274924974350483510) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248985273) (lf 124805308022816) (lf 17248985273) (lf 17248985273))) (node (node (lf 10805797005) (lf 112159112134702) (lf 7305766440476973973564) (lf 10805797005)) (node (lf 139650796044470) (lf 14630469716) (lf 139650796044470) (lf 139650796044470)) (node (lf 1144036915530088654) (lf 9298086866831360507980) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 1022425980218163268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3408193) (lf 6493947549655459119124) (lf 1597579)) (node (lf 12416589993) (lf 1008918473160097799) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1080981565829988396) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 8265123247394833252438) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 3408241) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 93091568025198314593222676) (lf 1035951068658057312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134467) (lf 7600896326860307644468) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1022439170734014478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 15436144742) (lf 828753597881057318) (lf 810731505810817156)) (node (lf 1531963) (lf 117659824472116) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 9298122883533751631926) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056379) (lf 1022424878693253158) (lf 2056379) (lf 2056379))) (node (node (lf 6509830169) (lf 819754097153851444) (lf 7969876249829001691198) (lf 6509830169)) (node (lf 1441185969645944864) (lf 126458467762266) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140752589668568) (lf 9371927886321861476428) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244303) (lf 5903624713299868942348) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3195211) (lf 6936804515414115024916) (lf 188423)) (node (lf 90673421238059478307651620) (lf 113255335444485) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167947789) (lf 963869282075574318) (lf 5167947789) (lf 5167947789)) (node (lf 8389501029) (lf 8855464095949909688410) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 3416479) (lf 6936804522011184791584) (lf 9961448974183116652550)) (node (lf 9002839869819446395028) (lf 1144039658738401380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 8265069185507607035956) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 1022407285433204758) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797333) (lf 102258474057733) (lf 7010609521500759752752) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 131953610063926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567305452923551820) (lf 8265060181606887161914) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 115457101795695841518534718) (lf 1022439173015715888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078338083) (lf 1035926879268028468) (lf 140752387375198) (lf 29140078338083)) (node (lf 97926681115941660810297348) (lf 138554572243056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 64328745918533) (lf 1080977167783460942) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244315) (lf 1153018271025725452) (lf 3244315) (lf 3244315)))) (node (node (node (lf 335897) (lf 3342681) (lf 720658410730946582) (lf 335897)) (node (lf 7583703087) (lf 117656804573268) (lf 7583703087) (lf 7583703087)) (node (lf 6375989263) (lf 1080977167783411758) (lf 6375989263) (lf 6375989263)) (node (lf 7584210991) (lf 9372026978707803340900) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 131950455947269) (lf 891800694129475616) (lf 3288604689)) (node (lf 101717107957911) (lf 12080021548) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 9371927873127721943092) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 1022421579353014298) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 123154362794028) (lf 891809490222497840) (lf 1269787)) (node (lf 16980091061) (lf 117661435084876) (lf 16980091061) (lf 16980091061)) (node (lf 12913288357932669026382) (lf 8265105217603160948794) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 17249067249) (lf 1022424880169648188) (lf 17249067249) (lf 17249067249))) (node (node (lf 1026919682362613892) (lf 1026920779524898870) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821735768226848774) (lf 981883680853491756) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 8855446074954330406990) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 6493974567954688507918) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3227961) (lf 1153024868229808142) (lf 548899)) (node (lf 7046766631) (lf 1144016568860000314) (lf 7046766631) (lf 7046766631)) (node (lf 860233) (lf 1144026463994478636) (lf 860233) (lf 860233)) (node (lf 1007725) (lf 1035951066443415636) (lf 1007725) (lf 1007725))) (node (node (lf 1138699) (lf 3457383) (lf 1153025968278323222) (lf 1138699)) (node (lf 12282388643) (lf 1080981567373705302) (lf 12282388643) (lf 12282388643)) (node (lf 6510190609) (lf 1080989262411497518) (lf 6510190609) (lf 6510190609)) (node (lf 1153054011731837104) (lf 124803965845516) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 1106004) (lf 1153024869706203172) (lf 12013756563)) (node (lf 3825655849) (lf 14362001454) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 8855355989767643299894) (lf 14564384969) (lf 14564384969)) (node (lf 140753999134904) (lf 1022418281489170468) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12684845197) (lf 8926167086) (lf 1153025970828460092) (lf 12684845197)) (node (lf 4228358201) (lf 16107044948) (lf 4228358201) (lf 4228358201)) (node (lf 6510338081) (lf 1026932871938080844) (lf 6510338081) (lf 6510338081)) (node (lf 3227913) (lf 140752723673156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 6936696429023057936404) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1026932871938015239) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 1144034160575987756) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 8412724221582542372950) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 3359091) (lf 6494001599448057430048) (lf 13624369291)) (node (lf 103915996995749) (lf 1080987064931844192) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380672499858) (lf 8264979113515059462196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007251) (lf 1022401787740766228) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546404981246148614) (lf 16912449541) (lf 1153024869840420902) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 126455917625396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 8412724203990356328502) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14020088513050675347516) (lf 140752723427366) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 123156108083344) (lf 918833288956182580) (lf 8191327250706466537534) (lf 123156108083344)) (node (lf 13624713411) (lf 125359358771296) (lf 13624713411) (lf 13624713411)) (node (lf 140752589619360) (lf 9298167931624653324364) (lf 140752589619360) (lf 140752589619360)) (node (lf 3195157) (lf 6493929530858903093260) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3260753) (lf 7231970434992514236436) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 963883579015348302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 981884780365135918) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 9372026973210245202010) (lf 8389500973) (lf 8389500973))) (node (node (lf 79174434898054) (lf 3359103) (lf 828750299346173984) (lf 79174434898054)) (node (lf 31339772796967) (lf 1135033558995271782) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511405016791359471638) (lf 1080962874132299828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 846759199962005526) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972959257) (lf 112159112134700) (lf 8191201142220318539824) (lf 5972959257)) (node (lf 4094124077) (lf 113262180548666) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 927843783457488954) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 140749300523056) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88253503491431971867082756) (lf 1135006071204577332) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 112155286683692) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598382910851810972958756) (lf 8265105228598277226574) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244321) (lf 1153024868095590412) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1106053) (lf 3195229) (lf 6789194535126662774806) (lf 1106053)) (node (lf 91882494582086001678942224) (lf 125351037140997) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 119852807913518) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 138001326563388) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 376837) (lf 140748226625568) (lf 10805715087)) (node (lf 101717107859607) (lf 13825065004) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 9371954894725486215220) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023639) (lf 124804905369626) (lf 2023639) (lf 2023639))) (node (node (lf 1270064574753816586) (lf 131948911886341) (lf 1153043562209460272) (lf 1270064574753816586)) (node (lf 4228341807) (lf 126457528238156) (lf 4228341807) (lf 4228341807)) (node (lf 123710025162959) (lf 9298140900131284402234) (lf 123710025162959) (lf 123710025162959)) (node (lf 17249050849) (lf 1022435875286089788) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 1135007170581987382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 1144013269854748716) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846534) (lf 9371972923417646891086) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375405) (lf 1153009475066789902) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1153029266276384782) (lf 1335429)) (node (lf 3825606697) (lf 112159112200268) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1035941170838618156) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1080989262411497556) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3260777) (lf 720660609754202138) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 1080983766262743130) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396716463577138528272) (lf 1135039055815114798) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 958563) (lf 1022407284896333838) (lf 958563) (lf 958563))) (node (node (lf 46732801122323) (lf 14630821978) (lf 1153030367264423972) (lf 46732801122323)) (node (lf 11511025036863824265240) (lf 15435874350) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905540248) (lf 8043708257722201391158) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140753864687800) (lf 1022425978070679588) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12684796045) (lf 125351036829701) (lf 7969885255928744820796) (lf 12684796045)) (node (lf 4228325409) (lf 123159664394326) (lf 4228325409) (lf 4228325409)) (node (lf 794713) (lf 1144026463994544204) (lf 794713) (lf 794713)) (node (lf 3178765) (lf 140752723689542) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3293509) (lf 7010501419716539875348) (lf 303109)) (node (lf 102266058326154) (lf 1080976068271767557) (lf 102266058326154) (lf 102266058326154)) (node (lf 1679437) (lf 1144037459110920236) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 9298194958719975735382) (lf 2056363) (lf 2056363))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 6936768493214165762080) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 1144037459715145824) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852433477) (lf 7600977391653600460852) (lf 7852433477) (lf 7852433477)) (node (lf 2023603) (lf 1022418280415428628) (lf 2023603) (lf 2023603))) (node (node (lf 7896026202252887867526) (lf 17046683653) (lf 1153029267886997542) (lf 7896026202252887867526)) (node (lf 105016045559979) (lf 102266795671606) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402715) (lf 9371972910223507357750) (lf 8389402715) (lf 8389402715)) (node (lf 1153060609606975676) (lf 846773495223779376) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11208532131) (lf 98961684070405) (lf 891820485338775620) (lf 11208532131)) (node (lf 14161633475) (lf 139653010145376) (lf 14161633475) (lf 14161633475)) (node (lf 811043) (lf 9371972922318135263308) (lf 811043) (lf 811043)) (node (lf 3326229) (lf 7010501415318493364236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335879) (lf 3408215) (lf 7231979442191768993812) (lf 335879)) (node (lf 34637770711055) (lf 1008919575289135182) (lf 34637770711055) (lf 34637770711055)) (node (lf 129756131049612) (lf 927853678659469358) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175177933) (lf 9371972933313251541088) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 3473791) (lf 8191201133424225517600) (lf 1187857)) (node (lf 31339772698647) (lf 1144046255204073477) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1022435872735952918) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 8926167084) (lf 7305766433879904206896) (lf 12416393367)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 8855364999165921312826) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099734106334) (lf 1022421581366280248) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063587) (lf 918834388467810358) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026932878448541828) (lf 119852807602220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099008066820260004) (lf 8265123242996786741326) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424547) (lf 6493920524759159963662) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1646727) (lf 3277151) (lf 7305703369191469744150) (lf 1646727)) (node (lf 16107577488) (lf 131950321729620) (lf 16107577488) (lf 16107577488)) (node (lf 999912930287337614) (lf 138546787287086) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17114734831) (lf 1022401787203895308) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 12080685108) (lf 6789194542823244169252) (lf 11879587985)) (node (lf 100617327796375) (lf 15033172012) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 9298194940028278063156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 1022418281220735008) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 138547391594540) (lf 846777891995222072) (lf 14698111123)) (node (lf 8523341871) (lf 13825114190) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612375) (lf 9371954898024021098554) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162371) (lf 140750105632828) (lf 3162371) (lf 3162371))) (node (node (lf 127004935774371) (lf 918836587625283642) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466154191170060422) (lf 918836583665713196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 1008923970718318676) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 1153012773601722382) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p37169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22d44464781809a1e022f6c6710bd91e5e461879700e91f6e42c81b110561f6a998c4a125f74bec03a532f8d9a193c2dc82cf059a07341a985d50e6e4cb644588c511a14cae98a850e90cf219c3e0c8c70f814ca628e8094a60b05a498248b9919e22e435747998f3201d2989c1b126261f12993d31f024a4c9643487b791921eda991c5431c994c862a28db8a63f1044288531da61a1e5271ec53f1c794c6e705854d1b4938f62a285431b2938d608181349be737cc2ac855b0aba37726f9ce351be6159471e4e358ace15a46eb4dd59bbe15ac7174db79c6a157c6f44dad8ac2158c6ea4d9d9b5a36746db85411c35367629d853d1b3936b67258dad0a8e384292ec16102751e8692e87a09023231440853198daa22ee46288bb0d5d21ae461886aa62f1f4c3d5c8c70f554c56435931391861f5a988d2e3104949ee37684d324f617b2987c853261b23243d0530b87220c1a984c53b1ad54c1e0b5930581fe0252981c53b150d1e663cc812511561eea933c51100ea499c436530180ea128c97dd2fb0f2d4bfe20a81570b4a144425192fd90d64bee4618854a5f318cc34852f7845e09e23f2c8c30fc94bd65668acf01294bce395872f07214bc68ef83aaa5df05b404a52ed846e0d7c19b52eb895a0ef41fd52e9861e0c1c088815f02794b9e39586fb0d061d823a6c7250aba1d32972c0ff036d21864628860905320d441452e3916a225a402c625100a209293bc727070649da970c26904c51d361bc874ca5bf0fe42fb52dd91ae207c96dc7230e921aa419952d9a436232a96bc72706ea49da2f8c5bb0be14b5637386710e8d4b4e07c80d8a5a318e43618536a59f17fc34752cd86ca4b2e13483aea59310b422c529b8e5e47641a791db05360a7494d47cb918e1f2a963d26700e947663978641047608f48ec48179186205a40dc88110351e463c887f6a58b197c34852c38cd61d1a960c8a90c494afe33f875ea57b1cfc35b8530a5771bf43af52b98e421ba43a552998e5e1b1c14d829d253214e2466c72f119a14ca95bc72f030a14d42998641119b1b1c1a847898f12233295ac6cd25671e44465873690e3236443852b18e461d32957c6770e994836397920ca55b0ebc955c8cd119e20ba954c6eb0e95140e088814284ff142426a427b84fe022c13d44fd8a061af427e52a78cf21c8c37583870e914a9621c8435006d4a8e40392a18e461b9c3388748a53f08942ef529da3ce1d1a452c791114a189243ac5c30b8e081a3c6c78d10e94a26397928890e7233c439529b887a4a6621d8036a52f10cc2178036a52b193446b8791115a4a4e13a868e912b225446e52918b8a171c01b528f8dd215ac3a3528d919a233c45747818f021eac068528ba3ba22b2944c36d0e854a1e33592858e461d22941c5c10dbe19842ef5281819a1202403d27111ad1e3e3c788068f171c8c3c54895918a225293fc23904c149f611a826d04c1229e45386248be30f9c2f8527b912e22d4431527981fa0a023c5c23506fe1e2a402c8b511511e2e3a788df0f1620141348260a4ef0a2c199433b84720a2c19d5275894e134a3a3c7230e8d49ce11c826f04c149c646c88caa4df22d4402526d900a22d446f526b821204ba934c0590409499e4558798a4cb0ed41fe5263808e08940df81ea85a70bcc19642c985921ae4169526180b2089c102525f8f6e497646487d482f712b4299417982f600340bc525b821e04343645259851e0d2292bc13b0e0a04f292ac28d0611494e2d5869689c7136c27186c8a4a3494485e82232195494610f822121ad493e08c852d096d49360df81e903ce1b8c166524b837e07a2924c6dd05990eee02d83bb085a0fea923c5c10b8a0f6a922c417081e43b223ac475248a0ffc1da8458a48b106c22c447588ea4752921c42d0c854906008800109820f2a91fc0590452025281bc193032e40da91ec4310c8513ce27984ed0d9143de34690f6a47743243ac90cca473170c39586fb0d9148de19692358dba0b42919c18d03220b42918c2bd065948be0cc819d05a11f8e46487e2a4570894915522d82d206da915c059037e0822914c059044e082a913c011000e000403a83e90f26210e4638842a44b1ca433086df0e79488e4658791103e22dc19986210d5d185630a86190d5e0ccc910c8bb118a208a8fdc72d0ae647ea90fc0890a3d4876253850909a5486e46c881ea4331c8c14586eb067647dc3a451d7a3ae14e290bd18d089e3f4290ac723070a19e411c874d23ee0cda8f7c5b90daa194c8f7521386260eb2908c28f05a1483e2e085dca41b0d2c1a686b90c5e1d0a905c7c511861eba904c7050d91481e1338252a40b1cb42188536a407238c1d788338f1e20ca900c41f0e2947fe1ea8036a3fb1cb4256857d23f710dc29851f98e5a12b42be84370a7147ce368865706ce1cda410c72323e61e4446591ed10421e2446d874b0e9a1a743098736a3db0cd435191eca3ef236c8fac8cf104147ce391881f11ae0cd4354874aa3e30a2419951ef83aa17628f6c3370c321cda8f5c7ab118e21428f4c7230cf208d43a491e78c4a236c453c8cf114d479614a829b0411478e1da841b0db60f728f0c2690cf20dfc1d5874923bf20b48eec8d911ad476e29b86c7069d476629b91d7896612d401b51d58776100a8e9c6ff0ecd4746044808f0505) (ReplayFast.packedGroup 6 0x17f62e185fc827b015c09e413f80ae04fa0a1c0570285050602b814081b7015406d40d780aa035a06cc05501b1032e02180ca825f0114097413b80ae04ea2efc5c10bbd178e2e085e28bf7170c2fd45f98b8617e22fbc5c30bed079e02381e683df011c0f741eb808e07aa0f6c04703d90f6e02483da87b301241ec43df80920f7a1eec04907b90f8602483e086931cbc1a4434b8e5e0d2a1a6c72f06990d3e397834ea3e71c848f945e18b8217822f2c5c10bc91d0e39487428e831ca43a0473d8e521cf239dc7290e754d4e3909352a0c3011c830537d8cb61772968c72d25a121d602c8874a48f012492351e38092478a7e1c24704863f0a3bfc77f003102ce2d4851e8163035c05880b30c85327e03a81230f6e1e52622cc4517c709bc13a8be2988b327c1348c44a6f70ffc2e283bd0d914de6364811b26e54dde31d823d04761b249bac4af096200da9b9c63b26e54c9e0a98041264d4dce31c80b925214dc6891914305be41e29b7d0e323020ea48ad536d8356069405480caa6d71ad435d8714a6d31b6c2e085df0e2e08b49385367971215ac5d353658db61c529b1c65303aa093a9a9c7250e46396296fc6f70d02470e2e192dea27f016c27e4e3f8dce1ba471f50fd864e43f238fd13f23851c7638e86b10e3d4ca696e85b6a623107420f83c0a5bb146c99452b582c2057c38c52b38d7e1ae4938c7150e2e494e0b6832ca3671a0489cc42d090543f61928094a1f71be41928716a0c301f401381ea9fc33f842369060a037406c23691b2a1f3015c02c830e935f1c84959481f8e4249c23c8c791103d268e40582ab06221c5a46bc6cd0c9e1cde39087368c4b170c31248058de644b23fec80f0e9322d43fe45efa22e4174153918080ef01dc3188081010a090613c8692840b16a40db4077927201242ee92f9048217bc402874500ee007c042935f135e4d14102838d0c4a44f43a489a1131a268c32786cd06b24a8a3a4c74906b228340f989dc8e9319e439090f90dd607cc3a48ac111ae193c95a49afa6be1c844e489891366193c366867906b24b7244bc369226120162f780490bba01dc00f8085100a0814312889706fa0dfc4c5489780ee021400f8205112e26844d189890c9e1b3489883532545225e3908045008e225c4e789f10dba0a3c89886eb059e0d4c18891e112e9225e33c86e72542237c45a8897135e44c41a990fa935f27244d781f321f944c6022804722571b7490850fba542237c45a88970dce19e487c81f321fa44dc1b489c8a1f327bc36690f8900b02040429345100a273c13c9366900b17bc9a2898906fe01242ee89c90d9a193c9518365129117be8958077010a007c40282050c4a01242ee936300ee021400f8205008e01244fc89ab159a2b641c68a1706f616e433a86ef03e644e487d83590472173496b93110bdd44ae022804711fe1b749a94805a68a23fa120c9390092177403b801f010a09041028625100a020c1508085065a01dc042801f040a1b441b1912b1342262c4d1864f06fa4a8a895c3630da21c841bf90f90dd60c4c8f0913103e625d287cc9ef13e2193c951480580ee021400f8241040a189402485dd0106020497c880521f21bcc92950f981060a84042832d00ee007c10289f913562b3456c831303e643e2402c077010a007c12082050c4a020c150832d25f220149b189f9071a26ac56c837b22554d8e379838b225947c60228043034542d611c92d6915308e48f848058092177497c88050de644b4022804311520d040d148a9808a010c0d54805a6ca2b32312c6f52679090640289390da201242ee8081010a09e49b38241134225cc560836306fe195c95142418c9e4da40ea83670b72020404282790da21c84021804700921cdc88e8fc32216234c1208269116a268c45486710c4a114c2118461131d201697c86f9216a4d8c02485dd100a2b329b1c08301020214929d2bf0cfe09e492981b6900b0a8449c8081008e021497c85b90c9e4d8c13c837126ce20129b1c6f90102011c0429361135609e49b150b58092177449486f912721b441508081010a4be4327827926ce4dac1b890b50c9e16e40238805900a0d9c0ea9116900b007c00d823f0e4226144a8894512ea19fc1ac823905120ddc33a86430666108c402536b8102021413c864f0da24d849b290b5a6d20d9c0ea8047216a442c13483a12546268a9b4c6d1128a25d41b1837f25454d9e33e8692a6cb02040428279008e26ac9b1c98504d207548855361871244b296ec23924e31cdc93892dca6bb4d748ca535f86fe0de44c6535d8b9a46329adc5670e8d4ace959881ea6b3235441983aaa5471c849518736a64f12f499351c189ba1b2289fd13f0bd647029a6c1d526994d5e14f86c8a6ab27549a2c6dd268944ae0f9831322554d4e147836905a14d46155888d911a22d4407534f846e0d5c96b534d8daa16e43298269046a0d842ea824f2697222c46287faa67309a499c53498c6e1a5a9a3d26f1049488691086aea68b0114023828d2689200646c8800a68b0c8c167534384223cd298ed31d00e94d0603a931d01854cfe3408690a25b19fc3b050f9808e012487c912f0b9a44b299ec67d0bf14cee90d882ca1fb16e4023804921fa17bc2e6913ea67308d413045dd8b82177299bc295060d177636d85dca66b02040428278a667)) (q (ReplayFast.packedGroup 6 0x1c3c1c983270d02197c34a822f00b610b4a21944907ea0fcc04a80f901fa120c22e84ed072250ec2e083dca8931a0432f8695045e179c216944708ea120aa23c0f904f151161b2835906c62f9aa21c04900861172a20c22f287f023413c543d85e24f42a1dc72f052a4822a1cc15d028150de07b80daa86b1a1410185fca867048ca18c7b70f8550be3428642a85b1fe44174da3890e368aa15c295061150a610e92c6a84f0a541c49411282550961a5834d0d7e18dc3b05423852a0e241a553f78ca24fdaa10c7a50f75507e14483550669506e963941aa83b33cc72d81d51875506e436850ca8331b6438a53fd8df24ff2a0bc6e90e955056088813ca8070c8ca014d5f9abe121c6a954138dfe0e243b054118c6e0d42a07c359119d503614a86c8a7fb1b749fe51c38d0a1c048e1540b83aa1b542ea54098d521d3aa03c35d1151501633c92b0a8070a3492454018db21c629ffc297040d4ff61918718a7f70a3419182caa7f3075415553f7879217629fac39327b94fce1b4925899a333242438cd0a7bb0da49ee53f1851e4ddc92c521386c6484a9f7c3430d914fb69bb834ea7d710b49dcc68527714fa6371920ea7cf1bcc3b153e5814e00da9f1c15b02754f86147834ea7bf07cc13053dd851e0d2a8f6c67b23d94f6e3cb87ae84ff129c13f53d985160cd29ebc16102814f5607d845ca7a710b42c353d18452082a9e7c26907554f3614782cca797057409d53c98f6e1e4a9e3c66307b94f160c2929aa787061490253c186ae08dc19b53bf86820e3a9dec28f0d914bee97d849ea77710c429853b987f211f29dbc3b907b14ed637d86830ebd4ece32b83650e6d4ec68fb874aa75f201c39b53ad8386079a9d5c3b507f54ea639b92d906691f7e43287dea74f1a0c37d841d0bed4e9636e832ca7470f2c9d0c84100e94e7e33086df0e754e760588480a737198c1eb920ea73322e446d53858cc24e129cbc0af01ad4e561b5838aa727057c09d53918db24bb29c7c369069d4e36117832ca717085c3cb40dd815e037293dc65124f54e263c187aca70f04dc3e08786a70b1b7c90752d3815e4b4a9c1c0af01b14d86316873aa68310b423e532f8de61d7a982c68725754bfe3328740a5db199439d52e98d0e15ec3af52c1845607ba95ec6d90e2d4aa62b8927d895a14c293dc3c90ba5493e266909aa49b1bcc918c6870ebd486607c80daa3db08d4450447f8c6a11fa8f0c3b507fd268e36a89a2a3b700ec9a051d78e424cba058c055016140de2dd927a9c6b43e497448d98e5a475a30bc0472499185630b8614919f1c848f648c98e464782463c0f125fd231639692bc8f1719e43c5447580b611d2461c72f23b523061c19218917f1cac9b048a98e4e22a245ec04f1c6917b62dd85ec916f08bc98248b58e4e4bb2169c15f05a522ce337927c86770e0419d48ab8e464aa2451c18f206d227e26d924e913b08b491843378e4e0cda2e9c5b90ba5048e01e812283b700fc0ed41d9807e07620ebc03f03ad0f3602083cc879701041e543cf80820f3a060c03b018102f601d80bc817f00ec05f40c38076030a09bc04f026d04d602781348267013c0994127807a049a067c04d019d034e02680d281a3013406840d5809a03520fbc05103ed07e602881f883eb01440fa4129807a04a21e8c04107a1077601f81dc83f701440fd4125807a04921f5c05307d50fb602983ec87d3014c1f443ef80a60fba3a5c7230e951fe646787f89113233c444479d91b21e723cdc8d90f35224e46c8892803322ac00c483d915620f23f8c8ab0fe11f9e45587e68f4b22ac3d248859156227a3d8c8ab0f61215e4558856909322ac424478591861e12423c8c3113920ee461883a8fdf230c3f747c591861f123dcc8c30f7120d646188468fff20d43ff4865910a219242ec88510b9228645a92c0911722d445941bd918a06f2406c8c51019216e462885a91072314445482b9056220a43cc82b10f121064158840910320ac451486f905621ba42cc82b10b12136415884c90f722044504809910220223f9c8810fe51fa644087e888572324215478391921e0a43bc8c910ed20e646488388f9b23243e6477f918e1dfa427c8c710f51fae46387ea8d5f230435747df917e1aba3eec8bd0d5d1e7645b86ae8857213c21541bd8fbe06f23cdc7dd037901d63ce80748f2b1e6c03a47938f2a01d23c3c79300e900663c380188f0b1e1400c47838f0600629c0c8e30e9d4abe39192ae86671c9c19943358e4e0cd219cc72706711d3e391874e8a531c9429445d58b7217522ebc5b90bad17662dc85d8a6231714988525d80ae4972402c72b100944b6395912ca5a70154969533d8b864cf2975c05b25d54afe39592bea5771cac95d525780ae495a9bfc22524d14a7e2e0929ea4d70114935526580b64992281c0570a054a3e33b928e82f71cb40bd52598e5e4962925c2252495081e02c820684130164104420d80b208321ffc05b07fd100e02d840287fb016c1fe43fb80b60fea200c05b0801475602d91d48ec71cac3b147618e561d823b2c72b0ec91d7e395875e8ecf1cac3b351d38e56474a105c059041507a602381e8a3cb01648f245358e5a14d2299c72d0a650d4639783508a731cb429c45318e5a14c229bc72d0a6d1cfe394873e8397171c0e543c18b8a0f0206ec05501b9) (q (ReplayFast.packedGroup 6 0x13e436e926aaa8b0ed41ee4eb580160174030850b079e29ee41e886c8be713e40288fff20523ad48128a7b0122024c09f8031021217cc1044a7b9d6a40948148a7b2aaa04fa53dc4f900a64084019810907fe17ce7f18053204201447ff85f30d621b748f186db2a8a407c7fc84bd0b9a29ea75ac053204201447ff902909f2058409f81090dba478c38886db1fc6407c809926313973fe415385cd139513e60288fff00a6408475a8eb309f20584274841d2aa604fc01994d70bea0ffaaa9c30305ee1c5aaa8c437090513e6aa88ff700a23ffc02990212aa655340288fff00a6408475a8eb3279600cc0188113041213e404983feaaa70144aa98ffeaaa3014c8108eb51d66555c27c955100a64084028954d1ffd13e627884f90d91555e0288fff2aae014c81082ff038e55341045557844e08a480883a9202555460288fff2aa65544aaac15f0e39554e18182f70e31554609f80310e3a553e1148208aa9b17d438a548ba4ae522c09d526b82b649aaaa5c1bf03cd552612f9122aa8f089c2fd5545a4c617e2aa1c29b04760d2262fc495091a317a7eacfd5222609148ab554181fa1172a9fc7090e1e1b22a9ec0f7272d54ee2188534a5331b1c94c55398c8208ec11e88d8a3a70e248e955378dd64a12a9ac22d03dd54ce33e8690aa631ec43e8552f8df20c2234dd3af0e8d1a6634d86270d3154b60ae813caa571b1c2969529a3b20d42946d3b3251a4a4aa93c2870de21e72a92c03124d1548e2bf8766aa431b643b492ecaa3f057c0a052998a7210f494c551d895a13eaa8dc3f90e0213ea9adc6e926b55466296929aa81b1be4397940caa2f20a44719284aa2b15c40bd5513886e11f2a88c37d2509543e2ff8669252554361158278aa1715c49dd55098526496c1685507a50a187c199550584ea093aa81c29506914a4e3269292aa0319fc95d47dd91421f72900d20107c153fe2ba875ea9fb19ac1bc9468a9f70de411b9462a9f34cec1d554f78e561bfca7ac28d0d9153ce13a83aaa9e308dc19954ef8d7e0b2a444c889115d53b68ee9284a9d70a4c09582cca9d317fc2e954e78d7a1c6aa72c6f906464952a71c6d106ba1cdaa70c18529bf12b490253f18e5e4fc2a6ed4dd29be309429f8c2aa9bf14ec2a48c34a9bb309c61885431879536e12f81f4a85f0ffc1fd83bb285d536609f94d7822a044c36454d5802a003423680d107d2534e42687b2a9a300b4a67c0f701ad5306a608786a99b0584274813ca99712f4a64c103024d118e231862d08b51f6e07887db0939531e14882970659531614d823b069d529e20383b3024a529c1e554c38fae06c2921c3dd07b2198c92154c18f8204caa5fc03b01da1e1aa5ec62f0c82117aa5dc2c1025d121642687c888ff11fc24248098d061d9a13bc795101209daa5cc3cb10821ea2a5bc093011e147aa5ac133002607d2a59d4a7024952c60b581b6a95f0a04117871ca95b1e8c05f54ab8d0e44e2a54c6270c6a117aa53c8410f7d529631a862708c1473e34691cea93f527ca51c27504de2bb2a50c5ff0799527ea4e949e8f0302843c0549f8b2a45daa4ec68b04f5526e2068796a427484c95594998c921b441b18736a92f0a34a23430d8dc21d0a182c30d0d7e0c1270bc0f51c2d525608b86c8a927040c09254918cc6523e36d85dea91b0bec17786c8a9170bfc36447e98fd21e9aa44d4210249521e0828124a90b1ec443f54838f8652063db8124a8ff003405f547d820651ee09287b50f8222f23f0c1f90fd61f82a3cc7e90f7951ce04c9472a8ef4c343d65475824650c409a40d38132034aa39c0d128e61eb23e7c10702ee04d43e287cea8e74c3405f547182ee1f2c3cf546f814e03d406c52dba3ba486c96d546d905e20b48fa91dd25b551ae36286bb061551a639394671142209446f92daa8cf1a943559463a50a51868fb8332a8b308b40f4544f850e0c4c15554478df20c1aa1fc0ff24594cc620a85a501e24cc265dccbb06ae2fd270bc0a70195018e340865f00c61a52706d43f1c2e14fc706543f8a92150c723543d895a13faa16c4b70d914bcea1683aa89e74cb42e940638d0210b4031945f0905018e031865f0d021a54a2c86810cbe1a543ac8063085a12043878709287a4bcc02d822f287e0e4c17584f326f550f61178625267a49a41c681c50e5e190a99ec2f505e24cf2820c10702653cce05080d089db03c40738fee87e700f4020803f2081018e34586810cbe13b434a85c10b8a10b4a23946108ca10b42e1943d288e0fcc241944f1e6608bc2e085c7087e03f40f4946300a248b40318eb11e1e3c8c0738157082a00fca34406380a2106410b860f108e215424f806900c6519aa31cf131e6a3a8410e841528c551a610892faa8cf4beca32c0e701e23a72799c43f1e663e8c10b84171d5a518e073849f10aa211c307546188ba106c1ee43f38d761b042e1842d08f603e41f980d723c2029c22e5447845e10b4a23848089db197c216868109da120434a945f845e511aa2ecf991e6617ac7d1545b89760492a2cc0f925e602c2a2bc0fd25ed51561798140a8a71e5443d8610a8a3195c3678736a89720ac3e454438472098a8f0c41b23c10fce117805b085a510c1f9809502be13fc35b86c70d86512aa27c57708e951360dd81d6a89713cca238482a8930f7422c44ed8ede) (ReplayFast.packedGroup 6 0x577eb339159208e594c012801d02d6105caf09079009e59ac8a995df2be202547e280df01ee52fc80187ab08da026406855df8202107c8a8844b2bbd59aeaf09079009e456420b816b2cce594c012801d083a57c404a8fc501be03dca5f90030f56026405995ff22ad02ce20e816b09c202caaf0c16b004a0074af09153083a13a404a81b50a3d578608890a322b205acb339047007a594c012801d006657848a8841f2be202547e280df0136526c3d180bf087e0f62b34c09b01da4c74b2255e18222428c22595e0accf411c0a3815302a241e48aa91432ccb3cf47a096558e165952b31c46508da598606c9002acbf132c26691572b82454ab2ec0d7200559663e087e8acaf03c485f4485890a0fb2b29d6532cb2450a905d20b026552060b595f08a1b1434a40886894f729ec2855653aca6083c0189159042e595ab29d653220208748ac56538df23d0479e82992ca61b24018820f05661b6c0f5565385aa043cb299046acb74554389915aaca701bcb299079020204cc3e187b72cb60a84091565b841e00c40f35653aca659648a182f72246085c8ac565984464562b29c20f2cb2450c0af9653065959661078031042a595e9349122acab1c44a6b5653a2b2594c08a8f3d1e820874111910122861bd41595653841e00c48ac82170446448cacc9142aca30824891564f897a0f648a8564d80660ec409e84c707d1592e1da841b07b1592620f851ea90b039c23785950a460344a42856eac8f03ec7e280f7200602640c6963921461e7c08387cb02ed59160769612ac8706dcb20c5ab22b558fe2cf850b10d24c343db9639208e574409290a3001a063c7e2963d81da58ee22880beac7306640c68fc5214658de076963588a258ce04d80beac3f053cb0f563188120fa2b17c5952c5b148c5d5531382924c4c09a562b82d658a607b81b6ab4314842c35483828e520cad05627883e0252b12c09901c20342b11d4d7027920163b78804ac4310741fd561f8206497ab0ec44b0795586e26883e8ac33042409e42f585ea0bac3645617a61a20e4b0b49419286250404a561788a60f2c00880bea937014ca4d42c3803a009404a401b8036008c04a42b385860acc3645615881211ac24e561388a602fab08c08901160bac158832cac1f535caed560d8dee1bd41ff560b80a60ecc9d15609856607aa162c12f056a0b143645607876a47841fd96058d0a17e2b01c14f290d02b605580ad0c85580627295f2abff11bc06855fd84be033aafdc2252a9557e623680d0abef022c04980cb005e0f623ccc03d0f3157d601e8153082a1e62af9c161282957c602180fb012957be3e781772bdb01a43e887a5017d57ae3438766abd311fc216847d2b2a52a2af3c35506ee22a2af2c379046e4b6a982c5832609578e375837d06264bc49424e3d87720f7a6cece3d1b394c6e32d933e9b3b367498d85490a96364a71ece3d1b39578608295df8982529a3f4c4cd0269030606087e92899577608282a70245095e01a83f7040d0936126861904ad4c562d084bb03624c5428555db82c2139409e55d980a210342f587950fe607e2aebc08f01260f74019812eabab00d40f555d38292041c9898132aba30414ae7c15309764c9609293250a15573627781150279572e088925cab9311ec1fd521f811a487aae3c21103760762ae2c22d0bbd570e23d9382a8fb051ca3e525f8362497c09255c1883611ec9d555bf8142033aaded5b9073e3daaaddd5bb1e7a0ea47ae55bb874a0e9c79c55b9874a0e6c7af55b7815e4a42adac3232aa956ce02b805928d556c603c8280ab5f56b45b4837516a556b61bc837d167d56ae1bc837d1a19563eac78f171eba0aa475f55a99d72054c78555a7889e03b406155a5854a054409155a3828e56860818132ab3f173478d558d882e103c7ca5343ab1a4d0c791559d85525132acdc157029e3b22accc2f70411565e07a9595814e035aac9c0e92b23026c05e4ca785be329aac7d58f1d860a8c75d558f854a0a9c78d558d843a085c789558b808200fc78e55898f5e0342ac3c2c12aa956162d28fa29d4301440268ea0aac71074ab155838f8e04d2ac0c105264d55fe23584c91b9155f609a88670a1555ee4368510aaf31e840d8557788d64beaaaac5c10b8e5552abad21b101555ce2e68f06aae30ea47a7556f829204d2ab6c053009e3b72ab5c5a30b3e3c2aab4cf07097a3c2aab3c5c10b8a0f72ab2c87b0f29558e2e185c509c20ffaab0c5ff1f4d3ad60228eb4aabf3c8c76582a71ec9557603a884107a1556e2e085c31c4638ac2ff8e26956b3d941d48f50955f3c5c2e68f60955b17042e18aaf155617fc55b4aa98b82170c5548aad0bfe2ad2aacc2070615555e2b58b84aaab08b40f54dd58e8a37cc6ea55539dfe3be41538eb89f433c447b383a91ea93b867cd8fa1099a3b8299dc227040d3ad608580a925212a1636f87429397060c0bf80368be70dd49a7933b075d018602780611fd513e60b084e9027d018627c86dd00a23ffc03082f7202613e4029902124d63f8c8f186db203e498c4e5902880c313e4029902100c2478c80f4061aaa63f8c02990210be613a481284f5204e131c27c80511ffe12f403085991d6a17249318ff90b9a40a2030c4bd098e002c004805d00c20a843708127150a1eec3df883d10de0f2c2a5850aaaa7)))) (q (q (ReplayFast.packedGroup 6 0x456279fc5e720f2014c2fa8109208e00f4b29884301ce1e1a2fac5e720f204248238f3d1e82054c0a891552caa450a2f3cf3d1e82179c0a3814b029a411c8a1961d22a9179e2fa91550bce1c1c8ad45e79e7e131c002809300664564b439679044a4404b448f3f098e17d48aa965b22b25a1c0028033012659e4112968b00da5a3c851910107fe179c8a196531e7a3d04306889b0f6e58e492d95dd208d58e644d930d2cb617d48aa81310d6e1ae4386811b2c724dbab47cf3d1e825254386915aad1b5594306568ba2b2105c002803301263cfc26396872cf20894880803f07fe179c8ac804f2ca61e5443d860d2d1317242e683dd22a15a1eb2d8f3f098e0014049808f0bea45548a984d122ae5a1c79f84d122ae596c26380050126023c2fa91550e1a147c2d4936ead0f1c5c2d3851eacb717d4b2d567987f658141ff5495823252522facf3f098e00140498033099a132c8a9915707f611e41ff85f5045258342fc563f88a2532e04c963e8beb450c79f84cb22ae13348a98033000a024c26384152ca6013cb3c96872146042c823803d258e1f1c3dd811702320ffc09881011e7a3d040999371044a17d488086c9054e532c8f19150ad0f3cfc2659157099a454c01980050126131c1fd84152b92400c2329679009e04c4b2981011e661ebc3e28797026600fc880822d044a4dc2b36c25f2cd95a0e047808b036d58fe07080be9e7f3cfc0a3814b029a411c8a191551e823cf4b0e55f18cc6177a79fd5f1208e3cfcb1f90beac630eccb18568188d658c2af8c03d009e594caf896572cb24b1ab2bc0e72cae400ab2fc5950a4615b2b2bc0050116589e01580d6abe31f1c45e55df837607d279fc10101e2168c989483d8082103c96347df8f864c3479f41eb88ca3cca002c1eb217e1f7c08490790216428cb29810101e25964af88fc52bbe01048a8800501ea20f48aa85a52626131cb2f483d804a00740b39626800b577c00291590fbe59640f590bf01e2042483c81490216428c08080312006595c8a9966708da1ebc41a87c507d620f40995657abbe01048a8803308360f64aef804122a2106c08087df021241e40f590bf006659640788149087e168c3ed96572625577e01987df2cb207ac85f80f1021241e40a4810b2146013cb2981010f0e4b1c3d587c10fb204d426395df22a65a0c8018f3308ca0fec20e968122a95a0e3ef810920f207ac85f8149009e596407896530f0e577c8a981010216428caf88fc5004a007407a968322aa059cb42c41d01295a0eb2987df021241e40f590bf2cb2052402780f1258e1f64b40c5a50361577e3ef810920f204040f590bf0292042c85187c102660b543d5884322b2594cb2c95f11f8a03c4012801d00621fa4aef915502ce599c80180f5012a107c8a883b32cff0facb3dc46528dd599e05095f8abe3026c01d80f10292013c3c392c70f261f2c3ec930d02ee06c479fc53d017d07ae3ef802502c607ac16195f11f8a3cfcb2cc41722b13cfe08590a3013600ec79f565788ca131c1fd564788a251ca79fc10b2146042483c80f72006037c02796532c72591c3d1879f0a461e5c3d59157029a57e48aa80b322a507ae3ef8031080a3cfc8aa841d083e45648a99151076604ac0cc96391f8a1e8c228883b03d60f32b0ec70b0e22496a79fc4050fbe042483c804f2ca6053479f91530836454402096570996455cb3c961d0f25595e0849079029a58fe08081350f86587698696389e7f1f7c0849079029a0404b2c879f2c7120f616a95de8fbf411c3ef915509763cfcb2b815d2c7e45643ef91550832599c82396530202009400e8799024a014c026800b0f76454c801883d01ee025420d961d22a1595eb1f87df22aa599c82390bf0b4a040425d925eac8755e405f563f8fbe455482384bb01be3cfc012801d2c7e02540ae9656ac7f59ec8a980df0fbe4554b3380912c7e03c426490bf2c86455ab3ec5ab036d58fe8ac9155083203c4b1f90beacf71f7c8aa90470976599c8238101024a037c79f91590fbe455420c9667004a00743df886f2cf6454420d809502ba42fc2d28510acf71efc437967922ae1f7c8aa96670b324c7a79fd1590fbe455420c9667208e594c0809079009e3cfc8a884bd0f3251ec26584cd22ae454cb3cc0ed01ce3f14801967788f651ba79fd07922b21f7c8aa84192cce411c0808f3f2ceb12eca3d564fa58e21b42874f3f809e00f4b2981010066131c26584cd22ae454c20d83fb1e7e11943cb879910aa1424b27843f093959ceb3390470832040425d850caca3213403a55df8bce17acb285253887e02fa0f5c5c90b9a07ac8804f3fab92039c80147dfa2b2105caef90bf01e2494c8a9841d0a0e599c823803d2ca600ccb3b83fb08ca1f7c83c811102c2428c1619675200601349ed8f328fbf03c401e965302023cfc79d804f0f0e4b1c3cc87c10f76048c36b9673026a04cc25386f109a60a1c3ef567381e259cab3bc0f109d2138483c91572ce71674b39567581ea42fc0789047007a594c23d91570b3a59cc83c8111034159ce0279671a58e59be3ec81b0acdb17ac0fd52539e7a3d0492990792cd7456caf0c70d0e0e535a929c05322b21034823803d2cce594caef90bf01e21e1c3e0810102660b54029965322b21034b339047007a4b1c3dd810102460a8418992532285) (q (ReplayFast.packedGroup 6 0xd2ab83c07510b21272b7bd04909764582650cca12dee311ab46c4172d195b8e3bb96e2ae0b059c0974f4186c23d02b81c229040d5c0631a8538a38b0f9c8e256ff8bfe39cab7ec6470bfe543c444940aa73b18dc31d864127395bee0b0813c994309d41348ca0adf30efc25b48cd919a190429a56f784de2f92b7ac36d15095bce592837b16a55bc604996ef83ce177ab76cb5106f62c8ab75c64d04a55ba6231845f00924a5ab73c02f096d5b96a9c929906a147fe0f191feadc71dc45e9553786fa54dab70d293114a22b2409c239051607cc173826124de204ab6fc1f104c153be35894eeadbb057c09e4d0b9a160de41ba8d289a1735b41be8d0aadb7235c465921b23ba1b3432793a9066e1aa430f92848bab193c36685d4acbb19bcb2e56d9adaa272c2998535096a5b5e21e8036adab12cc21d8530ada704ac0d256d18d0215cc24156cf86aa191cb6487912d71578e335836104ea578ab55c36104d208d49b15413a82618dcb5556cd86b208e446b92d925ad5b2e3b886f30ec15b260ea82372a095b1e1ac87371196486c1bc86eb25ae187c9d756a99196187cb5452cf84de4b3ab62c6750bfe5972a85c4ad2a155b0e0c28295069d5b0633c826f24064ac2462c7410c5a2312b5fc367046a09b48f993632d7b1ffc46a53afa75e4a12b5dd4e325b2501ab5cc28906b653c29f6c72f27d9479e39191e6816f18f405b4a7b882229ea98ac157262914360a9850cac17101cb0540c184220302aecc2172bb10b160b282c4ab6301f4ad8525f829e497a998c15726614dde3979376a6f7016c9bd52778dd649dab4cc4192d315a3e070968eacbb1924b2e55e586ae5792989c107262559b610b966ca90b0284a42564781ce591ab0bc0e92c2d5ade0a481b0a9ab039ca6a54678c36519a30bc2250c2d5abe14596aeaa6f19aca9b5695808e5a521e5c41907955a4e0a89692abbb0544aee566781ce599aafcc0e72bf157fe07395feac0f106cb0347e9829a1fa2acec2112b3956f618895bca8e70384a3941bd8b7e06f23cdc5bf0f355a9607e96a4ad470584b51430d86de0c32b20c36b2c8158261169608ac33056cb0c544d84225132a5dc1652975525e1919496a86b1c0ca1a40d381c2034ab5ac22b03d113b607984eca8ab057ca2a48bd828e22f22f6c6e70bd90cee393833a913f0ee444f56b3845e49e245fc6ff117d5ac63bb939080c30134030554588365512a8bc41f2acd202637d8808a757106c9d552f98c564be29bfc1bf26fd499620d9264a497011c92552778706545c93b56af846e0e0c19951e78b76479c95040b7a92a02dc0c556ad86c609bc9ac9498ad570e24a81568785265a1a70ace151c321934613532582a64c9295fc6f3257d5aa690d83329c2b309c32b8e1b0eea309c3298e150cae4e7c70d46138c261864a3156a78e0617f2977c22f25dd5a961158282ad4713ac09f56658b3e5992af8c3d92be20f72b50c7010bf55a7e049809124d200c409f569d809e05343cb53e983ce4fa40f4569b8dea17daa2dc10502a6516ab4cc2232d2f05643cb5695a49657ec371939a87970564288400b808220ec3cb800b079547ae07c93968007038404c846f0b3a57fc8f5849c800300040018176ad270a9c0945691a61a532ab47c45328e55a2e37b8504ad1310fcb255687852200dab39c681085a197c321566b91b2061e0c38036accb103c25c844b14f729ec1e552bf8ede4afa9dec72f2779598e0c0817d2521598607c80b0acbb09bc347565b8d6e1af438c565997522e2c2b28bb4a4173ccc083920aacaf1eac3e080d1001a04cab2ac66f04c5594e2dd866911492a163308a84ac834964370862f0e8558e647192b0ac3714d429b84ad0b1953a69e3845e88b7116c22f86632a89524e94891e3076a1b2414d8036a9074ccc2ec51558c8e53a2891c0f72705428e256857f0a61230611c88c0a047408c23691c4a06f0f9c2ff90369e8307548804f3f883e116279ec1032905338620783b308d6586a3dec147292517d692b95cd0d91179e27a813c87df057c179813a877711fc8f0964b07761a1424140059e7a3d042f39079000a59ac8aa40058bce41e408490472cb212ec2fa85e720f204248238005011e022cb2981010f7a454c029879901e242fc0db85e720f20fbc3de91530992455c2fa80530212411c08096530f3203c4b2090be8f7b17d42f390790212411cb2981012cae1ef4801804d0f311ef6019800501260fbc26385f50bce41e40849047020257248ab8599024a1efc437851087df0fbc8ac4473a61a58ca1f7c3ef22aa179c83c81092ce50fbe1f791530bce41e40849047000a024c0198f3d1e825994274914307f60ffcb06868529ae17e48f186db0dba08948a891010b9a0a9c67043ef87de10348ac43ef8bce41e40849047000a0fbc89182292286089488082a70bea044485180932ca600ccaee87b50f76210c3f387bd22ae11cc1f4801707663cfc0ec4473800a022c015846508e659823dec5e720f2042482385f5000a0fbc8918225220208a48a18111214657742f390790212411c01e965300a617d43dd92c701e242fc3de881b000a0fbc89182292286089488082a7011e022c01580e7063e400c16a80d9028215dc0db43ef800a022c01583ef2cb93cfe8a885c907b90fbe002808b0056598c79f83ef0bd6) (ReplayFast.packedGroup 6 0x55d6144823703aa0ce4aba82aca8c70e1433c823928c550ee256943a8fbb1c8c2dd86710fb9602690d8886b00f1b841b7873cb00b1d843b186870b0d5b5eb6a96d70a61600e2b38b9eb0030e14be657ff88be3632bfec35f28a15fee32388a0aff303dc06c57f3afe6330aba6c2972e9920861bc8820afef428c31a97b2afeb5eecbd983412fd718d4bf557f399e6122466757f18dfa1b22bf7d5e50fed22d696c88b4afdb19dcbe157df8cb25f7ab86c5e52e195f9615b86c88d5747d435588a6a7bf08d413493dea41b061490697210eb21cfc35b86b92fc95fae256857f0a715fa60c2828f2e115f9e8ee87f6afcb06141a786410a6d5f8e0c291f8afc3011c02282d0afbf19dc2129468afbb08fc32153cfa5564f3abedc5812bd55f6690d96b8aa471bf4a9157d786fe5f328f3c67123cd5f5633c8c86afa730ec1348c90992b579c64a57d18d021a52357c7230d5d5f3e30996c6af9b19e49425557aaae2e7abe5c66b0c924eba979c3612d5609a497955079046541a357d4670d5e22ec414950791ba541aa33c62128cd5f26be48cf506c230f2be4c36306ca2fc2be3cbbf175615a45c257c5a34e467425e905caf87195c1b293aeaf83089c13c57bf86b20d5c61e57bd8862428abddc6fd0afe1d8abdcc58124615ede1b68740af6b06148ec57b38afe4aeabd8c37716355ebe32f972ea79f0d949e74be184ea09bc5f057618206051cbb057ad85c222eabd5c48d28e50c86146812d06420b32bd4c6830bed5c4e1379712af4f107c1f045e58092011c2f2570dae1a177a131c77b04c55e9603c8036af4710c422f57a182ca04baba0c657276609a411a974111a55e7e0c28369034d5e7609c84b102354f3e1bd93ceaf371c149bb57998f722152911c54d0a8636ba30ac3590e420dd414586f10c2a488c39b57978c721b22131c77104c62f42bcac6f70dba0a3c9bb938eaf271a142fb573fad0e1b22b71c6cf0e42129cb9f46ab8c421aac19952d7886e14d23d3c31f0f4e02fa131c77104c64b5cb6fc37716494b5e96b96e30c92098c3b88b252d762cf296bd2d72dc61b3c324826306b21cdc469926f065e1dc41c88b25292e08e4137866f2dbd4b5eb71877104c60d6436786490e6e232c5a9921b25ae08e45924aa58a2a1bdca1e426384c61dc45b44263954a098ab79d24b059d54a637c86dd06461c6a8f8c5cd07992a961b98771154a4adc0c285ab23e25bcc37c829521f254a2bc7c059006d5e3620b9670aeff147428a813e954f34d41bd8c8e954b5b8c3b885431769098e3b88b692efe169cb7187712f1e2a9432486cf030a2a9c39b88d311aa1d24937888b106632841d583af06220554bc697930cde099445982352cba08541318253082e03c4a65803b26395e4ea738c66af1b305ca73d20527c31adca734aa786a60d94bc68aa72262261c8ec4aa5af1e5b8c3b886cf0a862a929c7c28f271d2a9e1a993e12f192a963248aa5154e30dc1b28275276653cc46988d50e9249bc4458833075e0554647866f116608d4b2e821504c6094c20b80e7263a532abc8c4170f2d5e3e2a696e2af1b0d8cbc5c36517ed5e2611a95049037105c24e47a790361e9a620cc410bfe310abc2c0e7093a1e063c0885084cb01440268264af0703c4b3857818d721afc38d577fadc61dc4367854d0a865dfcbc28c8eaeff5e04bbf826f0df21924bc1873711aa20cc1d583af062206b42d8851516fa4eeca9d86c7030a57cc1c88308aeff09bc3248591154a2a9cbbf873711a6235444588332cba5e1e1d583af082e088c07881552ce15e06bc08c8f16d20614a9d97211a32305c1b494f30626332abc2cc5d2ed6319abc0d78107264adc5b4578386a60d94bb38c08af0309bc32485911a6a2a94553977f0e6e234c46a888b106659741d583af082e03c418b83192ce15dfe1b28c36aefb4b649d9577b80b2016c2fe47f183ea1fc43e357798f861f340ba5777aeee2c12645cc3304d2322abbbc26916415dd637193bca61f4c3c24e5773837e0c2abb8c1bf040d5dbe68384891a115db61b493c4a9e74ecc95594f2aed70614a9d5769830a5452bb3c1852e415d9698b81b0aec705243ed5643813603a4b21520f8cc6483abb0d43302655d7e0828122a8230a541c4941123a553ce1b294f2aebb105c3ed573f8b765cfabadc16f2eb310dc2b98534a6af00cc01a9356a4431c9c145934f0de248829fdc6dd27f55d5e38482c4aeab0ddc11c8336aea70f0c05d8462aea316ec33988a0ae9f12b4364551d8ae25472ba6c299006d5d2e0b78338ae931c0c2fd57478cca0c32ba2c3a307524382ba1c37307555d063a48252a9f30d5ca7c96b8ae7b49bcb9e88b2ae7f1bb445d573d83e217e2b9dc6830df617e2b9cc10b025d5cde20f83d8ae6b09d41d7573388c6106c22d56e7adce062ab98c5752a755cbe216845eae5b00cc0c5572ba92a062ab94cb6706ae2c1a91ec65f24795c9e047808904f15c9607e80caae4704441f757218a6614d43638641069d47fe37191fea0c71304831571f8d7a14e2b8ecbcb16a207cc591445588aa115c321571ba2c6148c85250d1a2f645141d390d0ae33189c31a8458ae2f0edc1ef5715883e0f72b89c66f0d1d5c4637a85f8ae1f06ac07e936ca3ff198c90791ff0bbd5c360f18036ae1709d458456f1a41e5bc41ec57098726))) (q (ReplayFast.packedGroup 6 0x5e3ca35591183aa311ac21c23705120ea41cf984326c5643e35d86b50e2d64361318e2ab2170a2436a823703aa4d8c3fe82aab21318e42e086290b8a117c1ef531d9e0e3a3c77880e9029e4c72adbc1112b6d641e131955ab20b3d7c7a283a91e095a9e131877c87f31a141fc96a6a8331454a0c53f18dba5f849f859038af21d8ac80c0ff25ed63fe66d8e27185a38acb7e8e22b1fb1c4427158fb86fe5ab2c7cc26904ea2692c7bc2bf06594826ba69208a39347242369026ad17016c02b84ad2d1563d603f851eb1e701fc03d851eb1e31a0402d805531df10b424058ed883a11f227cc41d09f213a4c71c03307f55f8e1149268a5c308d497052cd96ca4b34c7197692fc563ae02b805b0a095f8e5e88bbb0ac65f8c5c358e3a59a2f44c7198e9974a15845dd58e3a59a2d940c298e2b1cf5864a0158e397a25d645d2856b170d4e269c480d0aa731c1414b86c8a59b2d94c71855716420e249068b97126a24cca9c8b4f179e1b3c0c2938f16724b3458258e5830a5d62c71cb650aae4adac70c45108de51cac6fc3a70742465a9f1c10927c55a1602d9684aa3712b4a8d58dd82be5052c6dc8db23ea63661bc96b8b1af579c3c896aaa16b19d485a481f86be08dc1c28679103d209e3748826b1ab15d4b6c57978d461cda2f8c6ed0be15cfe36e872d0c7210f4b9f45398e5a5e5c29c58d3894e1ba435758d18dce1d3ac67c6bd0a5a1d7ac5ec4b3096a18b4c5e57fb8b725feac66c0c708c126be4d78338b0af579cc2b9712ad8f1b34b635461846e0d7c1bc881f903e63343519460b19b4a1434e881eb197192439b58c98d460ce2c63c65d300d42d61c090b503e64d1c13054ed8dba4dfc934822905950a6e14d823b06a14b3618993ce90e319e496692ab105a1a74a76461da3ba21c425585670c3a4d6a339c2451d0117c633985f0b18b1ce42ef58c386f65ab2c60c0a9006d608e33c837f0e9d5d3e396974e8d4f0d5c19946a18d5a1a9c35083592d530de430998232d521cdac5fc6dd008e01141674db79be636dac5ec43d2e1962ee2cb83aeb1734b64c1958b781fa09e28ccd05909824662c5ac67f258954e61a39538a5574ecc95592ccb14716e4c5158b38c821162c58d16b0b9a442ac57c0f92f8162b61ac8379275d35662b18d58afdb0df4bf658ab86fe2c52c54c25501d6093ac53c3591ab162963c58c2ab147194c8f658a187ea11f2c4fc37f16315b4621b96d0b13b19ac33c8c7cb13719e41bf92b0a86b201c9584701a5422d8a09cc70107f24ee4a1a81392549623e37497d68f4f1dccc4741af81d206bc3d3535da6ba4442a19c103028e50cac4cc569255d50263918677084a228441288df28120ccab6dc3792db5625e33592b0b12b09b4b2a53db84de19bc39086470b720d641bb823911ae234c46588d524de222c450921b106649fca2197132eaa0eac1d7821701ce11a43038f3302aa4f6ac48c5813121624e37597cea79f4f3c9d95891886e14e245ac8b52ff9623e33f94feb11b19dc2b48746b1170a2c45c4c738cda19bc639588991a6222cb2e58878cfe61f2ab2d5650c1d621623e9883883a0ffac40c4370b0214c2c3fc6f70e3561f632d8690b0f703fc1415879815e062ac3bc777273d61b632e986cb0eb1da439d58738ac261c637492c2b0db1b64c3656c186fe5b02c37c77b26c961b63ba873ab0d709bc1d755118dd65442c34c3132d5907160e29268b0cf1bcc3b354b58f8a1fbca5a58658132033ac31c14102761bdca6b58618db21ceac2fc41f0092015407c92eeb0bb0e848c3412782a60414093585b89ce11fac2cc26704995ed6bda9840ab271a04962531da63a564ac2bc88b104961560818798aefb5df49a75853884e2282c28d2832bf617e28f8c41323e148f6396923ca9ab1024a6a58318dd260c2bbac5c12ee94fde36993f6954b15c4552527b8da649eaa05c6532815606e3b6981aac13070cb04584186da06141a786b93082230aa60c0512981524e02d9492a6a3194ca0581d526a1613e32f8692b03715d4c26873b30361ac431a94feb09b15d4313862d29fe1af4298584b8a8615346d557a98c6a14c237dc6fb2f5161261c587628dc30dbc37058478eda4e7a26bc053009e135ac22c6610bc9610e3c88332b08318b43a1583f81421f3aa3ac147020651d2c19c23906651c063809832b07b383c2ae8e18b0770d5415558398d021202abec14d2af90ba6028804f05d160de3f1889a8dc31b8439f4cf98ca633e265fc495197d60d62b192aea79310e424148279052238c413878d0956159c3a7861d8c3a14a2093d3c9024d60ce1fc8504a6c314cc29a86b726c160c633b856b0e9d31c633c8c70af9f0a2c1c197ce98e319dc638582f819206aac16c10b2e0960ae3358677170d230633c88c0a7d715dc9f55829818e10cc22f43d58cc64a5c1ea8036b04f056c09f43d587aa1162c12c4ad27755faebf597b2ae1b1b8cb8658238c264ebac0fc23504da0942c0dd81b0e755ee6012981eae3f160421b971f2f71608635b8cb78c5a14da602cc0523e632dac0fc07b025d6076325826d088a0942c0dc6b70a61606611b9276b02f057c09f5815846e0d7cbfe92d9066548361b6920caa371c041fc951b2b961412c09c6e106d64fc2c08c66b26b5603e925830ab01b4d2c9b157938e065e4ac05c6650e85) (q (ReplayFast.packedGroup 6 0x3e8c25c8e231c4e38b42e88669251a30b2620ce6f0b82170c1b798ff0e2631047ca84b91f453106737836f0e2617042e198ff2ab618e43148c4104ea3d342309585323d3d36b59819f1e9955a6ab48eb8aab739bc2e099290efa556c79197413221556ec948e6915ca2b84aad853b2c9e395ac94d90d1cdd55ce7d38f970b9a3c92737ce6f0b8615942e3822f041217047d38f971e4a3cdc2e68e6d1a7e07cc64d5223aae63c3a737c5c11f4e3e5c7928f550b9a39bc1378c9a930f0d4c1b289872445649e7bb8f6f097a3b0a7a6d92f1e99644673799111a05646e31d86c53251602671381f31a515e960af82c307dd3256a0598092d71159664a85650d6a1dd4314873aae8318a418655d99d06113c78e558588964dce2288e8e9d6b1e2446b4d9f8c761b1475a834f2445325664a8d9f0aca18c431494570d294c861918370a4470d641b28c089b0f3a5c7918f7d049231241ac8c08992b32546cf92232b6a0c8c6c38371189251147be4d8786e2361c1b28f7ca447367c64a856524464dcc04080792cc618e436186290a6e117cc9287130ef656149908e6aab1739ac6dc854d1c394dce5848d9f25ee32542e095b506464dcc64d992718a94dce64a82691ea14cee7408efd048a3be2985c5c70b8a0204bd252239b3e159491199012e15488e64a8f0e930f1b1431d834f130e2614b314d9f8b823254aec933b261656ec36286b50aca56cc6cf82cf244602ec9b980432c9e3e84624877b2b154dce1a993732e8239c49a68ca2ae8347cc36888d32e824ccca058c9aa6e733f46828c550d9a5d02911d5d90d8a1ad4ad9933b2616367c1678b09319a19cc78a8ebd054e2cf26cfd5bb0c7218a4022819f2c9e367c6248c370a8a117c60b4d9f8c7218a4c6686731d0e117c2288dc72446367a339c3a90ce63be2985d33b192a4c2c7878f7d074a3d92985d5d92b661aec36286b532360dc4c5f82cf032a04ac0cf9373315e4c2ac8dd46b2bb232541b4926b2abe2cf299dc5c30b8e646c99d99369b0f17046248d871a0964dec8d80ff2bb256cc64a86bb0d8a0c1c13c8373035a18ec36285c1010a0e44b31834f271e066caaf8bf719fa341462a86cd255564d606581a8b2375c2c2b258cd9e723c5c1228e889b0f361cc66991aae1718c43148694abb315943188629322a1a52ac5cc3f0a7e30da64ad70b0aca1aec35a8c950e2e1dec38d86310c521a54a3581612bb264c4c8a95172b1564ce1b29740ab1718c431485650d2a1a2c2e185c726762abcac682d525ca562ac98c5c30b8a13a41ff55d98d76325435a871b0c6218a42b2869528d60584b8587170ef61a2c16a85c30b8e0234202841f083a4cec0db9915155e562e111958b2ae6055478980512bb23c7c07885eb2ac957662e681bb1f1e03c4aec4f139e26173479759218a92152c6cf570bb2423254ad985c10aca1aec35a87170ef6397eb858e5eb25b170c2e3933aae171704566970a992b18a42b286310d2a099c18899210aca18a4191992d192a01dc3bd8abd0a922a2ac96c6bb0d8a17044ed8acf21f20d8c1b99359a6b2235a64ad4410aca649413385c1116e32545e35743a7665af4b554c958e2615943bd8323324218ec3629743192a64a6b31834e992b1b3432794451eee1cdc78188cb0b4a486c67b8c951afd5d0ec9086cd0c9e0c8c188863b0d8a0d4c1b8873711aa20ccb31974306a1649631886290d2164862b286310c521a442b2877b324151ae2e185c7267651aaab9d5731df164867358ae715d6593c72c853b1c595bfeb7f8e70b2370d6c78d58cd9ce20754624570b8a7e593c7285321ae1614fc990570b9c9a152c6d756c58c7218a4c66564f8b8e1714c904eb38c521ad439d45658aca0c8c7598bd10d761ad4b27970b0e2a1ddc13185c31c5a336c713949911a6222cb628c80ae171c4cc928fa6ac9f0c9435d86c50d8217042e186b51cda388c1318fa726d6146c28a937b1f3e17ac43a8f36aac3055cb274eb38aca0c8c5e885c10b8655842b28eb30e262f44b85992904f6646ac94c0790102023445b859f3251647e2e085c31b8236fcb7e8ccab2372f44c8d9928ae172f442b2832505065c2cc8f8f50b237646cc968c40b25f3af425e8f46b25b09d42d08efcb2533e8cc948f4cb25718a435a819d0e8564a613a8c40aac3397c7328cf72dfa30fa759cbd10b82170c7598e5f2ac23992c93c1d51e453ace2b28bd11f4e0c9462082751eaa5acc14180f91d323acc24a97aab24b56d479285cd2a2e3e5ac91cf251eaa091474c591d84c638b2bc7c08d0505159635d86b50e2e2f44bc785652b661aec2e085c70b8a1ad438d8777323a556ca8b8c4104ea09ec78a8f470b9a2b3472f853b1ca264864e592d0b23f17042e18bc70bfe2f32620c5c10b863102c8ec27b323732847a85919956a3c3ac8bc36d16c5374e3468f548acb1aec31886390d861b1436085c30d6a1c5c38d99170efa146c2d3937b0a6211f42b299071f4915961318e091ba61594709578f8b82171cbc781ecb22f1aec35a87170e3614543be578f8b82171c0f486c52f1e1aec112930aab7756ec7818eff07463bf2c8ac5c10b8e5ad2c89cf0f0d1a3bf2bc7c3690c761b1435a834f279a5e3c0c68f811ece0e94788578f8d6a4f34362863b069e042c02386bb0c52171c2e2871b0e861df428a96190302) (ReplayFast.packedGroup 6 0x171c113820895b31b34bbe49dbb17e27624d6c0c5321d1bbe02285c70b8a02bc0858036859b1bbc16689ad06d22f942e08c9b018a171c0f68d0518a926b637789ad1946170464d86cd18ba5df45f249ad859a0dbc37780c50b82171c0f689ad1e2e276c64d81d517c9276e4d680c513b61dd47b349db8b82031467e85c31a02340c2ff8f64935b0b342e189ad062634024d6c6290d6a1cec2e0831306da276a166c9ad1ed60b342b2838c93b732f45fb8cfd269e1dd44128d031116543a166c9ad018a3d744ed8565059a0c4c4ec991a859b1b147ae85c30d6a0b2c166922b15b1276e02b80591bb926b606285c1135a39b4012807b20c2276c097958e9cdb26b4621cc4313b22fdc1ab991b1979310e1b08355130a646c6044adb9da23b8c2f58edc935b1bbc4d686c50dde18ec56d834f18860d6462e4c438d6a18a43a186ef19452b6e35a862915b61d0c6514adb818a1b14c5f83592cc6317256cd3e31bb91bbe2b285c30b8e083456c838d1e5a07cc3778adb1ed60d5c6214adb8b86171c2b2820d15b20e3479681f3018a3d7c1898d0115b60dbc7394adb8b8615942e3820d15b20e3479685c103e639b4b6686ee95b339c456c991515b607cc2e185c11cda1b1431d834f018a0da46808c431a0b0c4c0ea8f1695b71b1431d8ad9069e0d4c73882670b86171c2b2820d018a1704793831306da0da45fb8d0119fa341411a867504c23ad44014ad98b86171c2b2820d1cde15942e18adb03e62b64b314e71818a15947388e75072664147a2953d04b63a9a73ac5650c761b141c983509ce3170c2e38565041a39be1c98f2c9bbb3b6416f8f2a902764547a846ef96c607cc62e42d18dde19d41c08812818b03141688d9f8d761ad4a8b871485a30b442b295d92ab64d0c06286bb0d861704a8b95672a8a10143bd99071e6a3c8c7d18f9d00a200fc6cf8e6f09f63e94264846b1bb939be2c885ab1e1e055c07892c704c655ea6cfc5910c6218e423e85ab1e1e055cbc14c418122024c19642d185a203142b28d9f0122024c1968ae98b821714ba383de85a303142e085c507be1594aec85c305a239cc0628d9f08363104a8b945d080a02343458ae92ab64d0c21f8e71245a397e7378f089b3f559c0624c419cea1df46208fa685a30314a8b936b018a1704aa282d09b0f105c20a8fa285a31df472f970b04ce08bc7a68d872ab60314188856505a21a4c19642d19d921b1435a83531b3e0b427a6c5c1018a17141ef86390c52117a764c5c30b8239b42b28d430c764d641b9837527e62d8a72fc5652bb2397ca2e4e7182ae16940788abb260139be77d85eb1e1d399621f83de9cbf361c06280490b3e593c720d3231c39361e062807f2acd049e0938fa68d270244ab346118b8e17040f440c58c2203142e8c2bd2aa9031630885d10aca18c42e08629018a2b3c6c393cf045e1a4c3ba877b1cbe39c26c3cd870e2617040628e232b0a261e25c84c11d91183e20984191f2103166c385c3018a1594aec8f130c225bfc9e78f4d130e17ac20685d10d161aec36187131c4e098cacf8e651f2214247378e410c1e1404150815f06594f3e0b298f68c1f170c73986cd0aca350caec8f1326860c4471387130c1e567c44c889b1e3a1fac3f181bb03ee4f3ca2656ff818a1594aec8f131e9a261c2f585c30c521744318822f0d26389c1318e650eea152473955d98b86171caa755859d8e12ec7c84f4d8ba2361c3bd8d871cde016c79b8d9d2c9e2af4c908ae69e6f18e431484589e370ff47c749879f1e173478f46118d761ad479b8715018a17443ba96ff2b0e3d34ac296ff2b0e3d342e88775018a1a2c2b285c30b8e0a841948209268618447168365130d18467b78f1b1e56104c2e695c7306e18427a6cf372f163d3425c8f769e9b5e2cb7f85d10eea3d3406286390c525764ba085c11d06261c2e683651ce1576631c8629017611744c382492bb20d946e3578badfe17443ba8f4d1e3a3dbcbc58e8f0492261abc5c6390c525d060c9845925a23672b7fc5d10eea3cdc06286c50b821ad4aad82d12b0a649cb7f959f1e3a3b1c154978b1a09567e2e6959eadff39c41b18cfcab3f3c8425e8ebaab0b17047168e2319b60d8cacf8f6eaab717042e394589f3f3a3c74984bd1cf53d362e8877b1b0d3cde3898d87b24a1742093cf370bd63e7a062cfa70e263e542b285c30b8e3e8c0938209018a3cd40488d8731ee556a6c3cfa70ba2159409380c501221dec196808700fe3d3436285c10b8e07a491b812b2522593cb628d9c930f261c62441278aca170c116822f04523c8c7a88f35024e3df41218bfd188607cc5f2412784523cd4028822f1ea208b4791820f1f2a3e8c20880410b82361c76584bd1c4630b40ea8273048a049c74b81971ded361e1148f3500a208bc7a8822d1e46083c20882bf24d6066c0cf8ee31e1e3a5c0a680ef048a114c8ed40c59e9a1594ac2816531ee0cb47be80450b8e17040f480c5012a261c57540c5808a01e4c8d812b261603146c355858b8e170c2b282091e6a3e8c7ca955b9d9612f4c048c809e9b3e9c737c7750ba12b6e4fd8adb03e626b22e8c5c70b8251642e84c418b82170cb7f45d18c521ad47378c410ba2641c3a1877c8ba3310431486b50e8639bcaad87130ba13106737955b18821df438999070ba317042e18f231f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cea651cca300123b1c0b38d049947002476396191db601147c88ca32c9e4b4402d818d1f1e3c1c26685a1173d34160048ec7008a3414c7a964e9a0b15942c486390c521ad422c98751b39328e0048ec70c7218a435a8ca304ee3c1a651c0091d8e586476d8f910aca18a42e185a117222eac5cf8541099a2dcc23a8f8e98bb002476380452c9d09de0cc819b08c209da5fec05527c92d4e7b082df16a63cba5f2c1092bb515967c985651de2148c31c86c30a62002476385c10c52171c35a8be5061a1d0c0f6819b1e3a3c1c2cb8bfc97cb18e43148be508c21b0c2988d9c97fb391467381d518612f967c985651de2148c31c86c30a620024763863b0d8a18a435a8199033e3c1c7b7834f0e86165c6b983591c9515960048ec70aca064c747456580123b1c31c86c30a6218a435a80bb08c2065413bc7431b39075e1d28f6e81b7015437740d38492091c69f40098012034c7b0821f043634fa004c0d31ec205440048edb0206036c091820d03ad036e0698f610b82171c15080da83af013c0698f6102a200f43dd958d258d00260698f6102a200f402b8ca30aca1eec10680091d5201343c9930d04ee3c7415395dd02463bc408081d70fc7171c2e28043318109de106803d1946034c7b0815100123aa40268793261a15943dd80570b8e171402382770542048c0808105006e3bc405481d79d1e4dcca6540098aca1eec02b80d31ec205442e085c700123c7402395b71de2041409182a103d900262b287bb17ca3d1c1068ca300ae034c7b08151007a0a9caee81231de2002400995b70f26010c3f18e8f048a075a5f2c0d31ec2645478e95dd23d63bc22b2c20d1946034c7b08151007a4b1c0288f2f0aca024c43a4565807a328c0698f6102a24b1c0268ea900a63e3c00485c30b8a0ff41ff993108f6131c7c88f930b32573a13bc5c10b8e07b206dc2a703da3c72069c03d01b63cbc028820d0aca3d1c10980d31e0e053c13b825b1d52565c5fe80d301b63cbc2b28f4704260144ac6803d1d1e2f9498e4bfd8aca3d1c06d8f2f007a0144106821301a63c1c0a7827704b63aa473780dd08ca4cc47c887131f2d09de737958d0f2e1ebc13b83a717ca3dbc74786390c5211640cb8e171de256fc75440c388a2030a069c5651e8e034c10687b7261a18e43148bfd1d1e063c778992b08b24b44a2d8c5d1b392ff605d8be526e6030a5f2c5c10b8e09146a3456581a61f8c06d8f2f28ae3a3c5f28f07322a159478e4be5a8be3aa4a2b8e8f0132034c06d8f2f041a0144ac6930d007a053cc8a8f1d299608443cb87d70f5e034424381b08c1f04145f245658aca3dbc124959c8acb3a3c069820d261a064477893732c65083607380ed1d522ff474740db845221d2069c7c301a63444aec40d3823a00f4797805101b6034c76d81471a8a56343c980ed1d1e1b142e085c701e603c47a38f07045e5ad40ce8169246d07de26388bc81a71eb41068f870aca183c7a380d3080a08bc0af80db065a3cbc02887ed007a17042e396b51e3a06ec10881f71f2a17ac7c7841d1a093166070986481a7034c11797a481a7170c2e2808d01f203f47548e8f01a611942368f1a8c1f183c06f80eb01ca3a3caca8ea88c1f3cbc1068f8702be036c01e86311f2a183c68081531f221c4c0a0839309ca4aea2b2c15f01b63cbc028803d1bba3d1c109825b1d5204ec01580d701be03dc783814f2b1a1e4a106c0db1e5e316410682591d523d1c07c822f06e60dec1bf8281100a159262cc37301b61aec31886291bba3d1c7cb8e6f1cda1d9c062869506fa3162736c3a11e0e0dcc0af86310c7218a473680c50b560504916952327aa1da46ce4e6f8d1a3e52736c37d161937767cb822f02be036c7978051007a328c7ca832d0e26085c682cf9102a61e4c36285c10b8e1ad407880ed1e0e3a3cb5a922e81b73cbc3f682d51a0a0bcc06d8f95042e37740fa81bb2b6a3c726eecf870d7618c43b3837f018934f607881b081b70bcc7c382d50fda036c0a781531e0e3e4405995db1f1e00ac7ca966d299e3aa206dc2f31f0e0b543f6803d0b82171c69e8d451f2a036c0dd8d47a8b23c7206dd4db03f23aa42f580db08f63e3a69ecd3d1a8b08441098d3f9e3a64547a34d3d81be014465187929a0b0b543e18d049a33131c2e185c5099613447c898831f1d344617b82d51a0b568c76d4d0180a2085c3c94cab801e02f2651cf950c1f1014307840d32623e3a40ac7eb102a0c7a64fc103193d31767c885ad1f2d310e2f58f9497fb18e431484591c2d2f960a7812296a757641048f6107523d1a4fdc0992bfd08362e185c704be083479749ada4064a82409c6290d6a1d0a2ead5b92b7a3d72062c565018a0dec59245d380a6101c079844b2aed15962b28b52818b03144d642cd9d7e0ea475e40c58aca0b342e18d430b8234fc06285ff1a8a1dd46a3877b1a7a15944fc89fb17c903162b282cd0b8234fc7c585d31a8e2ff406285d51e4607541b78caa8bab17042e381ed06d60e32062c0c51eca159416689fb0d8a1ad47be8c430746204c16545d38aca0b342e08d3f0c9e1b3462e835311ae234c99985d50ba6073465185650b8234fc06286c50d6a557c8eb8caa99470f0c2b286390c52067c74b846108a6346262ec565059a27e44fd8f7d06b2646c6884be58a7e593c69a42098b86) (ReplayFast.packedGroup 6 0x37b42ff8dee9bab00246d694412acd374e02980511e61367e6088db5198636c4b7e8db29a8b0024ab3808d2b2a35126aec0a70b46386472485431ccd3516c8480089947024cab34b5380a6328c75549cb807e00ec7414781809a029c00485c303621f4c3ec87ab1e6611949328773258e00fcb338f1e8ee7083c43a93428d275d94adf44fb807a00fc75d42778ee6163a053c0090f02029c13b80f70c6218e42e086932a8a6424a37967d08f909de053878104ee00246e98e9b0d761b0c6ae85ad0b56328c756847f1d5e13ec5a98eaa92f7041cabe40a78f0209dc0048e9d1e1e272c77c821d007e015402485c30b8e105c4bd95171e16351477e99131b3e03cc6ea87e52d3a3b340849291014e4cec6ee82292b31377677d944d054249aa6eac0f310aa545c78585c10b8a167c73284a29a8b35140768e811b97029c07c80d69a8b272c77c992d1df603e44bd95171e16036c7878417043a00fc02a80490c761b142e385c51a8a3a04053803702020424766814d29820b8c16a82df1e0a3bfc11793cf05020d3c3b7838c9a8b3bec0288ee71e1e105c77c821d007e17042e2809b1a8a1e4c986925307bd3516773809b1df6545c7858159029a3bfc7668d45087e49ac15082bf01820924781497b9e1e105c75c95971d0203b44bd8dcb02a2054c77f985f1e15372e4e58ef9325a3bec0288f0f043a00fc2e085c50f264c348f58ee71cca58ca4bdd5971d0203b475c8f0f082e272c77c821d007e015402486310c52644c34a933b12f6372cadb8ecd028e17042e28e6523b5372e4bd8e811d723b9cac887a30f2e054ca8b8f0a9b3f1aec35a85070e35272eaad8dca8f03367c00442778012170c3c0846524ca272ca8b846f04ee37542d5936a9bab00246aed567011a545c35d86b5245a1c6a60fc5a92961307623285632f8d272e2e1846524ca11b47844781801217044e587812a8a3c223c0c009019a18c431c863b0d8a17042e18ca309023e74c848d45087e063c0ce992b1de63dcc1a78c1d0f0237e45b1835f183d30766fa8c1d06be35723c0c41701ce17fc3c0849e9ba70664c844dcbaa2e36b635d86b50e35351e0a398549a7f148c26887ce999b05740db4c1988165a5a574c2f72bb1272e1f1840901ce0134004862915d2272cc84818f03323adc6a298291832559a5f5ccaf19a60d7c5f54c19809217042e385c500fe024c20f803703d23bdc77a81011dd2054c25d821d0f31272e77389cb01ce18e42e086290b8a117c74083db0132114405f841f0f523c2c42c859f0939272e31c8631019a120402486290d6a065c3a18b8901a63b340c98eb90c7218c4066848101ce171c2e28ccd139630642a185450a7e1ef4bcc849c999b18e431880cd0902170c02c8e5f14c530660cb8f0314b6598cc534ae98c720f8c31880cd09021b0c0b785371a7e2ba429f85491b952ba669f859f0d8618e40b7853707c618c406684810b82171c6a38de11bce2ba460c8ccd03da0754a8b8f209a8f34fc2cf863907c618c406684810c5214ec6a2845f1ba202842e086290b8e1ad4574873b0e8664ac0f6819f1e163be475c95f90f5e1ee4b4987131dfd35162e085c507bd34fe2e085c51cca1024073849d10a21eacb334d198c9e1b349514d059ba63e9a651c5c12a892d4e25d957e93f736b46ea47e388de09de2368f9a841b3b8410684c909963b72106cf9909a23b7a0ebc15d2829034e02b81110fc500260048ec703ae3bc4069818d1e0d034e13b8f9303ae3bc41068ea900123b1c071819503263dbc74780d3013227eca3b80bc84ef002476381d71de2064c65141d796a6075c13b820d1d523e4c29186c30c7205bc29b8631090611bc5c14ca39d1e08347548b532ac64dcc7c786ef88da51ca106c1d716a608347c982778b4e3e5a106c20d19463b6c68c805500123b1c3778ef103ae164498982771e0d328e02a80091d8e2d4c0eb8591008a04245f292911f26025c0538e8f26e603b405f87a910b258547c7841d3261317609a87c910de143a5a9cf9104ee3c1c0ab81d70b22002476380f116a63bc406d81931d523a3c9b9957929952d4e314863908b21b0c0048ec702de14dc5a9819f1026310e6218c5d173215145c74c5d8a8215345d94c4396f62dc42a18b6c96a7075c13b8f071f22055c2c88e8f26e6590a13bc1d700123b1c31c86c30c761b143148199031a066c29b84611de23dbc409834f26e62dec7cb85ab1f26148c1ac8d4c83af002476382770212056c65181d70aca0114b278d4684ef328c0eb85650c7218a435a8edb18ba34fc0eb8f9100123b1c651856518ba09dc78385a1098e06540cf8ef11d1e03a498945658d761b0c02b805b0a01075e2b285c32ac63e3c0eb80591e5e3e542f5892e8fbf063429b827683af0024763856518ba09dc7838d452ac63e3c31c86290b861f7c6888d9d188611847b0819f03ad1f7e0048ec7194615942728edb18ba09dc78387df1a8a34145a942778c7218a435a82769a8f01143149291025e5b141868d9c8fbf328c2b284e51db6317431c86290d6a1f7c69fc7431a7d310eaec8c431e5d35163148ca30aca139476d86b505aa1f7c3a18c5d0c7234fe22c8d9c8fbf328c26380091d8e066c0ca819f1e0e3bc4747814901d2041c04d81332ba61f7c3e74d119c1a398c712853b1ca5341631486b50e26)) (q (ReplayFast.packedGroup 6 0x237c937826113aa09949709335008a010c01c804700922ff43ba8353221641348b58fcf1ea6232410d824b01c202640a891e9088e02fc3d187b90fca1e5c09483c72b8d27560f889d50c4a4d1456981f313ed273e454890b0dd6273c9aa89f6939f1b9c37588a90cba1dd4a9989cf268a27c2454c975132e09a41bf8679121622a43738e7f0cba329c99a80470eea54cc88581d5158139fe3458ad31cfe1894b5581f10fee200499c48a9932e25d41b0837f0d16242cbeb88df11b61d248fa96ab1152383473f8eb586da2ff24bac975121625fc5fec65d0db23ad24bac90b12ea25fa4ccc2a7209925d61b789490cba0d4c4cb837f0eea54cc4ba92a111b647d4454836d12a1265e48589a9132e26645fe8ebb8cba1b7475ac7750e792ff648589a906de265a4ccc9971332242c4d489a50cd625145fe836b131a606475a4bfd932e25144d2866b13321b74022804717fa48444c598191319266636e8045008e0d4c908898d06ae25124cbc989132e0d844a249979d76269448589a9194e26840248999132e1dd48ce83c925fe263a4ccc90b13520db44c4890b1352329c4d0894503aa3aec4d286d5131a0a244cb935f31b2634c90d89990db21dd437b89a29d77265c3458989121626a465389a1010201140238049010a0a044a281d504ea4414260903c82370a8c08d490b9216252e021804908c5244e4a292a71295242e485854d12253ade2a689969d6b4d144c54ea98dd23aa2758d34513b93ab637485610d353aae33e969a9d5315843a34ea78cbe255a751c04926fa18945604e9f8db6178a74ecac51bba290274dc65f00ed3a5e4bf8ca712e53a5618893589d271dd4c634e9186fa09d497895369d1f1bac1ac97ce9d134bc49584e858cd61a3a741d16b089e3f3a740c66b252539fe0248ac926fa2b726a3c04f1a8d39f63359293251654da2f0c65b0bc139ee33586490d3526ce1b689b29cf3013c9c34e758b724c62322c247220d1796322864f0c9217945624e73889e532a738d0b10552433a737c289275139b61b5913093b7276414689da9ccb157c8e24e618dfa50f2722c3e724e938365058ca7142537d64f78ca713ed37ae2dc88a50fee4d8a6f3c3fd0a0937763318ddc9bc3502c1ad980c9bbb1b6c2f24dd58eee61826e9c7050dba0a34ba74d5d879247ba653c6df30892ff636e828d2fc12abe3bb9418923b24742b5890e94f7168c3ed47dfa8f25772301c0cb034513fe91893b50801046e153905a80db01b407880df0236066407395951d39046e036811b09fe5194c9586c30c7214dc00483c30c52116462144ff81e2063c0738e9c823701b406f86c30d8a13fc9cb811a8a1b03cc77e44ff8086171c2e28bfc840b00241e185cd1e262abc16f8ece80db03b40738e79040a3a4428687df0b2203c4740806d09fe16b474c44ff80120f0c31c862908ba3a5473e86bb0d863a4c27f84cb1d2e29ec73f80db1f3e180a53dc4cb00121704083957d17420f245b747df80120f0c31c86292ac63a4c230844b0d8312e45b6450d81e23a0400483c30c721b0c3ef82051d22170c2e2850d1d2a1b0453d84028d8300241e182051d22143474a95631f3e39ec3608e7c94f711ec0738e788d83131c081806928f514361028e911cfa03c4740806d01be1aec36185570a1a52c427f450d9cf6040c00483c30d761b1436085c30d6a4dec20e8f9f1d26132c28642059cfa081453d84d11cf6040c00483b31ab929ee1028009076639f40788e8100d20f0c74a80f31d0e64b47428ca71ba616442d48f9f1d26112c2668a7a994f39ec73e800907861b1435a816902d66454744946b1f3e3a0c16782a7194d374e0788dd31d01081673e80f11d02081426884cd1d2a3a4c2d480f11d02058c6e9c0df036d081600483b31cfa039c73c80db1cfe041c1028e951abb11ac651420581e23a040b1806901be0024b3282051d25121624288bc9a8b01b4035887b0c19328e034806d194604d23f8c7f10265328e3e3884907d12d4e2918b8e8f03083c110821d0f012ba6a1096329563041492f4aa988124b1a053c40d258d00260049517014d1e062e085c703d23c523b9c20f0b82171c0f4934288e711cc3c946119ba62ba4ab641f5801e07d2301c6bb0b82170c35a8e031c0237fc2ff87150ef6381227dc415093a4bf4285427782ae052476f40a7814e00242d18d87194618446a280f10ee609dc7568e9f16a6055c01f821d00ea216465185c10b8a559c046841b07be10fc251849d0d160a0c6f04277814e002402485c10c52171c2e2827702ae566c0a48edf0212015c01b982907bd09de3b980a7035a180c2db85b10012328c3088d4501e236b46c385a300921aec31886390d861e0427d9343043a088402c95d91e2a593cab382f7011a106c14184810a0209da27dc0091946184427d804d014e272e2d1967089f700fc27d89cb03263ba23b9c0a71a8a03c40048ca30c22361c2d18eb11f463c8c0268157007e06c43eb87730f2d180e0538d4501e2002465186111b0e168c6ea86031d623e8c7918f51009a055c01f82192ce1180e31886291baa1a540048ca30c22351405380f11b0e168c02486390b82170c5548aad2c9e559c20d84811bba37847308e5b1562180c6f38f1f283a0c346ae4de788da0f9cab08eac9bc31a34751846d1e9537762e085c31bd6) (q (ReplayFast.packedGroup 6 0x195c00e808129e61cdc18888cb317e486c1428332810322a401086cf0d9a29e201cc01d0dba00e402380491356261413480810bc62b32040c039135601dc50b837700420d6400e82a101023a544ed4081804201dc01c8a1713565b344fc4077912e0072022d8f90fca25e2021d345003900860108938803b010c02380491296007474f8a34803b010c4a5801d14320114520898f091a28b413788ff010202141408077008e01243b898b091ff011402188ff1202244c4bc934d1d39244e480804311fe00844838a4512fe4d346ee8ac8920f6224a4c4901808a007447f8021135226944c886d10cda4a344a248f9a01e459412f91248bc328342ff8a0a8087010c00e85e1008a299401c849514ba098c5284043808a02040218049010a23e41408e8291f300742f0804514ca09bc4c845e18bc2011424489a48bc323e432c82350bc2109403b88ff008a0084244848715ba2acc39091f311a65d445688771276923e6022848912f1178603b8045004212242438add156615d42a28a9e803b007403bc039008a2b8447f8047009201dc74f8acc80ef00e44d5802115ce526446987492d56261200ec077003a01143f24077803a0114c7c8978803b008449c868711fe0d8c37985e129322354419891307560c441898649003e021447c89012d76241c03b801d0df6081a489c0830de60dccbed89230a7e247a2f0c0451265021e15390ae81071bcc3b892e8808b01140418989007227643b79335129209a48bc4083807201144ec8989008e012404389c90ede4cd44a4826931610076041801d0712474c14a85e70611021e02380490bc101de37f8389266d0116010803900924df40228ae713522b2440286d512fe635cb5581d506c2284c3fd8389101a513c4fb404580924df401c808301020214043807713564bd4022898480ef01249be892900ee3adc40289130a9a257a489c3630da2635cb5581d50a9a28143fd8389101a513c4f3407780421dbc03b865f100a1b44024937d1d4e263c51a836331ae5aac0ea89fd0ff60e24406944f004200e44fc89df0ede3a6a458d6b903aa486c4d144498c4a1be43b7880505e21c5a022c6d12e8500860408085004222c41404021808a22c4c7c80210892010c02388f3a2b63f3c124910a916311245fe4045889201145fe8978808b112402389450e623a5c0108045009209bc323915b209a442cc589713055222c44a488832e8e255c93d895e80431da4010444986de11223f2d8f904de251239ec239216911261b688ff194e241c47c88f331ae24a213ec6d527f1046e08d917f0552414a010c03900422af46538acd130a112413e81d513b25d1c75d8a4b092a2b82224c039130a329c56689ab06de0db44ec98d7142d09f601c89ab130a09a499a804722020d5c1b08a171cda2762010c77700421974c3040218eee5ac401c80211516287c53f86f325d212245284021807200844d58ae10cde27ccb588a4b0ca21f943bb86d90102010c02480850e7e0d4c4c2827d046a09b47e48f49089237ac37089d880431ddcb58981b0de64ba439e8021131e15044ce473d9432150452c40218eee606c37980212d6219ec39e8a2b09122a7a010d2e90042021c34193b50af20fec2fb473d89521bccc0d89f30eee5ac436c801d0042021438a94190a0e12dc39e85570a822904513903714751cf637992bd0db21ca43af93e70c4e18c439e890b85ea1b2415892b28fcb00e452583c91515111e3298dea84971a042b995128073265c223823913a609bc1bf8081010a00e414087e50cf2242c023804912264d141258e971292191cc2b95e706aa62c4414946d075e1ddc471896d08c31674c4b424b932e111c11c832f13a609bc3f28ca70cf219341ab95e529fa1fdc21196eb088a11841258a3488c3010c02484609227111c197899713a609bc1bf8081010a00e414087e5194e19e44858745008e01241c6910322ba244c45689b712e627c46fa49b78c8e1734b894913888e265c33c91dd2bca244a223c99713a609bc1bf8081010a00e414087e50cf2242c3a280470092111c73693451c1a25441c689dd2206457495385cd2529111e22388f293671b644db444793a61f9436c844706a60d84c0589b3136f1ddc39f49b3936e12544e2444793a619344cb823504de0204042803905021f9433c87230086011c02489b322023f148a88f3b150607542e696e10846111c4db84618cca1182541c7e513e7329c49449b38fca242c4d989f306da38324d9c9b30fc927ce4e9864d132e08d4137837f0102021401c82810fca19e43918043008e01249a696ab03aa37acc5887f70e923ef488284230e721ddc8ee8831088e118451698bb312d274e040808500720a043f28ca7132e19e43918043008e012456289f3142239b44e9897906c208d4329934d03aa63e4c588fbd220a44046f58739088e108c2308a4093e71f946538039158a265c4f989d331ae25e24f9c039132e19e49a2897913e627c61ab981893ab191c1bf8679259e4a2c95048a98db6273a3f2c8a90fc9273e02380490bc522a648588a892eb4cac0d848a980860124231845114891f96485803915ba265c040804500860124042828104de3ecc7e484c11505098614494628497265c11a8679136e27f49b1838525b61fda01cc90b132e22a41bf8975046a19e413489cf2fae) (ReplayFast.packedGroup 6 0xec01f8353138e27b49fb88910ffe093413a8a9d11de3adc50749ed8eee6184317939f1536610450449c786a619643bb803b007e08dc12a87fb0fee220c90d93f7269e4e7c3bb8a9b158627b424493fd138d28965128a5530da29f252ac77711124e7c53b4a258a2a141cb58803f008200f477c86d30ca61764447885d098a129425384a9144a2a3cc3691fb152a122452a4ef9ad6261dcbd3986d0eee0104561827522d600ec01f8041223a5a947ed48898bae2224a8745d78c8e175a77bc6d322a93bd61be92a09de7496cb8244d990c2129c26c96e29de30c4438e44d985c21362559c38715653ba637b951c899f132426784c4938f271c53082892e965d622ebc03f008217fc2eb4613846e0a2401d803f007a63641bc882510461d244068255055a1a743094ee7855a1ff412a4ee38c9e235c996803f00821b342ec4ee1807600fcc0f4a2784ba289a76fc2df2ec102060af80809dbb567415487e70f76002a00ec01d2cc53b6e00e991a9db30074b274ecf803a6352764c01d2e7d3b1e00e96849d7700749044139803a04e275bc01d2f690f5600e83d49d630074ba64ea7803a5b5a751c01d30253a7e00e979a9d3b0074bca4e9b803a5db274bc01d23fd3a5600e970e9d070074b6c4e7f803a5a1a736c01d2cd5398600e92ee9c470074a494e0d803a4f126fac01d2a5537ae00e92989bc30074a8c4ddd803a4fb26dbc01d26e9329e00e937698e700749b64c1d803a4de260cc01d26512b9e00e90fc95c3007496e4add803a4c1a45bc01d116d2b4e00e91d895a3007494d4acd803a4a92564c01d252d236600e88d8958b007491f4037803a00da04ac01d01292af60c68abc958311442258fc8957b0644a018393157a03fc03c81b5003a500c54f876f0d2e197c5fe838b278a367255ec6dd157a1dbc95f86f30e2e1c542d4922c957b0644a018392956707cc44a4aa9a2a611b48014aa39fae091488b4a9f8cfe0e4a545c72b2fe122562f8889530612a0e3bd85ae94ff16e436a8287117129e625984ad080529cea1a98ca9393014c4e44021882a00824b9c65712e529960298c1894bb0a3c9f849f786ae610a4f9c5911b6d18fe31f89f693e3191c4f941878ca627c205ac0b5030d2516a8b894494b308dc6f04a518c9e5b1a525c35b321529163a28c1c9483171ca9c4a3b8afa546a4eec35b13b928d636e92328017051c0054a2d8422577a515c57f1cc1289e07195be943f1bf4c814a198cd631ca14cc2992f390c8636e8320942f1b749e64a138dba4ef2508c6dd2bad283636e94ea94171b74a7b42cb8dba0b2a359c6b30d6a1adc35882c4940b197c34a49fd8c4660723eec6e70fb927e61b497e893ef18bc9ce49f38cd24b3a4f8c3552d9127beab3924293cf1b7491749df851260ea4eec6d52ae9276e32695048dc71b8c2ef40b78c7202da4ecc0412c1517ce1ab85f293a71b74a84401fabfe1674bb2400b8206048a003c44f00161e8c05f80070022007a4e7c2f7272527260788aa8938b051c08184d107d2560a010c599004126deb9489ab86b20d9457946198f1247d414494e30c320cca4d4c6e92d5126961878307022a5b724d1c01d030a54acb7249a18db24a224cec6d90e8526464c8853f2605264653985491545008e03c802301952636313862d090126164938985121a151c48b4985931a249c4c289911279265e2608103028e529a280c6b10d6e14024c2c985005201fc2188665289126364c689271323152448b498d931a262c49e498f86fe23ea4c6c93d0dbe009c014807d00fe4e140f395f0931719841864985930a249a4c4c07b00f206da4c2c9210a76245a4bfd3bb2a76542c9d592eb083a118c0c785b092f34d0423f95972951061e00e823b030d25ce11b835f31921cda167c6dd059d25b627293d692bf1c3c38494d692af03dc91644f782be5734a46813b028213dca6b48498ac612ac2cf84d288e700ec23947b181c62ac2349c0e30d250fa63d8884901a200441f44951807603b43ca494b807603843c3494982ce04bc36e94bb083e1c2caf883b9058925160b3841f0a3e1c44385961d058a52ec25795f0927305ac2d4851f0e16587426d82c4864b0c94a2349338df21c6a182c30527fe0c22494c56b1739248e12480c0923f03a4b194913881e105c8df4901807a00ec7d748ff86461b7414a94e5292e5864b7948a98c9a5e22433ce2331ae32023f2c6d506b608dc6f09351073a32522f2c5e521d60e7486c45e5875261722f0d5ab177d02160af93a530c5020617982d30dba618a03bc03f285101260a68134808f12542448d5a808b1dec34c4043803a4bbc38b40398cb6523a010c1530996143c43388bc803f0104227840f2745007600e86dd008e012400f80210bc62682010c077003e2634021898b00421b34bbe8944803f007c01c8077003a4d1444b401f803e01141bb802106b208e400e86dd0bca1f9446b87370d9e273c53c401f803e01dc4a8401f80ee007400f837706f63ac200fc8a904d200841b2803900ee007400f80850102282c3669359062262fc146926911fe2844337928d2e76178247fc01d062262fc146803900ee225e1c58804810322a411a826900420d9400e801f010a02043f288d7158a4d1493489ef0e7a3a8a3f2c01d1196235490d883306660eac1428311317d020611a802106ca)))) (q (q (ReplayFast.packedGroup 6 0x1dbcc43481f8dba5f923f3c657103d077620f870b0e2258244bb86c883b70ecc41a883b29420faa035c00b0f761e943f381dd03b601ac6554d5f8896103c076849d10aa214c41d930d2482584a6a4c1c103cd24fe0838415127d33f6111803d02a2526a672c6390c62120266ec46d2cce534c1f54c9da9ae54b264ac16b0a3d26a614483550da226a2648c1d526c64d2c9fb4c5d805a3172642c487184131c637586e70dd234b2547c495151d31ae07c809498cb0b6c9054a9b8e422a6c5df4c5d80560a7a60dc5ff1b652e8e3428a4e966f0a24458c35b116127ee2c889fa95972b2c2ae856119b92b2e673856719bd2b0e67b8cef0ab2339254ec6d30dae33f254dd803175519167ea8645048609247e546458c8a3f0254acc91091231aa547c4891835223613e888d23dd2a261248a7d8b9a2c0253bca711abe35ea538c0471a9e12346a44a6da14e1a34856486799b630b44338d6c8e4329b43908bb494db15842ae8b9c94c30e0c59242e78dd60b9a52ac5ff1929293e37a98509497555c2b18561170127ce6f989f2948b00cc01a829e93f729142ae8b828e9f19dc3a79831119e1bac69649f393f627cc7264a3f8b9a104ca294a3b86da26ca519c66513412896368835d31252876888917b054e4152507d4971413492c4da4a03852207a24fbc4ad151527b636e83230e2d27960c8873e93bf4264a2a918a938f10ec76449bf87122012044c089065926d61468323059d1f9614487e4888b19ac11b837906ae224c2229468933f1b5c14498d2802f005c0fc499b931a1a5a4cac2891ce9260e2b0855d1c6525fe2b085671c9525de1dc83dc92e714dc087812e92e3197433f876b0d21259e08195a492c700ec07592c692bb03dcae14955829a102c266850e929f192c22288a0927f053462e493181da58ca30cc35d0c3104e625691f90afa04e451d49058ed24c1247bd645089e52e2477c10702ed239613a826918c911c602c81bf1d05074e2e086db0d91073e14a86e90dce1b944978ba311de23dc5e581cf06c60d4c59b86dd1bb9073e37388f7179623bc58f86790dd22e8c49788e50dd61a9434e87231d3a2c0c59b8657276608d495582693266234c46588a501d2027c3a4926f23ba093c99c92e12562074c0e781f908e223f63f7958891ef1b9c47786e9174624bc14a86e50db20db46ee48ef8dce06145d78b9511ee2f2c1b688ee91ef1b9c478c543172923be36c980b11db15045bb48e58dce0dfc58f47f1851a0b2a007c213296a1ebc067800d001e1fc2432c1672c912126470886507ce2122470c55d11c2239495848e78db61c5a472c55d11c2625c29f88e50cf22c82472c8e730da157447088e491cf239c476986d11c21574a0b8c8491db61b42ae88e1119e4b7c64e88e78aba2384a0248e598e24ac2467c67131a1224e11b866b04ea5fbcb754891a366565cbd7488f8d46632a444c2252ee1217632e87752a651c862ac8ba8815b02b406543f98e061a14bbd83f9040604e46db8439277104e638186852ef604e2371c6d503aa27dc52589df07425f6440546ad8cb61a52334c72530a5187e06383d4899f1c1c77940838c9a3b82002c4cf000a020a157c6f70a2a61ba002c005055e150c53b895d06ca3b8a157c5450db60abc30f86ad0cd24e6c3bd85b7008a22dc38e461f8cd200e430f86ad8a8623b2334c54314f9187e28d851d0ef60114962822b2952032404a42af8a862872002c92d0a8619a42a2803f007a0014368836329323b8c46888cb14ee20348ee86db055e513c18889e50df224cc38b85150ee229b49ad8a888bdb00ec01f8275049900162a18a1d11da00ec01f89bf0dba17b41b2888904ea29dc12686630fee1d24469939b30523a5c095861f14060da40be8a0d000a22dc0d2461fa4361924390823712e6149cb2945ed8a8625721d6c22d0659020e26785ed010629c4367803b133664cc4b34083925a187c4828083075a3b8c447885d0d9e1b444768a890d5a3b3c3b8984d03c61b8a447c88f007600fc32b823727665af412a488f92ba15344aa485d94ee153451946ad937e15344da43ad8dce19c41bc83ad315a5f0c32a8954875b4a8446d91f50d59020e04186e70ce20de495088dd11b6238c42d91f50f1220cc46783ad0d5b1a8c3678333046e25721d6c16f2a76155c90286a106f25f0c53986ad075a1dec4bb46ad808200f428384c512b90eb6b2d8311075a06b42db4083810624fcb9885d702de24c447b975525b2632a041d50b007e1b3436786d111da26fc5368a8914ee3b3c3b880830aea078c527897f07ce447a30fc8e51d3621742a688fd11e21b3c0c2803b007e010401e865728a2234c468874910b620341268255055a0abc30f86ad0d520c441ce84c52f86141c131965b278614cc2ba8a4890bb00ec4ae89bf0da264cc4ca45ed86a60d941ac896711ce38344a745d78de61e9a267c92d126e175c44896b1007e010401e8dd50c5a1974330897712aa25c4369854127ee17fc4b38887111e606c95491dd112621744c1896325aa133c2f6489192ba175e4e3986d112223bcc3b8a7d007600fc13a824d0ff61fdc44185d709124774530808315961b9cbeb899e91df5ac450e4891b0da2894b588891147e09d447789c786a626ca477c7772d6200ec01f8041049a1fec4418ef7273e28ca448c5411366) (q (ReplayFast.packedGroup 6 0x41bc829808718c64302817cc07205d44565a48b510a922d12880c5a7206143f690f94b0a1c30e7485f4a03940649227edcfdb21c143b64db8ad90b464402501ca030591430e0849826a1633e6485890ca993f00f464f50319f5e43f42448b84801f0b7c0074efba062327e7cf906f009e327a72fd4b1035534b62e18f0d1dfe3c247668efb1cbe134416f8d2c9ecf013c7b34f479f3e3d1c26090ed0d1a430a857c2131ce21e5a7fad0af1fe9443e20f83b92be143fe204841722dd416eb6a8fe69e9b05847a6504f8b023672823d3a70df65cec1fd803524d13c5696387d9075206c42ce8f14a01f416c80790ff043a452a5e0cbc11f5e24925e0cfaf2079122e245849917091816302860717811d4e0b090468a731d4c36286310a720d04c3347538e561b243a983432e02619a7e5cfcb07520e9c82751018b2a437a672d56319c92d2e5a685ff1695412e825917f074e452a857c68d215d411e395813d27ae1bfca6b4fdb8d1a42fa7c9cf931fb5410e20e84009ee705847b94ff5a13e3fd4a4290f49b0336041ce83a921cd36068b1839f2191006e161801b0315301ea2283551b023d046034f5d8d1a31142798f5c959b2b34240502fa202450c15390468237046c8179042a21b0e24a15508384ea09bc5ea42e3a10645ec1719128a1432f845ec853f188941f6579835d160d40068a490a1290a4002578c39d15e13e5683e8f94810f40cc04390bca2131b44c654ffd80a601440268ffca06b00b48844fb5807a010401d8fb4a0570bb443a86c89ecf014c7b34fdb9fb640ac0a59034a1fb3ebc5b94cbf8d165fcc2468cbe9f333e641d083a92309421e87e9150a0b7403c82d50778292055483b868d210d3ece0798fb29f6300f401f803b1f613f9e017972c9f9b45a47f38fcc85fb5cec91c81c705fa0a7a874d22326762c02578c68d21d1244e204891294b32c9c5a68b3f15e22d2c2ff8a58a21300c40c551078c5e62ca249c49909262dca882c5c526ad228e0cb8193114543f61d29146a1df05543ed483d81e2013c0a4883d2cdd41be834868d20dd435e01e903c9e8f3d1c7cf4fe5809e3f9285aceb1061542c6346974520a542be84e8fef290a43227a3d24524a23d1a84cc687090611fc21a83fea07b03c40d887d70fb21e5c4e489129ce3013c81e48a39ce2228a7cbcf9707520e84868507d87520e848284f93829e3e4a3a9c72b0ea60cf4364500f8442086410f907f221d3f9eb47900e9f6f3edc83e968f1fcd416e82d907f841e552c1095075881e105c8b4505b8436088c884503996ea12545db4f9fa0661a3481c4f479e8e1a347cf5053a17a1a3486b504bae8a0e948ac50458d1a5d122e6c03f0b9a104caae503d80a6014483a4fe580a201347f24c1b983636c281bc059044e0252818d245082e1024b0390ee9ce339c415282a72165228e4519035054640c2817d10f054a4452816c0f719993fa635e95ea9fbf12542468a1a87a316742d29172800f113cb2280070f46182441d83d09fb705440a7814720d53f5620783ce817b569c05e8099203d3f2e82283a5208d31ae02a8c6a9f93006c0654ad995fe2ef45af8bb715b22d227e2d0cd22b63f0e1d2914c9f830b7c18f4fbd882e10248e54fbb845608bc1644fb381e203b47dd4f8f9f1e3fbc0708fba9f5303c47d44faf892a12345b54fa981da039c7d44f959f2a41127d1c5230a9d27b637c89ec9f3f432c83484171a8d3e6e78b87ae9f33452c1cf91649f2f41dc1cf907a9f2b0e7c8244f9382aa05248164c6d8bd631b27c8d02f1fbe52148254f8f81d2038c7d54c6385b65d825efc1b3036a02523d8d0cd0b464044866904d0f62429a5ecc27504de2f7a31ec62b0c7a117a279c8d70d9a13ca5ebc27504de2f62472c8e504de2f5a62fc26726de0e9c1d190d8952b1a2c62f8a9518c53e2e20491c69f0f016c20d80949ee71cac09e875329ad3dbe0af8f6e9ea301647a84f6f85ee04fa7b5c24516013d9e0268fe8960717fc5814f6181ca03ac7d44f5f820604da7aec27516013d4673f8037037e48d24a3c27504de251a053c053014d3d36088813e9e93578409e4f47a072351c8374f458cbe4b22565cf170f452b0e5658ac283ef013c01e87870f8207dc28f4f3182d65922319c72b0c6618ac39486950ef93cbe45e87c328ea1f341ae81789e5b103cb344f2b81da1e1c3cb87ab0f46589424380be9e47435486483a321bd0206040872f0e560e3a109cf231e560884109912e9e573c8c890821722953c8e10a8223043e4492790c2f3302d3c7615282a922193c6e0b08ec69e2f088cbc84e9f852a3a7a78ad1490d1a462247bcb41070e2c42007c25b001d00567f3846d20fd003699384bd001a005447b4f0386464e524e2c40908d6271277bc45108963f6a178c7690db21bcc178873b0c4e1d7c2d4871485e31da437986d90e523c0c77b81690e764e7c39f86270c5218b4317819d0ec2255c0db80b90dc2023404580792c2207bc19686c905e2072c6db8c950e293c4e7e7964720213c3e808846d22e13c1e8e4846f08d64082781c76913cb1b644f24ef98ec2189c39d4ef78ed21b64771c6f30e2d1bbe22886ee9dc3103c0034aa38982351a479c8f31f862a8a767c6870b0662823c8c23706ae4d3c3c889da9d930cfc1c54e9d86be08dc32b9797066537ce13a8bda9957) (ReplayFast.packedGroup 6 0x3bca17ec6f3010e0bf42ba857b0b52146c472875103461b6407e802300851d4636c98770de648043a88a0904ea2bf4632c54115e9282682684c122d5239617e88098aea310a3a8cb7f09122db217ec087243e1bcc818971f300a1a1c3a882f10db261841b7836d034618b43018e17090200bc0159883096e0bf23a8c08720625c7c6ce47078d921c5c15892708c3f1a2c5f08bd90a7a239221cc68b06da428221ac0f900850dae1b58f030c3d02b631a80fd01590ade87b90cc81570adc9d64087810e059c05584390216065409787070ee2059c343851f31da10dc21a47078dba202434385810af61d643a8851f083a1c1cc3c80b709011c1e31f92588873021c0558a0925ae10d60b386870e561dc4383870d0a3e63ccc768639086a10e492d8ef31cfe50b2504c769010e02ac34385810af6059c28f841d10ca367421684630523565c240408790120a4404380ab0d0e1dc4383870d30ce52c450493972aa202dc2414a0986824e5ca558c729407152429d8bb285231dc404380ab0d0e1cac14883471203565ca554291810e2024a5880ab0d0e068cacb93c90195084e363830a810f02ac2bd870d101252dcc7980872be624049cb842d0d160a0c2bd94b10e261d443ac85810d0e1cac6728481292a107422d80a9032e062c1489543221a046c93495451fca08fc27682131f262bc424c8be120e92406055857b0ed2413a3a9c54915f1021e055857b0e1a202434594b7050652c43b487130ea21d642c084650e56068c3a9847b1c2e10fc04381c12c1d021e7c986fb29ba21d468882751f3e021c86590c1217a41a486285eb05b642dcbb082a12bf51d4e055857b101252c4386868b296e0a0c3b487130eb216042328ce50ea63e4c6ce843f09da537413a8875218242f48348fef18ca427243acf990b465d72404c771243d0d1e23194bd085a107c4f783b508f90c162288fb8857710b4105c66508bd02ae3b880aa8237198c2ef920f1a921152055c0ab10ca046c0c9820a823752dc05588650e1a1da4383811b0e560c140cc819f20623cdc883920f2a763bcc9c782bb27f643b2182c0ab10ca082e2319030801f052c00740ab8e1a1da438987070d16487ca5b828331e6046c39580ab12020c143ab94b12be62024a37819701520d1c105905b2c42282443a949503163d44238900f1ece280a504d05b216a0e2a105c72b243e1a2ca5b82830e0e1c4c3b480ab12020c143ab94b12be62024a378197068e4434823820b2086084c7388a02868f644c2768fdb1e8e11541a389b6940713b47c9904b1f96105c5014809a43e02ac18294b112021c343b4870731e6046c39581ab06820dc4231905b2a2e107c1ee949508663a5a182c9010e0e487ca5b98f302361d9c3138635060a058479f8094860b1a2c90f80ab12021c1c08d8767141220248218713296e0a0c182820b042639c49c18c9f032e40bc2768f9309162bc264fc11b0e0e1d9ca548900941318d4313818f1e621172480c0ab2be6487ca5b87130ed202ac5048bc129621d5c383811b03560d0482d83712c4217dc1c58901136a0a340f195589413487c0558bc12be628225e0c0a90195282690f80ab0236619c389862721fa4e0c34594b705063e4c4048707060a082c10990430e5628247da8bc1047d282620f97a72e6e4edca4781d320b65dd49d6490186d2187e1c589b5051a603a055ce5f12021c340558f730383545c79b40ab82361c4c38687691202397c3ab90fd0c3e51bc055920f220e070211fc4ed1e8d07060d2921f0d1652dc141874503820a849c7823f14120e2a0e0c68b243e52dc14184ed1e8e122c7c9874506e207bca08900f07e64454823820b1fca08fc78a8313200102ae395951708aa02ac0d2833f03820dc211fc2131f2613b4245823f193e168c5f04c9f9fca280c7c8423f993e3e7a0e0c23f071607044da443388c600bc21994e89cbf240490f868b296e0a0c38687070e26046cc3386310c6a189c40494b70e8a52a422c946f1e62107c28f8753028a0c1410582131fca13b42458ff515e33e54501c5a3007a59c2480d21f0ed263cc08d861f019600b47418d9c8c3f487ca5881a28237169c5789101023621940c984628237169c08d87132202487ca5b98f312020a465018a0d2492397c148861e9203169c90f868b296e0a0c57894b1270613b43ac96010236539415087510e2644047c9872b032e118ca8b93ab113e1bec40f820b1f623f9410989011f322a8e2d1978c83931a2c7ae411b8b4e1da457887130e1a44048228371243e52c49c1868b296e0a0c72f83712c021d6427681c91e8e483c0f7811b201e420c7e58f9720ea2a8c84341c986e258043aa87510eb21caca8b889f08aa115ca4a86c91a92177c0e4829f05aa046c8178fcb2ec23e5a817d0b10d1a3f6c82983972181046e1b8902f0d1a046a822c1850b0d2bc62d387690e1a1c4c3a887590e56440488e816710ca147c9d38f37099e496c578813f292e5a549fd8efb833e118a15dd25b057607a43648035096d2bc6a7293dd10ca487c34594b70506118c0cc819f041626dc88a9371208a0b8a480cfb312023bea043d05315e2021a88ec5a70eb21d44389870d0ed2440487e98f30e56068c0d280c70b0e481476c86c71bea12d4b07830906e23a5c56c848d171241be2a48b7e98c709d4a6e40879f3e))) (q (ReplayFast.packedGroup 6 0x1ea442c89131e0e1272248d3b72f4e0bd49b44291810e006c0edd32f0c6a14d41788c42824f4d1ca21401b83b6006c0c9812703b6006c0858167025e0a44432846285231bcc2ba851b08c610cc0e0889f1426062a093c1db0036064c0ed8127015e03742bd921f01ad049e00d81db0216059c09786dd0de6021c39581270d0e16042bd94b7243e3b1c67284812df23e52093c0870522171c2e1801b03b6042c0b3812f0de617047e58329040e52ecab19517024d0a4600d81db0e56021c379849105222022248c10b1fb6411422a82c4852306547ae41279dee55cc0938dba824735242ed86428037076cb0080870e561bcc14885910aea15ec2d4851b0a3a2964054946f12063f9c0c581972c4200c40808119022e3d740e997151216283462f80c9003607b410781230152062c0188197141a07b41f9801b041e51bc825412387e63e4c7b38197248a40ec45181230f764b1c24880e717d63fc262fc72b0de6146c054818b18be242e01287111215317e0cb8faa92070a442bd8c5f0a3a146c52c900103b615d437987110e560704a4a80c9158a5cec8218005010e1a2c0cb85a92d660adca3784ed2c023f942c8902f068a1b2425b8029012a083c481502fa8261644b65863706924964959820f056e13b4481cfbd1205317e0ed829114b2065c04385a90d1609ec62f5001810e0a442ba8a5903b6065c7ae8c429f573a5462fcc5f056d2966148851b0aea1bcc0ed872b14b21c447d59001038210ccb9550018522076c7d58a590e221bcc043872b200240bc759838b292a115417a502f8522021c2d48a591f5640040d59321071540062ba90012d953eae14885a90356076c043857506825b2c31394a91f5540063138fabb0c2310a52cc29114b2021c31398612952202252cc2910b5206ac0ed82912d960d0452c86f3010e1c5a78dc16d0a3d31ce07180e91f592c0e5818b0094ab0d0c50844558a5a5b9a1dec0ed01e6039c7d542fd97222ef42a68b72852352dc22a8f1b03b60bf405490fd0de6021c395868b03820a44a90852d077a1b7452a43bda96e63cc38b9495077a05b401b93110a3d0a4690f94b708aa3c6c17e90fd03b6021c345858705221b7436c8a558e2249e40cb82b70b465f249b742918d0e1bcc38b816d1d8e0a42485d4950086341222ac1db05fa487c5e042fda1fa1bcc0ed80870e56115478d82fd296e06ac1a0845f08c60704332889f06e21b744854a1185620dc222ac45521fa06aa22ac45503b60d04508852d14aa296636e86d906e12956a5b98f30de6021c3958ed91217242c38b4a1188aa076c1a080870de6487ca5b875d0e56161c50886d91b39284638b80b702da3b1c24091eb30f23414a4a44558de6021c6399804877b1c5c364816d298d0bf6a54876085873bdc4798af483b70bf40ed85750af616a422a8a550eb6021c395851b058651bc0e08fb9205d0b0e04382c30382146c0b3872b0df60fec01983bd025e1b747ca42c3a0860b0c1339619000a1cac0e0851b02ce1644043868b1f7240bc07e819f206e40041418717041e1ae436e8a110616441c1a78a59208e412e7b38fbd1f325e0a823d0d920e20b7c85d502f88c6069c1ee88e500665c12161d61920863d9c27682c29d930ee425b42c3800a1cac0e0851b2c32164421f8087056e3b240cf80c91f724004161860520954006388961d058a3bcc25b83291f8700a457042c382ce1c5c83b86dd2ce25c1410782c29f731b6c331948f24b652ec38b4ec9856e29b40d38f0311ca590c779871120ed29560ed84552c3215ec17e808725ce410c2d48591087e1a2cb5896cb2952565c0cf942504f6528c4db9153217e41e455484092ec5240ea519671029e41323d8cafd16622d745d68a55175d07ce49781f3120511560ed851d0a360bf4b5886f30b52021c39584552bb64f5cae680330226074c1ee8f3714163ee222ac68b04f6076c2d485570af63f0c17e946f0b2240043ae946f010e0694276872b29463d543d8923b2102429c50495d308aa0b547645001810e16449739043294613b48669081214e40448b896b7262e599a7fad51708a93f762318665273e117c21783dc9f87076c2d481a29e3710c49e947b9828e0544844428196762bbc1af8b2883b7487ca5894b705fa10fc043868b05021ee40b68a6d0a3e3b1c202841f1f86565ca5191711e1e45e48b590112cce076c3d747b98d16487ca5b828129621bcc17e808727223f74acb87b90b0e481425984b52c423f6ca518f0f0f622e242a48b848f7352c4345828109da1194343842d09023c6c763814502ce528c307d0cd214e453482690812022482c79987af06261ee43074fdda43e52c47e182fc9fb75c147e5c6dd0e2d3f1690284632f4612cc20f93c69f2f3e5c8bc4fc388c621940d14fb9ac324f5ca138f9e9ec303bc7b04f9f86e2069262fd36f18be3f0a7ccc14902aa42227cbd1270bd645c264fc21522690bf664f82fd0aea26cc6214f958e2e496c1624c9f85fa021c7ae8c9e9ee72bf457f853b15f13d7636c873e9e7f317c7e2404381fa010a78acef70b46590a781cfcf0d1a3f7272fd04d0d1a419a17ed49d05fa1bcc043872b1cbe15d46218eb30ea139c60b3973707c24edc01981d3057204ba72fc2fd0de6021c3958d050ea2327e6ce8c738b0240c2472c6dd057e1c5a3a8c6d906de) (q (ReplayFast.packedGroup 6 0x81e05b81912c5652a437b8307040e1394274875f1e0e29b46c085232f8e27ec6f44213a81a618a103c30708c61bdc1038f990e2d081e18382130a3202dc0db808b0322118c31e94a90dee136c2708a070ec20d0c19e81d32e2a1bec01a8d1118c6081c7cb4343a9521bdc18380b70322281c3b0821308c618f40e0837110120e2a183c2130c7a52a40e085190d161c343be8347060e13948e99862860f02dc1a3836904261a2c3be81ad29521bdc88683bd0ece0dcc1838a0306850ef6109868b0efa0d1c37b910d016e1c3428c81b700f2022c0c8962b0c7a145c21981c109c21d6427186fb05360a748f283d529461bbc4e1837b169623e21a3c2130d161df43868519016e06dc03c84630c7a145c21981c10dee0dc455c8347149e198c74b948f0962207a1a3c68b0e1a084c3be81c106e22ae428c80b7036e01e4b15863d0a2e10cc37b84db09c2138c40f8a0b1ece0a4c7d88e97077a2b621a1cb45165a484c5cc4307977a2ccc9098b4885330dec1bb8b3e8427146405b81b7011658ac231863d0a2e10cca5481c10dee0bc436c866506de0db42c5845f085e5c54af8829930a24eb4afd821324ca0c1ca5195af0ddd02de23194bd0c7a52a421f85170d1602dc232842d068e5cbc4f7845b1d9e1394332877d1f260adc7de8a7a816f118c31e8517086652a40e086f70d1602dc0d183430c0a1b6cb8a82b71fce0d043b0858b1b0219ce2cb97c68c0b1a2c0e094a90a2e10cc31e80b703460d0c37b871686871bdc386877d292a062c1a0834309c6619a05bc6f70db2199422f836d016e068a2f2c5e522163e3c4cc914c8533146455d41fd8dee146428b860500fa19cc14c8ebb1d6200dc26f81fd061519ce1c795af198a1ec4b8d8be104ea1574584460592820254484889311e907dea8b85c121d217042e18ab5160663347c985c10b862ad433986051d7a07dc7694fa586e2282c1c54e8596b215245af4c7984de31de58d8b150a762c621deca03077931765b88b7d0aba2dca55dc05730c6137c75d4ab98e561464c3184df1415281e26d92050b15180e26d84e305ea584462e8602938718ac63c8c7f0a7e31da4b5cc631d09184e31398608bbf168c81e8a07157625ac30989c2899f1ca492383e10d92177cafb93ac858f3acc39487508573107cab3870d099e0b1c15c8e5f221e2a2a377cfc722be1bbc8024a4fae2a551425785049323264453a8ab90a862a621dbd3b72c961412109c51708c652a422f83b72e2a57c452795fb07fa084c2824f9bb0c2189c31684829f331bdc35b91e30a093e3e840947520993d8623f91c11e9f18e431884829e2b41fc8074f038e5e4fba109c21307193b8e61b853b18593a16787860e91df02844774d4992263fbc81990bd218a013401e815108da3522315c62b0a761524646462b990e150c6494347ae5e52a4315834685870b0c7db9075009e272a307cf9309da183a69ec5a31a79397e1b7877c9b7743fc3ed4d4989da3fbc8658f9b1e6512de6a48ef708c62db425b8af495d303b45744da1930639626c0d1cf22ed35269cf841f1fba5e9a663c4170c1933166c0914923060e8486a4c5f9e9e1a347d24beb834605ac2d6962897bb4a1c9458e8494b317142e186390c6262124efcdb91b4a159c6d049b5a1ea1a348644913a13a1a3484f490b84de09d45ee4903a2ae1a348d448a3830a16223dcc42d131a1162323c345071d076e66285ff198d021e323864d1601006e043801b249a076a2edc2b71e0629b47cc8f1489ff0d7c39e41db8d1609ec0ed801b010e13fc0cc85da89ff076c00d8087265e18c439587b909fe042c0ca88a3294a252479f48a383b613fc043801b0216059c097932f0c4e61849f389ed07160614621489f91ca3ee4b82803307b91ee60ed818d09ff006c043932f0c4e618431a85352952310a148c8f32b21076e0ed829102c2021c00d872b0de64cbc09e8033022a044c0e997152e31076e148808700364cbcaf986270c6a618429a8d9d03b616d2148c4ff010e006c92682910bb751bc9da9043249a16d4783949f170913fe345827b052203ec0b5889f087e52c40c78087003613fc9268e5f28de021c53683110a362b14043801b27ce4ed48218f67007a16443a28fbd1e0e1ee40a385db041e2b844a38f9714c51ee67f5948513bd13fe043829101f6227c00d843f29624ed4379924d265e146c00284ff28de5c647b3851b0b22397c38b8fbd0f721b6c2ed83dd041e3f0a44fc2910036063c04381da8bb73c1cb83857b81ce03cc80844b784ea2822148c01b010e1cac379932f0c6e18c414886dd0bb6500cc248a13051e0d3ca4a857b294a0ee425b457b8de60a4436e801b010e4cbc318872b0bb6500c2bd98490c6e0a3c1a794952256284c1948627113e4fa401a84b7830a12da44fc41f276e5e9c159948e90130c8c4da8643903e0ee424845db8522021c00d836927ce15ec191838a8af70a4404386dd1dc5124647397148523006c043932f29520a42161cf611f1d0a46a4e801b010e4cbc31398610586006c04393e7052206ac1a08370877b2e4c58a8b5927b62e62161c08700364934148912327ce4cbc3188627276a410c379872b032243f42c8851b05861b6cbd38f03077a397c783809917ae357c80342c38e2e12442ee953505850a4614881a2877b3c0c1de8451017e) (ReplayFast.packedGroup 6 0x37ba2adce690ab637ea258ce570962392228cce67095e38a2282c54716f513ceae288e6890f2de42438b8689bb158c25b44cf839a523a25bc6770cb208dcb5c940910521a949c044b18ac63792257c53b1ca9126629f8e0e815708ac05540ad8b16068c50380ad2c3510d602a8434892705ac97243878dfa1d8a00fc68b04f6007a183c307070e2c3a242c4090909122e2048cdc89070ecc20383ec88fb16740d84473ac4a4042222c7d30faa1f04986947f026910e6137873c885f3b646ce43f581da3b821dec66b14e50e0636389a4868f545c4a440c381da030a1a1c64f09e502061798080860f0e0453042c78c96111215cc04d12950ade2b4892885270dfc438423f86b25b6a118c1472991081e6728f4e83ff051c7af41fd8a2a3ba20fbc77b263507b637b8aae83c31b7cc6240b78082174a057c0e908e5007e05b801f23fa077a00fc01f0e26341405b87110dee146405784ad2e9e26140f681f703c107b6256872d0dee06dc0c8808b0a6e1c1c21e843b1d75078638987111a0a1cb47ca81ec815f007c3898d05016e146428b8d9d03fa06740cb80c9015e0784562872b09c263f4b9d8a111a2210e47cb41fd803e02dc3898d9d1a0a1c4437b85190a2e52a4231863d03fa1d7c3b084db31fa0bd444e82b1067a4414af841fd803e1c4c05741ed94aa068a0efc18b03932ef45d585431721062e5018b8f0a7e2e6205bc01f0e264e4405b86f7003e1c443899391273e4804c30862d0c4e0b1c75987290a2e062c0ce8e17032e078427b84db09c263f41e085f7131a0ac40e4836d0c061d820c5c01f0e26618431386f71d661ca4388818b015e0db43af876109b60bd41c5418b803e1c4cc30862d0c4e062cb15898d09c2120a0c5c71330c218b431386f7058e3acc3948711031611f40f6848283171bdc38982c730c23acc394871109b613840c5898c815f162c1618d80803f1bdc28b801f032a066c05781df0e5a12b40bd920509ca067c73885da83bf007c0cf801f015e066c7d086f7003e02bc163851718863bec31e889e815f007c0cd81950d1602bc3be81df095a15fc29941df8d16007c0cd80af0c66067c15c84631b3902be00f86330dee1d443b4819f2a2e07040ca92d132260dbc9358f1520ee077c27080af18bd077e00480412ada168c81e41c98b16379a057cc5d0012165c2298be11d0d007e0578197039205ec00f8d9d0392077c057801f1c2e3e6c818401f83be1bdc057819d039205ec00f842d019257a427488e7149e5c64acb8482803f4e44a3784ed29ba09d48539177229a433480881550142007a0f0c2b71b0229b42cb962c83bf02bc0cb81c902f607846ce868b03c21df40e480af12021a2c0f0877d0e8a1464057819d039205ec319870d0dee145ca3781fd0d8e137c26e8f931ece031c0648991012a083c0ef8f9f194e0d4463c87571a923e447fa85a321ad077e36382cf1b6e077c04a41fd83821a2c0f0877d0c661c3428c81c9015e067454581fd1572084c7cf41fd8dee63aca37868b0efa141406381fd067a0a74711971930cd07f67cf8a0b052639fc74b8ad9076a168c11f41e1839202bc10384dd068640c410384dd095e1b0c3b489850a3202bc0ce81c902f618cc38680bb0a2e0d4c1b7836d018e03246db809503c24a0c11881ff03f907860bd81e1037e5a840fe4207839202bc10384e9060e0d0e23f80f52bd2385a183c0af0e1a1da439c8207206213a44c286330a321bdc34581c129ae618c109948b14825a8456480c70d125f72103c769015e06740e486f70a2e3e4c1038e17076e13b411f836f06da3c541c8849315e233142cb8924840f02bc0ce8f930dee0724282876902f618cc38681c1040e11941fa843f130a05ec1b680c71d760e3c43a89b52c5e244a103c36d040e26d4161c5952f8d081e1c886731989072605784db039247f40fbc197040d0726057819703ee1bdc95e8d9d0dee02bc27084e503ee4af40ce81c9260a51bc4b541c9a57a06741a9858b0e2e1b6cacb808708ca1ee430783c3039107de057819d03ee065c345877d0b0651bc27684e109ca3d9c28c87590afe3e4c28b8d9d0192122c4c894dd012a09d41078af11a9107de05781f7032e47f426d8207a40a40c20fbc51909ca138426d80af0dee145c0cb87690e721c340ce8f9306a607dc70b8f6706de0db4267823f1e2a177a0fbc19d06da162c4c280c9012a083cacb843f08ca3e4c7b384ed0722528c6a48dbb09322bc205bd1fd206102be05791fd040d02be05b80af1b3907b626e818b834652547819878815f12dc05b8d9d06da02dc6ce8519040e18cc38680b70dee145c39c836f06860c1c0c890351fce3eccb788f1503da0b0c057818b022207dca4a42c38a2e3f9c1ec8f151f6a3ecc232847f09d2187c7c982c31e8d0c1e28c91c308ca18cc37b8beb034611fc7b081b72c96022c9d6830686870dbc39c82070c661c3428c80b70dee145c2728343032240d47f396f11e2a07b47d98fe707b23d1c7da8f9308ca07dca4a987929460b0a1a1c4e509b6261428c91c308ca18cc37b8beb034630740db808b275a4a0cbd38307a5063dcc81c827515823f342ff8b76840f40c405bc6f70d16131c0e0863d08c602dc7e297a3304a5ef433284e50efa53840c883711ba6190c1c785e4816f52a428b80b72c56081c216845b0901)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c246bb45fd89ba17f4307861f8b26165c86e460f89ba17f42ef85e10efa17943078e5906f21ba43a588db23ea187c67682611919187e61a934f2a5234ca307c6150b0a4d4c29d84ab0c1e38b41bc86e90e96237c46e88db0e9247d46ce86812f5e02ec30f8039039a0cd4c2c94dc8c3f187c11b98d919f6194c9038a048c3f2c044ca8bf48c33167c86e4615a1be16848d2460f8a7638b429d83790dd21d2c46d91f529ba4d3ca948d268ab315646d045fd86ae53722f2ce330a76381a2efc4dd0a7e15246b285490a7e384c2a4853f1bfa15842ef45e1a34e168487144dd89ba2ef472085e50bc238bc3508e0b0d9e1854a948d308bbf0de42ef45e18a8637fc1bc85670bbf4ae446d91f50f123a74a6e44dd8bc213742f28d7c89bb137471d8cf51c9639ac37484ab05120de435786d71c3513762ef85430bee13742b38dfe89bb37fc1bc86e909b9177e2ef8ce68bef150c70e45e59ae6150c6b345e1af7e35f46b9854306b2359a2efce2f135239322e6c0090b9a276478f45dbb0b63d822e9c44b001114e6a6e8269138513763a588db23ea1e2426e85390c323a745f8453999ea5ae461e44dd980a35f20e4c41f08c5071e0048413080e3e72055c0ab038e072225bca7515560f2451841c9839202ac00f836d06de3accc3687690bbe174a258c53b0a8e36aa249ce5b079236d20e4c0ab03be071e4c28ed8815702acc3681c8815702ac5c880ab038e072425b849329c2562c2588bbd0bfa201c26e44b1838e5a2c25844dd8aae138496a8eab177112c60e381c9096e124c0c286f71bd649f4ba7862d0c6a12c225bc57f257d124e0558b910156071c1b88dd309ba1b3c249890913d63a3c55f449386a61bdc05581c906e21b740e38dd32e9e0a1426e84ad0e5a207c01c84b709c23aac2ed8b5f0a72124a2edcd7f187e14e62f0981489bb02ac5de449396022fec61c837d1a310dae4149638838f13740e440ad840600da055c0ad06da02aa056c6f70156077c2568a1303921cbc0e3818523fa124c1b5857f2c3618b431a80ad1de612c6386869086d702ac0c2817a8157071c25881c90bb61cac95f86d909c61dbc33f97b30dee13940558039050a1cac36c87510ede44b41b9836b272214e45ac8af9165a22c45c945398db21dbc89683730afa14ec29c45db89621bdc0e4876f225a4afc26d8fa489630724c3684b08afb151c5aa4539975a2bf459b8b308a0b1a04c7744b1839212c437b837103be1cb42568dd3103e00e430f86f70962077c2a4893d096e15f42fb8504896317945cd44af80fa09e224cc07d00f209e219ecb65070a2c820e4c27b038f1bdc0e3872b093212c4257867f0ede44b495f97b3067a138c36c81c88963071c25784b10a71156e2a08b728a73071c30784af8932007c5dd44998ab60db40e384990cfe1dbcbd9984f1b3912662ad81c7003e14e425784991c5114e637b84ad0afe5fd43868538895f007c257455b838e156c2ed84b18cfe12c22edc5db003e2e5a2edc1c70ab61da4bfb855b30da007c2ed455b838e007c2ad860f172d156e0e3855b0c1f4afc26d876f0dee3e94896455b8a92007c5e744b7895a0dc44e3927c895f152425741c7838e61b425b855b0c1e2e44a708b990c67152c5b6460f896e183c5c8461f96b22e645a28a511725183e2ad91fd096e2e6c5ac8b9916fe0de42b192af11b647d43c48e9d15f112de0e3986d096d18161bc837f161d17f61a9854d28a2304225bc5fd096e0bf2301c1cd0072397225bc55b29c2180c0e385fd0ab612b439686f706a660942ab84e11d562d7c5de8bb906f21a8436785bb1a3212dc5db828503a5180e5df85fd8bfa152428245fd8bca156c0e3833529c215242fbcb6717120de42b192af11b647d4a6f816f27822c1a2f2c54917a5160e1bf8b128ab7071c26ed86d03bd12de39186e727324b52258c7750cba1a5a19ac65f2fa10c1e1bb9832838f007c19a81c706da17920e3c335003e0d4c0e38e5f0b0647f45e88bbb16ca0de45bc8b39160a13745c341c7866a1bdc00f83530bca1ca436c84b1095a47f4ba7873b273e189c31697a7130a49f429b855709c205bc0bf8183078200dc75d81c7169e17f45e48bd1060e233c46d91f527b229da258c01f096238646cd853d1c1d12c600f836f0bee1b6437b84b10ab635d46198ceb06f2636414488b11052393c47192a1096d156e36c836f095214ec6bd8db519e630ec1bc842705121b5c32c823711621f7472d84b797462f22258c01f06a6156c6ba8dab186633ac6f284b1096d156e00f83530ab614ec6bd8db51bde33cc61d84b786f212da2fbce2b1b8a151c73445e5977614665e7854b16f10cd637b801f06a61464386877d1cbe0db42c191fd304a537cba7855702de0a145e88b6506f2485419a882911c64abc6374583803e160c2e945df9776176e29d8bb08ba738acc1e8d691852335c1bc98d91052238c95092af1792470c6e74583803e0d4c2c185d31af6392461d8cf306f212a414486d731b21abc41486e711c62f248e18def0ab64aba2e9c01f0a7635d46198ceb06f2636441488e325422f248e18de509624aba2c1ce690a76395a28cc01f2722160ca7085188b074e4400f83530b066094a6f855702de2f3c5e8882116c9160e9c8801f0a3314642c184991c31160e2a185491c91156e2ad855d0ad2) (ReplayFast.packedGroup 6 0x117a4dac779321926be11c838528d126963748d2e84031bd4100499982be53624cacae10e2926468d0919f099642324c1c313318525fe342971092d709a41bf97d7035a480a4a5d703061d2526bf396aa9253469c84984cb2355244e37a86db0e3521264248f228e0f27b438b83290e0d24063748d2a91f300d4b10420184025812473c62d0c6a1a42470c6dd2492231e35f871691631adc35e871690eb21d48a74849909245f41d49156914731cc0708ff685330a6458783751619227e11e80b888ab37d429b41198232115244ec22d03cd121e7d7848690eb4d748888f6b1fa121c604d80a11f591f7631686350d290a063ee82808ab3156454385590a8e291a42dc6f90d4915662a4854b1445137626e855890930e9c1d29148904f18bc31b8694872f0e5c86d90e1219d207e384870f02be588a404d8df22b60e6c8b3410daeae0434a9f480791de54c479947dda0fa0d6c1b38b668f73040cabe47b198222a3c61d478d96be2efc5de8aff0fce2c6a3c5d199097212ec82b476787c20f7c04995d48ec31b4414489ae8ea3418c8d740e5829a0564835400f81ca431c7f990d320da003c85c473d82aa052484247278b46167c8634721852e1bbe37c81d28b13167c2c446e3813e027445046a58dba53d2072c0e501de038c80540e5a18e03947f94633829641b230ec2cb29de1b1c4e385368b13168c87244dd8a9218ca0e2c22903891316262800907863cdc26286b50c521d0c6ce8ed9098b13742628589133a199437786a517fa2674332862f150a1874b208689072518763718a850e5218741a781a50d7e1b1c14e82c52f0118760b788a315362eec33582751756187471b8cdf06c207548ab92c122251876255861d26b61fdc46d88730a52188c2138db119860d849b146a5933a2ff433286a50ddf393470e85411b711a9637186ef06ae1a940b78721034e02ec44947219c9236d42a08e188ddf35cc6a785411acd1b8e6188c270a823042357c6e931b61d2a352c379278220a447186a5058e277cc4b46a59c72209c72445899c1a131426e899d0cca2ff45af8bbb177e2dcc1638afe898b13142c485de898b3834262467398460b1c70245e58e4e2652262c4dd150a267433284c50b12185439086730d121cf42f246738ce60d5c1b08b288ce72bf429e8af48bcb0e3c87385a1236d131626e8673098a2ea44ce86650afb2d6c5d28b6f058e2bea262ca85098a15f43448b6916121cf41ab85e48d13639c350457d90ce14242be8b69178e2cf43718b088afb1abc35290dc898b1584374899d0cca18b454286890e7a1d2c2be88dd02de216c0d285370df60474b0c84a50d4217941ab8b5916c21bbc28486d3098917961c785e521b51cf61b995af141e5864a72457d8ac21ba43a588db23ea1bec9e0857d16b11bee57c854715e91a86146832327f61be4c0746898ac21ba44ce86650c5a2a14344816f034a14dc4b9816527c11a2635086ef06f24ec434446ef96b22d841e48b548d5f360c65e8c091b0a07541b0827521664b0485f46a586aa0d5c5fb46a18d424b0c19e874a8d43237c46d933323ea1a245948b6123de2bca344c3792782507c577467397fa1372321c36106ae32ca31ec6cf3195187e324866b28c1183e61583571ad5137626e8e0d0c1e2d7c30f860f09ba2bfc5df8bbd0cae0de4a308677170a4b5c0b788b51721187e3078b5f0aae183c5de8aff177e2e7c1bc92b911b647d43c48e9c8c331adc35e87148c1f1374706860e8bbf16542ef46158c3e1852307c9b70c07168c30c45fd843a28fa2fbc221258d17962d095af23210e66a468932872f17941cc83972179179686883a3218117862d1859f21e5177e2d1859f21e115665bd8547173114e68e8938c89bb14e42ef84dd0efa09ec8ad8c632fa513766ce8a9b09ba14e42ef85590bca38bc7268c310dd2178432b86cf2faa1a6a2f2c5590a86137429c85df0bee37fc2f0c43f0e5e1ba42f085852ce65ebc11980bb184e38544e182690bfa608a2f0c68b21be231c8d245599b3a14e42ef8e6b1c964d4c71d84ab0ace30f42ac8df108524a3c46f88db0e9221cc294816f034e02ec64982693146180c12645df8bc2177c3be85391c76392c7358e670cd64d6c46f888b1b3a39ac61e97c91d021b7438e871506520cac37a8e630bfe3974331939b291e0254160982e8bbf177c2f0c36529b9177e29c8d9d1c7639ac374897f1c9612ac9a997c9187a15646f88429311a237c46d88730a5205bc0d381a5018e04ac6498e97314639722acce3b0dd21a042168f450c1e324a29cc4dd0bbe17843be85590bca36742a4853f0e5e59ccbd78233017637f47098539184a270c374865706fe5f342fed7e704a517964f985850c2915662ef85590b1218522efc5df06ca152429f8c248bbf17942ef863d0efa3954646826f0bf918f66ce85df1cb21ba42ac8e110a1230d431e85850b4643c231ec681085a3d14646860f86fe608c33c878b11be07c4937862525c2478494045df8bbe1df462285fd84f643342d091748bbf14ec7168d9d09ba156429d85df19b20d84a6e45df8a7662ac14786e9095614ec470874b0f1a237c93785df1ba210a442485291c4a05bc31294c52a5253b22efc65f0d0210b461589c30f1619e497081f1019a18948d98475090115664c185591c8513762ef84dd0bfa)) (q (ReplayFast.packedGroup 6 0x824696838d0ba9007676d800907863cdc0d281ab01a651ac1c5801c89276454165445d8d761ad40e08716886b00242e08559096d070600687130382124c006871308ba561c05b86b5074e1aec21a800d0e2618a43188691074e08bcbc744939e2218c431486911f4e168c5564435808610d20e0c00d0e2600241e1845d2b0e01042e185c70b8a164428a98830c22124c191954f21864d0c78881c12079124e006851b08ba1c4c1d380b70d761ad4b8297b90216010c0d3445d8c520e9c00483c30c721174aa092f688bb0e9c05b8e94886b00242e08f811f4e3a645448f24874f00341d380b70e2656ea1d3c0b7074e3c4213bc531188507060a48ee4816f00340e0800d015602dc13b921f296e63cc21782cdb0da0a0a13bc0b704ee1dec13d4277801a02ac13b86310c521a4405b800d0a361aec35a84350c52618405585b5040e56c476c858f00361a5a13bd8f30c52618421740b7816e003405584930e2609dcc8c86290c621a5400483c31e6e17042e394b727d2067c2e990e90b4617042e18c1b1b6909de00684930e266464314827700120f0c79b80b70b86171405598830b82171ca5b845d0ba61e049f490e90ee60b342608a210b99117600680ab016e52dc2498713323218a4318869500120f0c79b85c7032e4b446ce87691c2e4fa406282070b0a27cc22e9571150d124e31486310d2a00241e18f37016e618468285190926386205bc6290c621a5400680b7032a4b442c885c30b8a02acc4188130e261dc42d39919018a29643c08a871452644c51f8f0c950f3ce47b1868d147d28a60aa83a91452014c7a54a2980120f0c020903c902718a4318869500120f0c79b80b7032a4b44c308d050d2f174c6cd984b1b8502de00686970b4e1c4c2e185c50156620c00488131d723bfc77e99131e123c349288151016d204e00686970e26646400483c31e6e1dec2e085c3059a13042e98d9b1b2e17fc6cc46978c52618400483c30c621a5c79b8d0510263b646214813801217045408a4307922b1a055c5150155124e00485c10925117636282cf08b91dce0a781551d7d18ee3898009078617045bb450d81563c6a006c00d1b591176aa98a86801b18ec006800907861704314845d032a3cdcab5899d0ee5117631d800d00120f0c31c85c10c52170c286845d2ad64b440d382bf1b3a174cc368d9e8a1b18ec0068009078618a479b92d1033e14323b9c4b7085d0e9e7aa83a71f0118ee006800907863cdcab585d3130e3652286c99d1b390d0627a814084ef03c428640db801217045148a6f07922a4a054c2bf2f7100360068dac803b17545558f04801b361c2c885c30b8e02a40b2958704ee003408580db1f5204bc191954f27c64d0c750801c801b00340d38277801a204c054800907863cdc0c98340803b09dc00e4341a5a2310a054c0a9001a06aa054cbfb1b0e16442e185c70682034c03680a92b6a553c3b98be081530d049b5877b0eee00241e1800d0b223cdcb5980a9178201e49858edb02022fd45f84341a6d61dc43bd8777001a164431d86c5069e2fac1a096b317eb1b1491a85c1288a32ec3078c07074e2fd21a0d5b506812fc60048f77264e3b0a5f5c0091eee3b0cac08eec801b36b40068d870b22170c2e39587057e49acb81827700da4d0c5f0cbe1003909de13b8bea803b00240209671258e3c2c436801c801b00346d6434197e2031200ec4b9263d003600483c30b6e1dc43bb85912b1a30140d18341003a031400493bf2b5a003200ec369003a01f403d832c86830c8c1a08370801b3e24762800d1d190d0635d86c5003a0d0487c4bf1871a56b45f84c05832e4b442db8009078618e431484590eee310a5fdd59b2b512fd600483c32ad12fc60048f891d8a560477747e38fc60adc7574beb9e1605347664be180a2013c7684b77aae6648c5804b4b96963bfc0a58ecc969705240aa8ed4967f1f1c0244a4188da290253ad4a32eed121e2438a74929750c4118458b8b16537c2c6430992960c22586c59f234d2c0e35886bd196e1cea578d283270a079c01a83d88e7b197cbd14633882e10547c540e581ca1cf431990d294eb40c45dd401f803e006a12ec25d14e9029e10b80a686f734a41bd8c808e331bdc28a940085c71bdc36c874101561c6216cc2d905c6422c16f913295b318bc9a44ac9a0924514153910285b7088c64f42d985c60b6c16c9072958b169486d4a7d807a1e5a322d1a92226466c3228a7c84bb096412e4abba266453c12d9014957305640a89058956b16648634aaf8d1a128a072c15701c92aae685826306f20df4bb78d0e951f11bc2359008951734e469d89d51a6d0a8e78e903f0546414212ec25d1ff52a1e53997f294f74694266909094eb55248014a738b2232fc668408981160222536c1d50ca60952223c423088d29861bf89ef23be5f3252ac6ed1c890e161c28d89092a37621c2c48d1b450dae1c2836b306529463918679149f08d494e4a4188124bea264c4c909a2423a51fca3f0ad2159c6ec4a3f9bca15ac7184a3184d230ba508c37f2f9a49b499c4a0f8dda1bc46a14a078a3639821fbc37f06fa315a056c7032f2658141fb80ac8ceb0dec33a93de940b09a411a824e93f7197c22f49ef86fe4b2a4efc6e9275d2766076970684db1934136823504a51de632e87790e75270ea7e80bb0846) (q (ReplayFast.packedGroup 6 0xbd4103412786ee049c1834a3f972226e43b486f316be28841b78b3315fe5ec436c8b37273e2eda510c7691eb926e63b4920d2722156c5d547fd86c25aac3fe827c815f0b1c057458b8b1654ea48fc6f70d8514a61b28e9086630cc4294463d86b218f20f0c74903c109fe1b282370d9e632c469874913b6232c90d88b513ee53ccb5c8155123e086c3d18817063d04c6098836d136609fa056d79300b602b213fcb7304fe252629d8b6c8b97172c45d427f82622dbc13f8a3f0ef21584374928711ba218446f888b2dea26846d38627181e543c6d4969b07c648746c94779b08218bc4d0427f82620db45fe8a431d6e36ac51d8db50a76366a098c77902622dbc13f84a712920dbc394830d131619746de8c150b721b4c9108d17064230545b784a71b7a1b4c2dc92211332345a13fc94906de2ff46cd41318ef228fc5b786e9250e237c46d88e30e9247d4419813104fe28840578c0c84ff252451f8b6f04fe1ba494388e31066236c8fa88df0e9226e4517c7770dc126e66088a2f015d09fe5b784a70dd228fc94388e31066236c8fa88dd10c2237c3a489490ac2142490e84d707c602bc186898b0c4e2c04b4d85ff182504c65b786e9147e4a1c46d88dd10c2237c445877912920dbc3918e81181a129c4d98c110ac209fc098898b0d422c045fc85b90da6622a4a4ca3f16de1ba44a4986d19924a1c46f888b13723a045f449b992922dbc51f986d19921ba494388e31066236c8fa88df0e9226e45f480af86ae08dc10682752782276c1d583af0436105c0aa80ae929328fc5b78355133e1ba41308c608ef328fc5b78c5b0dd21de4656836f13662ff46a58d4f1aa6129c2b0987311ba218413f813106de352c391898b1aa22ffc35085b90da60bf4bd68d068ef31b643748a591a9e61dc3bc8d511aa62ffc4a4928694b319e437485613046237c3a4926f30da2ffc6a9836125c25eac1364a3f86fe2c424c8c6f90ef64df40e9936507725cda0a1c14302262642447d1f50f12223c1834a2986f236ba509c46923d9284632b87368e071c0cb0241e193b607340f04a0f8af603b4505d5971f9d27de1b293b304ea4ab21f4c0e708da0fa24f9c1df240a01b24e9c14d020659d24dac8e731d926c6b0c81a0935f554423f86853105266637c86dd0fc61a82449c6f90dba1f8ca7242b7acb2224cb2c82b70ace2e024c8d3e32a3e4922157c2af03ee163a4c3d727271925d61b48a1692bf1b4459649398dee36dc31d48d997b2322a467c37906aa267a451c26f1be513264c884c914f5224e15b8b8290b715a45c4400980122662383c0090e0d207e004881e9043002442d46a580121a92409c0092a7d0436004810c8427002410947e38012588a08dc0090235048e00481228f0300247ca477380123d22040c00901011d860048c9c8e9f00244fb41dd801207723a1c0091de50216004808489ef002427b471b8012257a38cc00929191b2600489388d8b00246e946c380125d3a35dc00930c51ad6004943a8d2f0024b304695801248f2337c0092ce518ee0048a128c730024a4a42b380120aca17ac00905e90b1600482c48c630024b0e45f5801217d2314c00929ad184600489d28bfb0024a1745d58012282a2e9c009281902c600480b08ba3002492d44e38012138a2e6c0090d91171e07897068b8b18bc31b8690805f00bc01a843b11b1170e0048d231ba6334a2e0cba70ace2eca22ec45d17a51616467874f1b9915961bc8b5c8ab315ac59740b7816e44421ccc009073113661318e08896f2bec2b58af686f756b4131837a89271b3cbe5445d97122e9c5918b5115662f2a22ac263173510d66389284885f105c55743a786ba1d821c0c679135d0dae33c836a85fb19e450842e388aa2332103c20705c50b3e3b689b4859b02ec451427786b2208200ec14b00390036337800c841b0d5c44942098d7a0e02103c7770e3108163748a0e838f013479541c1845240aa003c40f000d036e37884d881a7055c4ba40c5807a3cb205bc03f0bf901b626e82fc803b08547e0400d86ee49ca004c00d00da007400485ad13110026004801d00da01e403f800d0d761b0c64a8c1f31d5002600483c31e6e01b402a801d040e016c00686310c721b0c28a85a90a624cbc06287e30896286a00ec6b500120f0c05b806d0c523cdc21a801d0e8502de9b5806d0aca016c02b800d00120f0c2d58f37016d0076006806d033600742e98a22816f083406d406d80da3b64314800907863cdc4ce8c4280db01b4055800d02d61aec35a80b70e2e16b490f81b6816f01b400686310c521c4c2e88691033a18ec117987a80db02dc35d86b50e3608bc00680ff26d60b3403640b7801a066c31486310d2a00241e18f370b82170c05b836f0ba600746cb8d9919823034b7e8d9a816f4dac036c06d00120f0c79b842e80db00241e18f37001a18e436187770b5609da00ec9870011003636280b7074e070424980b7074e07040068059003a016c0e380090082012c02b806d16961e4c3db97b92b66016c02c80570d8a17042e19915059e563c4d889cd13a2081456d8f651efa259c765400d816e18a44ce8ed9001a00241e18f371b39007600e8223042e3c9a00ecf65042a3cd2006c00d08ba07041d380b70b82171c28a877b0ee2169c52c801d2d6a3b6c2e185c531061b14165926b28d6) (ReplayFast.packedGroup 6 0x7142bb845a813b12ec8a6809d28b6429c094811c88b7448c2bd412982520a940c8915a838b000484081d7098e057408885910bce15dc8918f0f09f603d622880f4823b141c2db409da29a12ec2c887bf10de0f2c8bc408fac9a0f648b540018002023c826811d01da027208ec59108b604748ba808f209a429c0e2917109a606647e7809b017e1e8c435895489a7114404e41c58b22116c08e91750b5e023c8268007038a45ac20d83b522ea105485385910d66592cae483fb087e40442329784838b105455790a6800f10540a690a7098e13348b881991f9e03b404d8451017e1e7c3d487ab10b2134c251916b0972001c8bc411d811e413422d90a7020e16a48bb8523158e02760cc8fce811f116c853808f097645d42d49177013a45c423584d12cbe512c45e409d88b6429c083808f097645d42d491770a462b1c7e780fb02d6047450485911eb23b1cb25843f08ae027426388bd0f8621dc2a98f2f033a456a04ec3b52c96107c1ff93ab0bfa478cb0682010e2e07144bf408f88b6429c0a381070b2204943da87bb0f561e9404e91750b5e105499284c7099a45c4269916b089624c47e780fb2cee15ec047869089a757049d581eba02215ec0f5409d828e116c8538107024a1efc43c85910b5245dca3e8fa309a210fc225809c88b7116c23bc18d2099116e22d90110a9e051c08184d288b7153c2c8818f22463f3c232818d01da41340a3810308b645c42048451093a5e64092445b831e448c23b852522d6106c22d964a8a9f54f40c6904d097645d42d49177202215ec4e291710a4a45ac0c6904d097645d420f85a9076a153c26383bb2c41153e0c6904d202222f43e1930d2c7e03d2292c3c3031a28240c6904d0206051c2c88525031e357c7e7452588ca448c80884d381ea05b6a44963e81eb063c7e74001800216da04ed16b2c9645c2000d0cd029216d469e87d30faa1f0498687b70002429c04e90112c7e3f3c0c98197209a456c081800b2b46569415082a905aa4534885816d075902760a48d3d0fb2215c3ea8877261a03c42c88f571ea6264407a946f1f9e11440618445017e1f6c25184c7013e027400d866d0c9a229c452858f11b6232c2908185251e153c2a997fd16d103d64c881491a7a1f6442b80f10b22119424e84511415000686681490b6a155c2c8816f155600047e785270a4a03d40bad597202103d607893132ba61bc42638107029234f43ea88390fa61f2c3d585071eae3d4cb3380a10d263ccc8b884d302ea19ec11c8465083a4eac1fd886310be0a2c8b583b1114222e4225840f0b9e0f32000d0cd029234f43e987cb0b22429c0788aab1f9e1f642da804f11de0004808805501ea2644963820f18312b1e076809b08a22acea3880be8d6716bc3dc908122ea131c2bb85b7082a1acc0c69171214e041c02487c30f8e4c341f490112ff251bc04b963d1f9d1ee67ac810902b649ac36e87b927c60a342fa47b9a4d61b8436e815b0212015c2d9818d2796066c92b828d22b637744db46b3882a13d484084c70b221ee4826818d0d66429c8b58aaf897225ea3dcc4bb0f711ace20d841509ea42040a6804f00b6131c0c690a7020e01243e0819917be3f3c10794be88e73f3c0ab85a101d206c43ea8aaf22d611cc84093e32c321c1427786b2955f104425c961688e7055c7e780e903621f5c435895522e21f4c3d5841b076a2abc26393ab2b92119423944f1a2ea16848bb84f12102132c4e9904d03262abe7e780e901a610648bc44f1a2ea16847ac8111155e41340c993e32c32056c7e78705098e03a4069840b22e213c4352812e955f06b42d99175140f16843b549fb804242024c8c4150812103c8ba917122d611ec27093aa8ed712ec5c846b39eb24f8c352926a85df3d640ab81550292053c8ba914d210241349f181092c320bec17786b309be173235fd7231011023e03d808f01222f7a348c1470206351c092820f0f7e3e1c437931f22d502f607680bc8cb719743b59806895f196c01c86db056e1dec97c9369132243ec9d6434d856e1cc462143258a2a1dec1a68324869f640434c434d8e3a640402243258a2a1dec2db42d9921a245c2a08920856f1dec02288e713f612bc3bd88e713f6011416c82b7033a1be407e865f0d2218dcc5a8a070d7209e40c797c1064a0d3c1c842b785b201143bd88e713f6197c3489593316a5ac44f386bf033a03f431b92f7155e063c45885150b5214dc15b8393069a56bc140919293cf03f4a8646bf8ef6011447389fb01fa2acc36e8a070d7e279c16c4a078e2a281c38b4ab3808a1dec47389fb095f01f4c5b42d9808a1dec47389fb01fa12bc022877b11ce27ec07e85b70a3a146c81b85150cbe11645708e610456523c1ee803305b21be487d86b9027a0c2a16cc0450ef616dc28e851b11ce27ec32f845901fa2b84115948f07ba00cc73088b1206e14542da9593316a5ac4bbf822b0b1e0e4c9e192052b5e064c0cb8fbb05020b6450e8b26955f1c74c8085b6955b02acc3f4aab88a2590a0fac7ab0fd607d40674a93afee077a544cfff05be3faa343c6872e3e633cc404a878a2a006a53dd2b50fc5296608184c10249252e4a588bc9487195c50896bd049d250e49e894311f623d43f389088733015c89f4387af020e649c942078d8e1afc35c872b0ed24aec1c398490c4e)))) (q (q (ReplayFast.packedGroup 6 0x4943da87cb0f56038c2669171098e03548bb800102ea161c290817711de025cbfc901082eb11ec0f540e3800e413406390cd018645d404e89d321010356003904d018645d406390cd013a27ea003c0c7219a063485380c322ea0274840859f02ea24fc00391768187030c06390cd0002038c06a859522ee11440bf84e10392404478794728393031c86680012c5505fe06390cd018600049168001243d030e8a681c922b6031c866809d210200040bf904d054a259cbb08edf0f760b5489387a501863f3c0eec0fb2961030e05d80c326fe23ca0bfc0c7219a04a48a6817f013a42040a580d502d600040cc818d1f9e429c04d81dd0a7a147c26381350f864c3407680be83bb000406390cd03323f3c0c690a7013604a404e908102961f3c0bb84c70fa221943d2964522d505fe06390cd013a42040a580d5083e1074094916b22f245c42258223132e41340cc818d1f9e429c0bf83f48393031c866809d210245340a580d5018e4334000819b033a58ac8268fcf02520644808816d214e05fe29d8ac681ab000406390cd013a420406a914d02fe456c0e48199209a0a94bb08edf16660b54893937f059107268ad80c7219a00047e7845116e652f497f8bbd15fe0d9c1af8b3316be285c0c6938e82ff031c8668001025206440ce90a71f9e2b1c228852116e607247ee81de81ab031c866816b00020354916808d0569035600080c7219a03545b9845101c7038c7e740d5818e43340008f5901aa038c23189450351038e07d922c81ab456c0008927018e43347ac818f0392118c7ee8bbd15fe0d7c479836716be0774599817d03023a5a063c0011eb206b42399175018e3f3c06a80e30b4611445b981ab128a118a071c5a301aa031c7e7847322ea00042288b730392143206ac0c71f9e03a401d847322ea0bbc0d68001229a34f42d184510fae24945b98f170392118c7ee83c3177a3cfc1a98343176e198cbd181de818f565c26980d5018e429c0c9817f08ca413480880e308e645d42d1846f1e1e45dc27094cd27564204504961e81ab031c853819708e645d400080d522ee165c5c283e52daa47f44d740d5818e429c80880e308e645d417780012c02420426981850b4634f45c28b5f0fa61a1c3d59657177e230406a44d3818e429c0cb800107cb3d740ef40c781e2134c0b7847322ea0bbc0d680011eb2031c7e781a3034e11dc840810707ca45ac055886487cb026cb0984530f3e590c3e5853b02ed031e269847322ea031c9cf93912f4e28240cf8f5c818f565c80880a100c203c4269816f08e645d4177800103be01b44f9852129be031c25a84b32df663cc01b90810372041cc1f880711de11943e887cd2c421f548b881b107ca152449b801889a700042d18b9088ef059cb0c93e3021249ac92b84df0d4911ce0788473209a11dc85381050b4212ec92f447789d611cc82680f109a6168425d961f0d7e4202239c47709e211cc85344f189a6141c000816f1eba18644f94473832611ca275c4d3035a3cfa269c0f109e213ac26990a7033e41342d08ab089e313ac0cf84bb209913ae2698477035a11cc0d144d380020654503904c88ef45dc2cd82ef08ee131c07881b10faa1edc26590812c32413428384f128b6429a23bc50722ee166c0008b9f22ee0004278817b2c5a429a22dd63f0f4234f215ac0ab0a3d07160a4904082eb132c2cc893e827b026c69f4129813a4204083810308ee429a08ec0ab192902760ae8001205a3334046809d01f63c4a04ed01108ca11bc78791770bce13d4c71408f87ee2a9a000c0012102023c08e917502a641340848159229a055c866809d028a04bc0cd86e1056a0fbc8ad834b136d0476047800121023d6409490cd02aa053c8a6904d021204740478129219a05548a680012102053c82681091e4249ac15f88088253027485385a922ee148c0478071028a000484085910252131ca8a84e922e211ac2b68b8310fa25e441a96312c9a5cdc8b54129813a429c8bb8523011e05140009081027a050408081150a6604a204ec175013a43320bac2ef011d047627580f589be0b1204ec08f000242040c6953d031e41348088fcf02a645d4b0098e122ed023e0009081013a45d407a90a72c02023c2da40f5811e433404e9175000242042c885b5155613947e780f508ca058409e946f0066588478740f5811e433469e87d30f5616445558fcf01e23ccc0ba408f813a45d42d491770002420408e84e922e211ac20480530a26015c2c8808f0a46429c0c6845b209a448c01e90110af603d424e970710a6083c98694812c7e3f3a047c09d22ea0004840811d09d2131c04781c5214d116ea9e847e838b16a48bb917108d61024000908102c216442b6887d10fe20d41f496312c9a40448b580f7270657a4b9b408f813a45d42d491770002420408e84e922e211ac2048513098e05840b795152cbe2e0c43e8979106a58c4047411d813a45d42d49177000242040b0805703ae429c291811d209a0414a96814100623a0c094c001210204547ac8ac71f9e06748ad812916621b7438c8a0c82530d8457e411d80025864840409d8002420404e904d2c320004840809d209a141c3dc409d8a0e16dc28385af0002420404e815f007a164420a811d214e516cae887b7098e050417b9127141e34048bc411d8002420404e84bb31ba) (q (ReplayFast.packedGroup 6 0x15ac2b48a912d162a621a1c05b00aa0d0c8b643b984c62a321afc4ad0e5a1bdc0e94345834e60b40d5434388da4032196c27b1942000218dca3119050bbe1ba94f8859b167455a42c98dba39fc2e642b586ca3002017c05b005e100a152c5750a6a14cc31a86bd29fd09fe2f288dc812302440bf42398dd2338a10ad0430e29082e8ee9896840f193411b835713860832087c6dd271e3a7c1b483210e5e26641b494030e5e2084087938f0c5e08f4b8683b90bb907fe13a80c683935c241c7419f843e088c347417f834a06a409ec0fb036d04a636c97bb0e9e5fac2bf8345040d047611a81e081eb62e439b40c181ea0304c368bba818303d40608a3f177d030608e80c116be24941bc866b250a237c46d88e30e92222c8fa883315fe02be3358379015e4a4a08ec11d177e03d43738bb910ba2eec0608b5f15fe08dc1ab82c7041a1934a7e8b730176108c105411d947e03d65c88bbd01822d7c58d823901ea04745dc812906b204f43b78bbb0c9209bc31e84390a9a234c3a48aff04fe094a09ec0c116be2c6c07a811d177204a409e8b3302ea038c5dd4175900a27b41c5413d977a2e441449407104620a4b7188d5173e52645dd876f152504a658d80c106ee2d7a08ecb1b01822d7c1bb8bbd01822d7c08e882511a63a7457f411d963603d408e8b330dba2e445de80c116be2bfc34186f3302a5cf41458bbb08922d2208ecb91177a03045af8289302a2bfa07ac0c10f1903be18d831d2f0503ae1348235148503065c880eb13720302075c927177e03bc5dd80eb1d6e2eac5c8836d0db2602c2ad40ef9d6a03060608bbd17221b3c1a9836915fe03bc5df80eb1776514446988d111961d2440691dd15fe2ccc07a8039176e5aac58d40f596660734afd944f0c4a2d240e797d7163503be1b48b33177a249c0ef806d030a2b4c218953b05c61d741b983890d2a2c6c5a498691775030649380c081d71a2c3a2877d1636038e13780c784f60002060ce0d03bd02f608893ca8153042409f96a301e901ae03e80571fd6038c809806b202e02a405e8ff701823f8c9e7819f032a0b547f681c510e2041cbbc40c1817a3fdc07780c0817b038c8098079245a016c810806b202e06747d681911fda015c7f5819b1fc6051c09e90270b2216a48128409099a5742054c06b202e02a40ce8fad00ae3fac0cd8fe3028e06b406382d5017a03ac2f988f4818f016c810806b202e06747d681911fda015c7f5819b1fc6051c09e902700fe3cf425d90250b520472054c06b202e038c8098ff701de03040548fe28183015c7f58103007a052405e82d5026605fc3e340bd807a038c809805b204201647ff80571fd601ec03e832d0542002c09487ba80d703041ac80c106ca02f40638ff700d6063c03c807d12a64e3c13c8001128e2b644be40c1818e3fdc03580bd0dc2063c03c807d018228549c7827915b204de622800081830d5c05e86e1130102f60638ff700d606647f180591ffe015c7f5802700fa02f476e8174817b031c7fb806b03323f8c1a980e3202601ec03c802700fa01fc44e8fc91ff24bfc154836513ad01ae03597b91f5a031c7fb806b017a407c229818d1fda21c4071901300b23ffc15082c112463fe205ec0c71fee01ac0c68fed10e23eb4071901300b23ffc014807f017a0a841608ff907b2092421f80c0817b5ee4035cfad06a6038c809805b204201647ff80571fd601ec7f181371ff201ac05e9061244a40a42f583ad2e9227441b18ad6817b00a403f83dd1fc6015c7f582a100161eec44280591ffe051c0638ff700b6408403e80610b9240a410b85eb081a258c30580010d1661ea035c0571fd601647ff8fad026e3fe403c802700fa01ac15080bd048e07a4000937d050501ae02b8feb00b23ffc09b8ff900d6418205ec0571fd63eb400587bb0f4a02f209bc2491db901ae02b8feb004e01f42e4806b02e9031e013807d026e05d409b80571fd6052402d902100b23ffc01f82112f723f8c06389c90f7504de07882a100ae3fac0e48fe300161eec01e8149026d072607780591ffe038c80982c11ff2084401f80571fd6052402d902100c210244e540ef81de1264000417f80ae3fac0a3813780b6408402c8fff0253029c81440e380b2015c7f58a89025205fc09b80e31fc504de0e48fad0076016c81081371fee0b340ff840d205107fe094805900ae3ffc7f5814b01aa041c1d28fed032a405a09bcfad0252016402b8a891ffe08547f5814b00b6408403d80610336063480b8fed027a041c81381370f820e8c00092e50b52409420a94be839306640cf81c91fed07ae1d1800083930e9480b4129825205fe150802700fa5ee47f182a702eb079c7fc41298252015c7f580591ffe05d440c801c82eb016c810840900b2015c54488eb1fd6134481384cd204a3ffc10a814b00c227249638ff70b5227ac247849b092e278c4fa850513c104a602d902100ae01641888feb09a2409c26690251ffe08540a586f9003a0c2c40c828d11d227247fb85a91311038ea1981fe81ab085416f8e78818f0aa4005406b84920aa403540c3858257ea04ec36106c62c1a003c0512715000606390cd013a42040619175029a04a4003904d01aa45dc07184cd22e212ec00090a7031e25747e7816d2021000606390cd013a42040619175029a04a4003904d0976) (ReplayFast.packedGroup 6 0x38b44838c80859f0b3c5b685210ab715147164521859e17241a6c52510cd0b3e2ad85411b8a154c29082cf069a371a167cdc50cba0b3cbdb8c170fca35522adc5410a7636e22a9cccb0a82336a1e4c23705120f246ae8c91111a221c1ce97d88a9f08dc14489dd0672209499984c123dd14962928eb5172d14a63b484c48a1b14345b645258a4a0db436c849530162db2292ca3b1721144e2ae80c08a1b14f4283c541172114161b183bc8a03155c1fc8a9a85f714f45b6428d851a1b74b0c87e305f6492227ecedd212913c638286a489d704c46e244d38ba204ba262c68b1146031a250c1e111bd04761a9811c893f14542d844998af21bf43b686130ebd10e6335843883cb0794a47449786b20ddc1378497105e168c1d7449786b2223a247c6a30d3a0d5ca7d4489839a276a239c0ab02c21dca1b5c28906aa0daa226c26f000107fe34581fe88831744bd041298ed24e440948b6d059314f45c74007800e0b22087c007021d0fce003893887cf001c56643e5800e2652171c00705c50f7600384c487ab001c30e43b9800e5ba2021c00700850e660038bde816b001c05a4343800e268a16fc00729010b6600389c6859b001cc5e4285800e2b42141c00707a9096e0038eb08483001c7534211800e3a8a0ddc0071d35036e0038e9681ab001c74140a3800e39b204ac0071cc101fe0038e0c80fb001c6fa407b800e297203cc0071bb901ae0038c1880b7001c5734059800e2b7202bc007116d01560038ad2806f001c01b404b800e0252014c76f06d20a3c36e872b0052540437e84e30e2900a6003865f056e1bcc95f863b1bc24afc3b7933f0b0d009e16690c8804b1d141c740238cca081a00ac14b01a9001e00a8007004a01e403e82830045009603c807d050625f40008269134d008e4a38000800f00540118241000e201402d805505be29ac1bf8992800f0904011868b002a016c014805500fe01ac8da8409000e419403d843f08960f648d84007800e0a84011801500b646d4204805500d6039c02b9097004a0904345800b0f76215c250854b093d001e011801500b646d402a806b01ce016489e8057212e0094120868b0096009c03e97b920ca00f40a38007148208440f3911a800f016c8da840900aa01ac073868b000e21542a584a0800f015c84b8147007a016489e8007237901ee073849f10a2214c3d5930d1e66532c85581931fb1009612080230d16005403d805b00b2012c012802900aa015c03f806b127a1974c038805273e04bc83083dd07e6036c84b913d236a419488d91b101ce10240818147037608441d9879900ea1e4c5208783109a11041e4844d01460fac8f38ace81b720144c780da8483008c00a834300aa01ac02d81f304be23ea0f9c46d2369008e00a805b00aa008c2ab847f1e0e4afc53581f314be15742b0839883e7155c95f8a6b064a2472011c02305b207cc12d824112e229a2120c015004607cc12d867f00f201f4142865f04810a1600a802303e6096c33f987d00b60154783875b06e60a145238a3912b21974c038eb50db226ec59b89fe850b01ec03c807f00fa3f2401483db002a3bda12dd86d15d507ce011807b00f201f403f894105b2005402a806b06e619fc379987d121e0d0c0f983591256193c366825b26b20c44197837300b2015c1c588fb06160a1407a425b84b623ea0f9c34300b63aac48488bf03e623ea1a1c05500d6016c02c846d22810b6602a805b307210dcc7882d88047008c15b898480470054011805500b60b7e34084991335008e00a8985064a00a403f83d900b63aac1b982df11ba218402c80231dee2dbc51e8a1b14461c7c25c8a5485bf4b549578a6281b701ec03c807d00fe250200ac98506860f941dc85a70eee1dec49a893d0c92155c96a88df111619c400a89470d1d00562ab92d511b61e24a4c874500b601542ff801501b6263416f952900b601e41c9863f27e6250a16fc02700fa273436d96ee802b17fc2ab92d511b61e24a4c805b00ae005416f85010ae261fc18883e708e615144e043e7aa520f9c4f4852912c10f9e3678543276625a206dca5301b6256a16fca6f12ca036e36793b2802b17fc96a88db0f12526424484732a524b5446f92e30be20f9c46d878911ba036c00a89e912c20b7c29440db8d9e036c9d9894c88e7009c03e89cd13761b6c33196ee87731dc41dc43e587ca24ba224c1cf16c510e6af288ad1d010f9602d80590dea17ea00ac07900b6015402b807d12c20a0c13a801486870d0c3b8805500b611fc4878343018212343b7893486870d0c1f2893d0a86245a1f2c343127a245c4c289210772016c02a854d08fe0f9448e950b12190f962a683e52a7624321f2c16f030a09dc484439994ae5a2c52d43438eee0d0c3ba805500b611fc1cc876914d50e663b48abf091a2b921a1c77700aa016c23f834314be1dd453383990db2294cc7980ab2d16602c52d854114350e6602a805b08fe015c27e8a5730e6236c7ef91f50cca5d1c4d089bd12b6636450043438eea1b641f2834308725a2c1cc80ab301625844b4854112b110e602a805b00f601fc28f902312de1234224434387ca01e402d805700fa0a0c1a184390a0e13f42398275156d11ce13a8449952e1424540443980f201f414183e50686016c02a902331e609d4b458ab7150214ec55043e58ac6))) (q (ReplayFast.packedGroup 6 0x25c09f804d098e3c047ba85a5082a03c47ba80d31e0101360a08ea5009a01bc8618ec1007a025c780813f1eea169407880851eb60064a6196991ef505060a08dcb1d15050603790c3012e02ec28181a0827f025c78080851eb6107c7bd816101e201bc00c85bf0b7a088c20b81411e3208ac0258c6b01fa3a94745804d007652fc04c81870efe040409f4141844601bc01f81871e9a430c7758ec10fbe076204bc0851eb601bc04b8f75083e01640fd8f7b05b608ac78c93d7007e16ec2dc8145030e3514425409781fe05740428f5b0032105404b903700963ca4107822b00a23dec78c8173007e220443d807512a2039c74595951d49025e20a815d00de16f42dd841b1ef63dc40b9889910860fb42638140810b01bc73b822f010901be04b8f29022201bc7ba841505aa16fc2dd80971e5207e42dc87f5110218347bd4227882201c20ecc5bf0b720a9c0ec41738b7616e411184190c19025e17b8f5b05fe01bc7ba82d5003216ec2dc8f7b044610643068881103a0c7c150926b1d820a9c30b8f1880e316f42dc84bd079d01be03880971e520bdc0374097822201c60b9809700e257cc0d2417385aa16fc2dd81731e5207e43fa884d0b7a089a04bc2d50b7e16ec0b98f2903f21fd442685bd012e089e26384e509d23de4b408f70812f0b542df85bb02e63ca40fc87ed00a201c4760803d0b7a075c77581050f06025c05094cf1d4905ce17b83011eb63da40b98f0104fa075c77581610b7a16ec1ce8f3b1efe03fc11385ad1d8e40b47b8848b1d4909f60b98f0106023da417b8f5b00e23b042de85bb098e13a47b8827d1eda101c1f68845015320e426080a884fb107c0fd839d1e7507ee1138058830f13a47b8805300320514206965082e70c047b482f7073e3d6a0a2c5bd0b76131c2748f71081a0fb2088c2171ef502a62de85b91fa901c6935807100ba3d6c16a80190b7e16ec15080a91e5220540fc40a99cee0c0c35284df2c3101c602e806f9eb6088c7bd406581e211f202ec2f305ee525c93540198b7e16ec03780191e02053c0aa81491d823d6c76b805d05aa0bdc9358f290fc2044202ec0191e02052476b814f1d8205547ad81571eea051473b80a88033006402e80bd1dae051c0c68ec080bb006402e8f5b02a2052c76093e31dad017677581fb1d82051c76b81531eea0414032805d00de16fc2de827d1d1603ec03888990fd61dfc0508ea502e6061c79440719ef601c403785bb0b72183213eceeb03f63b047bd810500ca0174038806f0b7e16f42dd85b901361e0c44d860c83f70064034806500ba16fc2de81991d16026c9f18ed7020e1dfc3cf963a822316fc2dc81fa803301a403785bf0b760b5400c8f7502a605340ac8ec11dae3d6c0c682f71dd63ca40fc87ed261a04420fdc2a1058207ea088c1992c6a3a2a00cc2d500ca017403785bf0b7a16ec0888ed7028e3b0400c8f2903f21fb40c6827c8033044476b814b1eb6051c760806900ca017473b85bf0b7a16e417c8229031a06647758e8b020e026c3bf80190f3e1f44b0980bf02ee3db421f85450a82030c20f834717322e4c3088af084fb3bac083878304e7026c138c1991d150966050824f831a3baa0fdc1d91e31044616a806500ba01bc2df85bd0b76093c75281fb020204440848eeb1d8202840a887831eb61fb417b81f91e5107ee16a807100de051473b85bf0b7a16eca9694cd24ae131c26f8f710d4a0fb442587f303f207ea127c07100de051473b85bd0b7603dcb13952d299a495c26384df1ee21a941f6884b0fe6061c0fdcf2905ee3d6c93581511d81061e2df85bb03f20b5406b802b24b905ce17b94d12fc5007e3b482f11442007c2f0417181e22a8a090c523020a2b1a08fc379046e0d5cbef40f5837a03d415b80eb01ea150c29d986d1cd503d609080f5023e03ac0de8a330a7635fa090c1bd2d6203ac2a1991d0659047e0de80eb023e04845fb817119ee098c0ff41718a7603aa090c1bd01d6150c0908c492d6214ec61f412186aa0a240de80eb023e172454e81d50242061a08fc5c9153a10fc6818c4732222b8c56f828906aa194c11b811f049e04863fd8883101a05cc8f7411f8fca635c11b8355051212a42dc872504e209cc12c888d04fa0f1c1e2880f1016047c3a4921b0f3a0484536934f067215ec2a781710f461fbc0fd878484b309cc13887e50ca60e7418e96b9023e20941e3948281eb1df419640eb8b9209540758d6d19b61b54327835d051232041bb80f481d7336c2928e2d185a0d9c0ea86d501d6320212ac34d1c5907ee0fd879a837b0b3c2a986d50b9216e4392852110ce12a42ad8a4d1492305c6aa865303aa0a241ad82370ada06f49b198a904aa088408f854f017e04843d182ad13ba1fbc407880b02e24ccc90d879d0bb25ae41e287850f360b9412c81fa837b0d6c14481d50ca61b543fd8883101a17640b9c4c10559047e11b835b0512075432984a90daa1e5c3c387a30fd615ec08f858704aa1fec3fb8883101a179490d82ab06725ae40b982dd31ae07ec2ec81bd078a1dfa0fdc5e903f5161e2a780be8af708dc1ad828903aa194c36a89dd1dce05cc05f456d8c02181c6e08dc50a8621746e3454f86b6026c2a7455b8b9214842a088668a432df42a085250ab50b3e167855318ce4d3460b42cf8a820b3c2a985c9069a) (q (ReplayFast.packedGroup 6 0x56c08484ef1f0a04ec04bc4f124d5021684990e323020554189813280eb4604037c223235900fe02980612b82468a00ac14b009e086c01f81cd031a06648548fd7020e03b400a8793226e4c340fd829080cf131c8d5818d21520664083817b1eba3f5c2918d9d013605dc3e7843f2bd90196232846d2246405a02cc4172359013607884092ce100865749486803b08ac02c4019803216ec2dc80751e0200740338d3d0fae211c6638f7a803b025c745808500ca01d4780806f1eda00847ba804d1dae006473b80c30b22114469e87d70356205c0859705068e0a840548f5b003a3cecc578f28818701d478085a3018102a603a8f0101e21f6442b842f1ef5025e03a8f0100ca01bc7b680850b46064c760804d1dae040c07880191a7a1f4c3ec87c110ae55bc26380971ee24eacb258465087e206c7bd408580ca013476b8ea5010a3b0408180a901323a2c0268ed7020601d47808ea500de3db40108f75083e006473b8d3d0fa61f5442187c10f6e55bc00584c70542034c0618f7081a7102406f40c3a7564784b25954523c60eec23c897f08ae4a7c08d408580ea3c0400c819308b63a2a032c04d1dae3bac08380651d4a0284054406580ea3c040268ed71dd603c40378f6d0032186c310808501363a2c03287cd0b464c4c69e95d3098e1f4c42780971ee257049d58f7908ca148c2b7927702f1025e03a8f01003234f43e988430b7a16ec204967e80cb01d4780804d1dae041c07880211eea01bc7b6804f00321f543e1956f038a131c0328f792b823dfc7b8871308123d6c18b8792810b013476b8107009e16fc2de87830faa01d478080191a7901d60378f6d00423dd420f804d1dae013c00c85bf0b7a05ac03a8eeb020e0214745803b01da026c3c1877f0f3e025c75280f70096083c3c984092c665a247b84097809a3b5c08380a8810b02140cc8ec0810b01bc7b680211eea107c16f95f7007a01bc7b680211eea107c16f820f00ea3bac0b5804d1dae013c00c85bb0b72115c0428097018616a464a807129be13844ce8d112a8e53743158f7b1e7609acb4640c3809a3b5c00c8f790a4622f4c1f87c91d4a20acb3d965e812f01bc7b6841f009a3b5c2638c950b5a16a47bc84d11ee20ed4aa291e32c1a13ca042c06f1eda10fc0268ed7020e107c00c81250f7e21e404284c7192a16442d48fa31ef10216026947d1dad01d60378f6d00423dd420f804d1dae01d42638c950b523de42688f712a8a592c9d58663031e5cba03ac04d1dae01bc7b6818d1d82040c01e804f0b7e16f445e87c30f0601d47b895452c96198c0c78e8b2e5e02648918ea480eb16f42dd8484804301d478080211d82013476b8085020e093a042c0751e02008476080851d4a025c061818d04e63baa04bc04d1dae132c04b8f788187013476b804f0b7e16f402487c301861e0a042c0751e02008476080850152030e01d82708153039c0378f6d009a3b5c02780190b7e16f43c180a90f86119423681351ee2131c9d5408580420964760402180de3db40268ed7009e00f408180211ef2021426384cd012e3dc475293ab01ce1194054809901423a2c0c78eea815316fc2de9388810b013476b8415117a1f24437859f0109008602680211dad01d607885a500ea3b0425d804d2c3e3b5a04bc06f1eda013476b84c7099a57047b840758b4a03c420a806f1eda013476b801903621f4c42180751ee2592c21f87db08ca4eac2639313088a02a477540758b7a16ec26683ec80df16f42dc806f1ef6104c22583cc80e31bdc28f406f881e01bc78080f1008221040268ed7009e006403a807101863cea038c04d1dae013c00c8841008201d410780711eea034c760816700de3c0441b87c1108620e42de85bb012e3a9407c8ec71ee23dec1f58d01043a11947948f1927064dfc77582d50389025e0388f7501a63b040b3883b0f4620dc421804101be3dc404b80fd1ce63a2a06fc5bd0b7611b41f540d390821efc0268ed700322962061c2211ef502a60c98e8a80e301bc780883910d2006425c85a1263d01be41b804100e202a47ba84bd00de3b02054c40f108220dc020804d1dae013c00c85bf0b7a02a406f80ff01ee03ec03a8f3b1d4a3a2c088821f043202647948f5b1e321dfc06181031d8102a60b5840f106e210c020804d1dae025c7b88ce1183e3de204bc841107e013476b804f003216ec2dc8ec7041e01d46a28f7a80e321043df804d1dae01c43de8ec080e320dc020806f809a3b5c02785bf0b7a06640c68e8b1dd6026c083877e809b01bc069806f00e202f47758105009a3db400c85bb2872131c04b884509063dc42748f75097a52cc1134097809a02a47b640719e0201bc9f180711eea572c0d24071828201bc9f18ec1009a3db400c8411097a01c441c884110d21efc2859603098e025a0a0c06f028901360378141009a3c040a2c5a50b3a3dd44b68f78809b3dec0379439098e05740a093e31d8200f40268f3b01e616f42dd85b90442105c34681870c163dd444c859910863de41f683411ee105060268f3b0b7616e40a088851ef6088420b868d0c1505067bd886d00de0504a1c84c727c63b0401e804d1e7603cc00c8221082e061c2878f748283013479d8e771e020e841d48f691eb63dfc38d83ee827f1edca2d40d3a7c63b0204bc5031dd5021600c850e809b) (ReplayFast.packedGroup 6 0x1348d5852303322b1c7eb403380ba469c20a8fd701da11445868065215258cc3d48859093a119400990930f461f1408380150fd2468c9d5919d08c61b0200ac04d031a004c84990a9020e0054019919d098e01340cc8fd70136469c009909300921f0c9869644802b145c026818d215200cc8ce8041098e004c849804f1f0a06647eb845300c246ac364805301da460400a96330296445c3d18797003a087c00040618136041c29195ee8067131c0268013212601840c690a9020e00cc2c885a92356019c27391a308d6597c43e887f106a1f1442b9681026a0ec40349737087e5852033c04d00c20634854841f006616a48d585230026424c08383b7033210fc7eb809b01da2aca019cf85009a018420f81630026424c038806709b601bc01997050dba1e02037c199083e5c54b9b86db0e8610cc0034065831a0132030c013212601340c690a9020e01747eb91a7098e01243e1930d2c6d01760cc804c80a7104420391a709c2468a026c04d234e438c02985a10181014e2db804da1c6059c026805d233a019407885910026424c0a481b10fb2013c7c291ad082e01dc88b8053092222c40198061025d019600990930292013c37a870b235a001403a817080c31b747c2878080bb013420790e301e216440099093029206c441e805d0fb101360b380650026424c8718149009e3e14078804d0d6e1af426d851f10ca101420e919d234646b438b80410766112c0299117043a4e848f8404d9f0a01348c086310e160b12026c06f02ce004c84990e30292013c030851f10ca10748ce91a3235a0104111804c80c3438c078806f0026424c26393132152064c7eb845100c101be2d190e280cb438c8d585970b6a0302030c013212605240d89313088a42a40c98fd680bb004c849804f1f0a46b411180772302445c029c631297500fe260919c805712ec82e4021a75647848f1954d12fd004e01090e3002646ac2cb80c1002616d4010c01323560084232846f286e405a010c02b031a42a401091a7082a004c8d5859903323f5c22880ed261e58ca015c021234e41740a98415002646ac2cc803f098e143c434930d005642a40c7953d1fae58fc80b402b82de417485491a7235605bc0bd802a807f00848d380132356075c854952d2c32045482e8533005712ec5a94021802646ac01081d72152148c9eb952d2c3200cc089811520ba14cc7c28b8f0982467437797148043145400991ab0b2a0302009c05d0026460401590a9004216a42728be520ba054405991a300a601d401f81dd1fad00fe0628f3123390086010803f00bf03b47eb403f80ba004c8c0802b033242a482e91a70976516c3df886f161a0f2c8d64021a34e01740108fd70332417425d802b2152417408280132302056401f91a300a6102c040403f805642a4082801323020564b3b841500c201bc3cc4021802646048d38159005642a402e815d00be468c27a84150bce5864080905d00ca0084227919d007e020603a879880cb00ec8c091a702b25f1401f95c100ea592c80b8793087e5a4202fc02b2152026c01d80132302469c0ac805d02ba57347c280530816019453292c70f2a1e8c3dd887b017e10fc02f808120ba5f14aee975f222e0a843b395fb235a172489b85eb0c190206b0c809727c5017e0099181234e0564205803b00a6019496387bb005642a4a43905d2c32131c02f4065802601d202fd1a70816014c01d918102b2506a015c013230201740eb9601031a131c27a91a7157241748d1818f1fae54f480b80e10976469c586845100ca13ea009c05d1f0a13dc35c802b226e017c009919680bf0204a2a82f32e465a0c2bc81c880570bdc1149525139d004e0159017002642a405080e700c2097c02f80cf0f5e029c16a896d27c6469c82e91ad02a6106453e40a78056405c00990a904be0174073805f1f0a13dc0538fd7033241740fa87b528b61c448d340a784be1b7462c87af0fde28b488b889d037246b410b94da802700ac80b806100ba075c05e9601031a063c27a82d505ee469c82e8fd7234644dc0a984bb0816004c02fc2172359004e07082b90f321fac00994da8057017407b802b2c4e54b2015c05d205a0174a9e8f8509ee1ac40ae95cd0aee51bcbfc81a900560b1202ed0e300ba017c2d091a680bf2f94b0081a480bb02a487180f1014e468c02f98dd28aa42a48cb80c301a6405c06f814f20ba017486140df83621a4c3e9825f0f5644dc79982f708ca13e2061d0e30152017cc6e90a928aa465c05391a301e2469c0ab81b10fa61eac06190170142289cafe915b226e08bc17b95251edd030e23d946f1361017e05391a30152438c078918102aa037c8d3841501f211ecae0946f2c324674be28fd70186017c1fa40f981be469c20a90e3015203c403096190185037e871918102aa029c8d180a901e2580485481b10fa61eac06990171e661194b1080332999034e20e95c90066576a053c0a72302034c5f2905d21c6053c07881b10fae33f48d640a781a658048548be520ba438c0a7803d02c202a407881b10fa61f643d591ad2cce27240538221202e083c89b915b18d60bdcb4f40d3815258648d3840b21c6055c02980a901e2417406198dd215206c409f87d4818701d48d3905d007a438c0ab9670815302a482e84e5234e13d48d1840b21c6131c07893148153))))) (q (q (q (ReplayFast.packedGroup 6 0x1894755964b003a1c7428e851b008a01cc81b401d802a017415b8b6d003a15145c78eab0c4a1bd43bd92f9064a0114c5796d125ee023407f92eb0b6e01dc38881c0807f61b402e803f1c5a0c94703856730da0c9402e8e07007e38b437480150c4a07c4c528c7e807f61b415b803e802b0174c3682b7002a0164c36832500ba00547038e250dda16ec15b8b6d0e4619c402f81f7012a38845c78651084e159c6158a4f18fd017ec36805d002a3744c36832500ba0054703856b056e2db421287231c4a1bb42dd8c7f1856608c32c91ed11bd0166716803f80be4afa00ec05d30da2e6200ac05d056e2db42a28b8f0ef6239c34c8015045e00fc4f6832700b21dec29b86190a36007404d40598df21dec4f684af0d32239c04a85d730da0adc1928185282a5ce41c8805900c20f7c03a801d010101d62db84210731018637c803500c20c2435c920080b31be42018215006a1ae4184403f8ef6239c02e82b716da15145c78095064a016420091e114f200fc29b818f1ded01663bd8699002a08bc188826711ce017415b8b6d0a8a2e3c04a85d700b214dc35b86bd096618641f2973700e703f477b40598a8a2e3c0c280dd00e60e5403a8dcd1a36355c1688c68802b1dec34c826711ce017415b8b6d0a8a2e3c04a85d7064a22c438e80150a6214dc821855702de57cc9698185072254bcad78059012e20a44718584812f56bc1c880751a36355c19d8c68812b1dec19286810ae6092c54196d5136a0ffa03bd22924c223e4755405d808a01dc28d851d00ba61b43bd92f9056e028462185d7012e007474a8477014e03f40c9972513ce02541ea843d0135029e621807f136e0e44bd383450d4256bc80a918d1fa212fc229968f16fa2dec5a0805315e9007628d877b0b5200740fd8057002a03542e281ca814301dc28e851b30da1dec97c82b7064a310c2eb80972da202840c881850b6a0dc41c881190dba224cad787070dea100422e854d00ea2daa050c51b0a3a1dec05380a111ce026e29b89730d6e1af404d40a78b52239c29a40a18dba239c29b86bd11ca026e02181a2812f48648f597588127464425d9054810b15342a18365181d02061b88e9480ef1dec03b405d8ef6017403bc71d069e16da039c1852b5d017615b937d2c963aac65581f7007261b43bd83250a3a146cc3e86990cce08ac02e8c6b13da01cc54f80770a9a117203bcb6f040a01dc6c78d9118161b3c47b97c280ef01d40dd95ae80eb07cc80e407380e632ac1574073856e4df401c877b00e60f4c03a85b500721dec00e869880eb16cc38e822d073101ceb9b85ae80e30a340a1406f96122bf42b38afa80d717fc5ee406984f604da033c3710502002a032cc5118a631546268c4f1896192c33586cf13bd018625983c080bf310c2ba806c80bb079c960803507b24df202cce271ada30b469484ff1901014e37597ec809b1404161404992160c6a020c055118500fe046809300d500f601d81c68057138c2ed4025824607ba010c72f042500661f883e6802b1ae4463401385462872008c55d1ab1002e00591a70026424c00a8929099a468c00890172cee0062008c0e70021006602f801180162c3400840158032002c8d380150055004600591a7002a417400884bb0033004c849801528fa4172008c00b234e004c849801520ba040c02780112bea004c849801520ba040c0a38011024a1efc437800b234e01cc28840118016469c0099093099a468c263801500425f12005c0132126005482e8103028e3e0c00c803f0b22004487180f1004a497c0d887d30faa1f043db88bd2b46002c25386d7050e0c54a93880b055608748d64025807e004487180f10b22004c849801520ba051c01e804f00b259c2008c03f0b5246ac0099093002a41740a3803d009e00443da87bb0f821f2c42788bd2b4613448d1841d0732083c012818f1fae03b4024402585aa46ac2c880150026424c85481a90a4623bc0bc9017065e51bc23283750ade00948cb4011807e16a48d5816b0026424c00a905d0206051c0928a59036a467420f804b041e0104854804d2346102469f846b09a200446519226809b005482e803f0b5246ac02090a90242148c261964b25fe54ec5d98afd32662c62020c03f0b5246ac0c78fd731c254f480b403f8026424c00a905d0206051c01f8125008246ac009909301821674871805d002a41743da87bb0f8222f4268855f0ac2468c20e8053009a2cac9268b3c80bb004c8498041235600fc00a905d054208c44a587bb09a2468c20e805311c1010601f80132126005482e8103028e010402e953d031e405c0b68fd680bb438c078803f0026424c00a905d0206168c92f4041807e004c849801520ba040c0a381250f6a1f2c3d5947d098e42a40d49597202e039c79988ef08ca568201fc01520ba010420f803e8083004c849801520ba040c0a38041192a131c09a87c700a60134a3a40538026424c00a905d028e00f40278057000246b407984170bed01360099093002a41740a3803d009e46042f7801d000203cc10f804980b24b1a020c0132126005482e8103028e438c69e87d30faa1f043db88bd0016131c78d8084806710241f440158066004c84980652152041c00a804d008216a40cc88651fae46742318ef7013659143cf87cb018225240bb40418026424c03290a9020e) (ReplayFast.packedGroup 6 0x9d446f88db11c61d24937973d23ea20ccb5582650d0a02bc5389747195d01ee37c837f00f6028e46f973d0c4e267203dc68b0e8a0074011827b06fe09d4c4b8557028225fcbc982012496095c10193fb1e822b0cb908189086e028a008c01d0db2008c09189d506fe19ac45788ad0ff2477440095e52d564a1cc4b88b303e201ec00887030891004636c801d028200442244141803a292a008c745009a356c65786c50021013635a804c80f70dfc4568801116607c48ee92870dd2625c3359511004622bc3fc96ab2bca048c03d897f1a1234846528d1d0aba0a3c48f8d1e80f70dfc45691dd250e1b943359511004622bc3fc96ab2bca27543a2843516c632a41c9807a817f008c0918141017e27541bf82750c9a052c5ee86eb0dd2053e6a08d23238634ba0a5c0230246050405f81ff0e8a1a2c3be85910046048c1bf866b0296237ca888b50829708d4335872324de5fecc4a80e7014a03443d988590886206a0a0c1ff0e8a1a2c3be8591024608d41bf82750cd610e4163835728da181c4f790ef0755048e11a837f0b72193433587230246237cc4b846708de229c40192e0824708d493798a308d2625205fc0bf03fe1a2c37c87450efa09ec011837f04ea19ac6b0872f052a051c0918ddb0dd24a1446f874902825aac389851d19a60a34185414785aa1a2c0ff87450efa08d41bf82750cd61c8c28a814111be625c08385c325520d8422341418e925aaca948cd2817f008c4ea80bf23862f2a05fc68b04f6008c4ea82750cd6048c38180be824707c492582fd27f63d0411c40bf86fe2d8c71f872f250a237c3a496ab19fe1b74350952902c2048a011c03b017e2f14345874504f60dfc011827506ca453c1c8802300fe2eb4096c543172502fe01d80231932187c587807f1912150c63d403b804609d4326866b025a0de411b820d08720b1c1ab946d29fa0ebc1d5809f01d2055436c803b301602fc51b8aca825b04b45b087790a4a15045d6412d80461b64c058b7481db09d4096811106222ab2053c3790281008e05380231789029e0a3835304ea1934335814b054203b40a7928d1486105c10e80a729e64a8c4fb860d02aa220440e831e829f1b3c5c940ed84ea193433587231cfa3a44a9b86eb06fa0c6446f88dd275e1d24408869f0d4617b4b7582e901da253c3718f172959052e59a86d102960c4405394f28297052c59a83532212232c8ee8aad163a623c5d0414b86a62cd488488cb23ba1cc4345874503fe2c743be870d0526626c0a4c1ad0aae16c20a3c235163905061b68b0e80471d141b68b0116c2008c0a04145824a04ec0a1813b091a37dc11b82750c9a0d8415d80bb04a61fdc90d95e71935050e0a18109846e579c08488248287320429d8c8e824b4e7c13d800104ea04920a0cb75058e2f1a09fc31305dd04ee3b4986d273e2f0c00e801e826f0e0cb5791f7115504d62928d6c826704c46aa412d86f253e2092c269192d047e13d804394ea000200ec01d0932047c00d87770dc20074c2386d92d621bccc368a3b1df20dcc0218f5d06a6049208fc777003a0bc42db40439992354c6de8b3718290076c3b96b1008628bc08f801d03da04c208fca2f008661dc3bb8731002a15042928255023e04b437484ab0ace04cc2628d68826704cc66b8e1f1852179441198d882670de41639897160209fc5f6412f972e2d641638af8823f010c2a08525023d04b63398d62824b04dc59c411f96b2145451798770e6209543bb85af0aee2be408f8b7e80875ac402198770eee1b844d98a3b06a62e3c5988afd16ba2dc41e48bac82474f5c37c87e2808761b40918043025a15c4092412d8eee4d840c888c4824b1ddc4f296b1026261dc3bb8125033a04b439d862d0a6e38f477b412d8d6e04d429b404382461ddc0978133034616dc3bb812506a64d842ab96b12a2a04c4581877930ee04b42be81370dd219ac3a3851b0db2375446e80430c5a000429b8275094a2c042f28af2826f2e5c5828bc307922d92099d87702465ac409985710eee04c42db97a71eba065c77b41338eee16d2097c7770dc21ca40999739025e2c0c36c85d0826b5c5c77b413382ce16da096c7790eee1b8459487770dc261b46ea862d25525ac40988aef058e2ce2092c73f30421d02091c7771eba0d4c09281230eee1b843bc987710ce2c245b483c916790496c3b8bc682475ac45be4121b1ae323a08dc27b11b2000208bc2630ee22e6a08ac27511be238c44588332f0e3a0207bd5150ae203dc078411386f219aca3692db29fa0ebc1d588ad0852067c0aa868f0c0e171a088c2c7004604c2085c1d523de5d4c126410986a60782083cbb310b62f4a081c373256d04062d0916081f31b1405e40f78d8e0a5c08b8240817b2a942b89515017a572c2d840f18e0a1b0a070c60f06b20ad206fc25d157503761888353074a0e5a069c39721a20e6c1d0914280e7181403940cf8dba0ac42e640c582160b12061c6c5051902ce24a8c84815310f401b40a786fe2c72050c18d146a08b4924409b865604b450b4097845208941654095a0ca0aa488d4081886e198c964845f07ae565c1dd40778b3e1daa03ac46f08d64062039d6df16d10186b3c847f099201245548dd880bf05a41d6405d82ca5ce202cd8e917a101162e08bd2803b06f46df401580ba1dec15b8b6d002a)) (q (ReplayFast.packedGroup 6 0x440224059803a0302028c39701a603741cf83a9229d013643a8a7706ae1ec40598c0b091a305200fc04d0ed21b8402686f30ed21b6400e80c100a261b43bc801f273e2c145b28b39166e2f0a026c05906de1de402686d930da01ac03a8b57170e2bdc0768b2a80eb0074060804d00a21de402c836f00d60d4c2b192af11b647d42468b0516ca2ce414494f080d700740608b8b091a2f4202cc04d003a1b64c058bfd090d014602883730db21da43798ef880a31de4039404d80a201643bc804d165201648fe801d01821de4ba381330a8e2d6202cc77900b20144035830d003a030432e974716122bd42a3812e80d701640268aee80b30144c3691fd009a007402c8111167a5d1c0608b9b0a8e2df202cc04d23fa0d5c00e8b3917a201644c5836f026e1a245a7404d803a01343bc91fd30da01445b28bd100b22e94582833d0d5d013602691fd0ef2119400e805100d604440608afb15da15841b5406b8d1609ec65083912dbe0d548a78b0929f204fc32696b9046e0c4418e882524361d24937882d13b6094c1d781cd01d22b24b0c819520f642949059895164901463b48686809b1de40268779161e09bc345827b00021da45b4404d961e09bc345827b05421cc43a2837f0722000457983610022453c08e8ba311be1c02023c075203500ae37c872d0dba1b1453d94e480070db4398802b2dea000a015c02b00761b7cc058495162100ae13a864d0db200ac58f86e700d500ae00e980b0056470c54a404580460d4c1b680a7161e005e13a864d0cd608dc1068439058e51b4a7e92772d9e027c30483ab035e0eba008c0230e8a1a2c0ff8003002216443be804506da0d4c0ff868b0e8a164437a877d024627541bf866b008e5444c4b855d08c25cd424a849b1062222c00b86091d01011e46f888b028101160ff87450d1616443be8739004627541bf804716c60b1c022404783fe1d14345836d0ef9011601184392d9e081c1b781da8023000c0118011008a011c06680a4808f008c0ff89d5003a1ce46d98207322d0116011800306a6004402686e90dd61aa409181ff046a27541bf8045003a1ce4028882511be1a9cc4b8557008d014602686e5024608d41bf866b0e461d24bfd973d04da108c34280bb2ffd0116011800306a600440268045014901361bf866b250a0bf446f80510e92020c05f404580060d4c011812313aa09d433586a90dd20114026820d28e6049a022c02303fe1a2c37c87450efa048c1bf807b1bb61a14b9e88df008a625a066c68b03fe1d143be8353024608d44ea82750c9a001456a8df9017e38fc8fe8e530226112205fc12306fe09d4326866b250a2f7453088c911be182430381550e92276413640a580060d4c01189d50cd602946a095e3303233fc1b48b62814b0d4c091837f0cd61bd405280bf0d0a5cf446f9511134a4a1a05fc12306fe16e413a864d0cd61c8c69195e32a6e1bacc0c8e9119a6237c46e8bdd05fa358416b863b0e9212942e588a8814b0d4c8e18d232bc63a4466983110dba2ab2008c00306a6008c09189d506fe16e43358723058e004446f9511250e625c3748557008e053c01189d50246000c16383530e4619ac2dc801111be54441bf92870dd2625c2ab8047009a073c01189d502460b1c1bf87230cd616e400183530022237c94386e92a22625c2ab804703fe1d14345877d009a01ec6ed8045b1ca011203dc1232386051a026cd6116c6470c6b84047803a0db45b18d0d1ab60fe46b74011846a1d244a7826c8007008c091823513aa16e4326866b0d1602fc00e86d90022000c026807b014a0b1c02391c315162d8caf1953719e2237c1478669123e391a023c2c70c9a19ac69080472bc654dc66788df051e19a448f8dde814b01ec00e80230022000c02686d9024602948e1980b1b19029603d801d0db2008c4ea980b1b6501ee3a280230022000c02686f71d0219ac36c89d506fe09d424a807b11be236c471874924de47d441996ab04ca02bcc0580a516c6028c0ed40a591be1d24b55868b0e8a1bdc8e1814114e6028e1c9821080f71b6409189d50cd65444c058d152386344a00bc2350cd61c8c93797fb1166625405280d10f5e1eb43f780170855013600e86d9009a00ac1bf80a311c620cc03d40a38cd65444480928680f71d14091837f04ea19ac3ff878f10525aac459826503e202bc4bf97111ab6333c31b828f07260d22026c01d0db227541bf866b086a31c446f88db11c60bf43a491f5106601440578b630056602c3bc81310a0e391a015c49500f5000e01180111d02181c304866b024608d44ea837f0e460b54026800311be00ac3a4926f2ff622ccc4a80e7014a028c0e888fd03f1028e36c89fd00f7602c0984003846a0dfc13a866b250e625c3548003089100ae335801d0db21ca4091823513aa0dfc13a88df11b6238c3a4926f23ea20ccb55989504ca03340578b63052a1ad4292807b005654a4678853b19d101ee6f6853b1bc5013637c802300223a04303837f00f6470c051868b0e8a007436c823506fe09d43359287312e1aa4026814b00070834163835728da049c00189ee82970074c058a7680f71a2c37c80110db2008c091827b046a0dfc13a807b02824a1c35486e9029625fc342924b2e7a4fec7a088251966190c199414b803a375cc058384828319ac00e812306fe) (q (ReplayFast.packedGroup 6 0x29204cc2950ba6540c1a584b301690106a1f82eb014500f600187130ede002441396c305020e4401e8073232100f6001870f0e121dbc3bd8009104e5b0c1c880c105020c9c3968041027a255c269807320aa453c8ca8fd1202a054c20b803c80831dbc41396c300e62b1201ec221013200f2019c4cd006500260048987030a1f7402040098e5a1c2438780090ba218e462080a700ae0692053c4b50fba14da004c003014e0a04620876f0d161cb4384870f0e260e34ad79195232210544c3914f01e60884054829f10261b0c25980092116013c0a680b30d2a1ab41ed889d016e4632059c68b0d0219f4bf192eb2266463c2f5892d2ac902a68ca8c41011200d401680a90d0219f406c93d107fa405489980df231e11b463640a98d2a1ab406583db2a6a21d2053c987104d02965629190814703c41ee409f80061914bb38280811f0e4492a4087877e12d40544083852e5dca03dc003179d01e637f87a680eb069c0d58119018901ae001971c806700cca6a8b3e80d31dc40c282a480cf1b441bf850480b3000c07040458006019a01dc03b008a3f1c1218fbe808b09241239102807744448a782451fa1009e31496fa803f000c5e9401d80061df4034401794ea009a001c01700062be200bc017003a28fc001801f0a762bf2011c35300f1005e0018af90006007c57e80170006319400e85132e8e28cc5778af306d62bb200bc01d000630fc00f8ee28007000c00b802300765d1c00e8b9116da12547498e2a8077000c00b8023026a007c00e8731172209540758cdb0dbe61b40928e2b0076050cc05403b803a2e4424a8b6c8047000c02285250046358c36c87690de614a47028cab100a196c7008373166e3352011c003003a04a45c840178006005c03a80230076007c5c780591052238c3a6986d31390166c6c986d19ad00ee292986d1ad1008e00180172e8e0dbc5b68bfd0cb2007c5c784270a4a35a41ab838118f9005e0018075003e007400b97470a1a2e3a00bc023002e1494658401780b20d5c1bc80170075016611b866b06ae57943fb809e804719ac1b08059046e57941bc96cf0fee027c01140598a4a016400f8b8f0aba4e7c0358a8480b31cc402c4075800600745c8406b961e0d4c398823500221284c4d400380064e44001801d018228ccba387750ed2007c29d807519de01ac04340758cca007c5ae8207176101ae041806a800761b4001807500f6023c00f84b0811f01d4001807b008a023c2a3801f16de3534482823706ae36bc514866b2bca005c3fb8da7013f1224941408f80ea000c03d801f0a8e12346c5407b803e00746d28d731c920b1c51f8e4c800701d475a8003003e1da408d4003808a01d403d8eb5013e007c00e80031c5e392469886f72bc6028c673400380ea01ec75a809f003e2ec400f808f0005027e00f801d1c9a151c6d7407b80ea007c03d8bb51d6a007400f8731013e392464396f50021027e75a801f1762007cc4f800280f71be436c83890ed23be2013c3d1004d01d600e853b018101660088b0e808b61b402c804500f6027c05282a100ea03d45e340a580ea1b7c05280a70166602c05d853b1c5502ee00f853b026a050c61640b3814a029c03a84c709d602cc6aa853b0a4902ce5428c170212319a053c6df0b924bb40928c16814b14f403a409f80b2011403a853b0a7a1b643b492ed16d901ee02c804500ea14ec02c804500ea0becba380452a42336c02c80450a7601d600f807500f65d1c043952119dd021e00f8a3327221da461b8e51024235e203dc08730da007c08d4075803e172403a807b0106021c04f8c3730da049204fc5c90275021e3b4801f1b5e1dd424a8e5681071b7c2e4801f30164bb43b48c370eea051472b407b898e01d403d801f0e521dd43b48e57186e33bc1b780831a6a500c410812b1d924e12041c791039a4a0a03dc661003e601c5f7986d03fe33aa03ad6f5003e35e43b48cab023501ae36f801f25da5bd43b48d78808b016400f80450dbe01ac03a808330164bb4b7a8c0330da01ec6ba408380ea007c5c784c70a8e04c203ac6df00ea602c97696f530da14ec6b48c0100f761cc46f811d161d01d6263853d026101ae035804500b2131c03a853d026214ec36f980b06a61ba42b083790e96236c8fa84c700f60984c6c8bda80f72fb4c36811119ad01d600f8b8f00b201ac00f88cf00ea61b4675406b9316011602c8045098e28cc098801f00f5011603580590106131c00f80452e8e04c403dc53d00f5011636c84c7003e1cc45f38cb50a7a04c4c05986d008a32e2041c6d900d6016426380830a7a04c4ba3980b30da0d4c043866b0cf23142043c3790dd215843a588db23ea21cc25594670e46237404f88bb014a0cdc04385270d55021e0438cf917e502963118330813f1a8c247830717a9020e36c84c7003e027c3ba92ed0105027e03a84c7003e33acba38083826201ee2a38b8e80eb1ba42b083790e96238c41988db23ea237443088df11161d24263801f171e1424253854709ae04c4057974717dd01ae02c86e90ac21c8c00f806b00ea0d5414483792a0e1d2c46d91f531b22c0473a84ab171d01d602c806b00ea007c164407580b2131c098866500d628ccc36899d1ad20d4c2b08b0f0b465b02035c4c7119e151c098853b0cca007c3988a3330da26746018d75008b) (ReplayFast.packedGroup 6 0x302016c009037602d400483230e26001c2d885730ee206ecad785570ef60c4422a982b00650086396979f00ea0afc067852d0345001e0048329005a1decc3d802d0ef61dc4003870900120b64297832300420a141c795af016a29d48a74021805a1dc43848009000e0b6421882cd2e2e0c8c38982bf03760e2c1bd8021162a2d640438b932d9a2d12016c7090012001c16c852b0c6a0cac19192e503761f74051838b30cd001e396800906560c8c38787090e2600ec01a802d0062001c01e81bb008e04f40db808d00b20f6403b804d03c6178a03bc1bb0531013601a832b036e02340168031027a01641ec92e5009a01dc0cd80b510e901de01080d11721013615e82c10099016623180db12ed011e004803b037600f4384832b0652531c01a872d005a001c01883230e261dc43bd85ab036a56bc29a8191031a28d40c78f5103c661ec06b804d2e6652a489c804700b229d4b7b405980b2037c634404d9c7a0084070403d80120c8c0dd838a807700241918709009a18ec14c872d0e260024073804d021a14dc38480cf056618ec06a832b036e02344ab92e5027a0c8c38786bb00762af439e803907c221d4010805880771cb408687090012033c159832906461c4c051803d21461d643aa803b24d25c4420080771fc241245eb8c2080ef01dc8c8913b09fa4462026c00901ce0354389832b036e02344ab92e5027a0c8c1948709096a12cc29680370172227c219862f104e0f64051838b0bba4fa4bed829901a6066c02640d380422db45c88ac11146034a073c5ab01a903865b68059242d000e001810681bb000cb53409d8006027206cc00313e5034e001851881a3000c26e40cd80060a02065c00303bd03160018be2817f000c0c5406d800601b205dc003188502de0018a02816b000c4db40b380065bb2054c0031889029e001893a814b000c49b40a380061df204fc003174d02660018b888127000c591409180062d42044c0031765021e0018b9880fb000c5b3406580062f2a031c00306e101860018b3a80bb000c5bd405b80062c1a02bc003178901260018cd8802f000c6b540098006002400b837080431d4425c84bb20bd005e396870f002e207c0af84ad0041005e0c2800300120d4c00b8b1516461b3c02480570ef6010202bc003164a2c8c3be8b21154a5d640178a190c922c5c1b989de8093000c00b8b23162a1dc4020c5490181005e001832f00120c4400b80c10ee21dec22a8aa506fe5d6402092cd26ce5ab42ac8b2a80830dfc33c8353006729d4744402f80aa0a6c1718351087610f414e8036802f000c2c88017095a27ca00bc59100121c3c3898033005e005c466807d0ba6022429c922d14ea1c9a00bc0030b221df41c48759011214e49168016805f164438983110ede16344668393267a00bc0208b9b17522e2c5e685091cc901062c88353039e23242c586fa8067000c2c8870f0e2600cc02085d30686018c03640418ede10dc1c982e28067000c21b877d0b0214d2012c003162a152459140098006002439687090e1e1c4c03f8281004a00cc3b8844100825b5402b816925ca04f4916968301aa0234a6395f10d86178c3c584630ec2027c5b68ac1060a0244265804880af000c02080330ee201fc140871300c10106001870f00661cb42c0857f0eb21c24220877100fe0a040048713014a14b4409804102d2448c972922d011a0224176973b01be100453a8aa91625010630180c08067000c38787090e5a1104004877d006606a40d280fb0b5614d4a9d843d019500ce00180090efa01fc140872d0e1e1c4c02e8033011a310416a80f7103e01042d8852d05ea01cc82a908b01263cf2020c5ab031e0e4403993971fa2464cc7090148067000c004877d004a01fc140870f006616ac82d818f036a015caf8805b0bc656bc1c78874806701740d5800300121df439687130066204c29685b08067000c389807f03260024140872d004a1df436391fb0e1e1c2431c8387154a01043c585e328de060c032825b07f6191cad7803280cb000c36391fb28de0a043968a4505ea016c17680fd0192219c06f8b0f00e6019463a89a918fd0106a37870f0d8e1c4c3848639070e57c49d58a4505ea01cc019d1912116463c0199014804b08b49d68003010e0024012877d0e121cb4387863900fe0a0438988130d8612cc29694bb103e11c402083911c6902462288fd280833104ad7838f2cf2464482a84bb01450096384872d0e1e021c31c94bb010e1cb411680250a5a0102012c0030e1e1c4c043807f0502002439687092daa035423881c310261b0c297881f0ee20094030c61501810096b9d8771045a017cc3d922d12ae0c3c04690990eae0fec03080250992240c485878b151e3722043c0090e121c3c0438099012215d4052c1a502d205fa04cc72d0ba252ea048c0030efa16ac0d240878e1205ec299853525ae54ec36384b5010e18b431a843d297606fc2fc91d5012202642ee93b7011a64d204cc00300121df4116807f05021cb438487130ece1e2c04c881f0147000c264830f09b2381c66a8d63144a349204cc00306e60b4c26484d91c0e380468c8e02812314d429984b5297618b4a9d87712a6a177404893b680834eb4409403d800616048fd877c802f005c0604009800600f4004877b0ede1c3c389943f0082030404c828100e6)))) (q (q (ReplayFast.packedGroup 6 0x5ac0db80ff0d32010a00fc009003d00a6007805a80430274030400d812a002a004c009001a1dc4010400d8182003400480a9005201ec049849500ba198c937874900b6193411a848d291e07344548251016a00bca3980b32ca900360048029111649bc3a4807b0126015c4f880652e7607c4006807d007e1dc4060848d0036470c02d88b32d560dcc05988ff00c100a601480c10ee200fe0048020805300a403e8093001201ec1bb8831016a168cc3540298b220024065805100da5dac1a187590041002601f802900fa32ac004805700c2024cc6b805a807f225c014c04b00c200a401f404b995626fc02b809301220c4c14387fd00b500fe02e8087007e151c060403f8bae00fc044401b8132006c83780c080372dfc00d8b430132001400a8b870d9e632c46591dd2a6e01345c5401b8096006c5c58583002a012c00d8b8b013200145c3804700a5006e1c4801a8097026400a8b8700962e2c3b881ff001d014e5c086e909262dfa025c015170e02645ab861f15ed011e025859100de02f4023805300d22d141be8b7f01026262034c04b00de02f4023854300a72d1c5c78b830d9e014c57e4047809601bc05e800500f2011c0348b8f11b61b3c3c48a1115f9011e03c804b00de16440238543168a3bd4040c32500332d141be8915122200145cb8115003101e6025806f017a4fac05d4047809601bc0028b4d172a0df437586cf2f962f2402388ec80df01bc03c91c3010223c203cc06f010223c4037804b0a2a0c940418079170e244ca948311165663ec58940838b2200142b485431222245458a8b9700320dfc08a989a810301bc37385bb0a86006432b808116fe15a42148a5116290206037804b0a86006437380050aee127c4b58b1480f301bc096807906f2001468c808280f301e404040838102470c5ca854300dd0206037812d00de001446b88cb23ba02042a198ab3131020600288d711aa20cc469888b009616445bf8b130a9a0dfc1928b8717ae5974c3583ab0c0e43ba03cc06f025a470c00288d71196477403c8b630c0a4a8203cc04b2386001446b88d31196477444581cf2fae00641928b1f2a1e2c82037c083171e1b3c03c80810aae01bc02540838096542c0fe964b154a03e49358515095a1cb403c80810aae001406a87212a2a05bc041878b0322127a041cb59047e2e4a040c04b0102542ca8a816f04ee2d642a68b548103012c0028b8f0aca1b3c1de808480f3012c03c8081171e1b3c0418085864a2ec2041c005313e0ef2040d769009501e6025976900962e3c367855700df2c64192837f000a2ec4c6588d510661454c3581ad0b61012e02580ca80d32ebc77a8b468097012c2568051830a0362025c0c10096236c8fa87890a922d641bc853f281e2e3c0b784ad01b1012e06580c10c0a4a84c1a8549172a04e45bf402da43e00b201bd2bf0099003e57c80191612150c0074019806e2bd400c854515f9006601b8af50caa0064002875301825da407c951500762bcc577816f0d960de4737403780321d4c060950b006d006601b804b15ea014457781bb15e600642ab84b725ae02040b7823f160100663a980c100a22bbc0dd8af300962bd457d827702de5d6400c40518ea603040258af515f626a457998e500332bdc33b80188097153457c4019800a006457e875301821ba415b8b050c922be4367869b315a5f2c2ab810315e500de57e80198a862be2007cafd0ea6003c03480c0801f03043b8807915da038c58240098ede26fc0ba4005800a030c1b28f72800b001400a804c800b030c1b18365000a2fbc2a18bec800b0d4c4d5809b051e1b74061872f014201bc0078005271e00242fa81810df20c8c9fd830b010622241f980ad0b1d003e0be96d2800b26ac11e823b07e6005413d86410c6e18bc2ab835301420a3c39987350b221cbc1b280190116083c19481e5012e5c4402589750596014479f8b01000a11d421f81cd06e6586405885a71ffa039422c84ed0c6642bcb3883c3001e21542ec92670946221c1058262803326ac11e823b006e0fcc31b862f1356030c00c804b01920ee2025c0c3010a2e3c2a28b6c80331cbc025858f01620062050c28f036a06cc05c93f5001206040be8a35014218bc11d8037009607a41e985dc8173500c0c6810e80df005413d835300de0e4c05c805080df030c1b283530646212424f806e818726ac1a9807e817316c438985b4816f1cb419080c280f3006c03c838a811b16047f4989080ef021c03ac53b0111016602c91cd213625ec8564059a396493c8e6401b900a006c02c80771761016600d807b0a862e5a00dc771143e006c03a80590ee2287c00d85b680ef1dc42ba87630eca1af4bd440758ee2010a017c38900ee01d402680c1005e02da03bc075009a03040c280b680eb013403a818517222e3c29f808680eb29d41c4829528464f741a88353046618bc5cb8af9162a2cb404396bf0da2290c2678b9280b306d4a57404d8ee2047a023c577112100f607f94ae807703dc05e4035b0520a0a019c6db126500c614a834a805b52dc13c40218152031a004c39327e5001e00481bb001200843b78323071a1c4c0048007005a00843b783232b5e162406040218e2600b400480a30e5a0cac191870f0e12001c35d8a2b065206ec0188759004249e4060829914ea040486040318bbe) (q (ReplayFast.packedGroup 6 0x6600080030031005e003800300422da400080170ee23a1200bc007000600845b4838b002d0086003800300222d6c3748745003a00040028b590d9e007e03997ca803b000c00dc001002a030400cc0070a922d62001c049000200141b4800b022e000c00d81bb0e5e00dc0388019171e2e7436786e92f960dcca7283f68033000400283690016006c0248117000616440dd8543171a02ecc08802d0031006e00a8048802707fc0144011808e0002007c047162d003600080098d9e257a003c0290012000400380c1001a2e6c3f38b14801300440048001000e030458a832f092e014400740118002001c0204009800e03040048b2d001b15240004009865e000400380c1008a08dc32b91f3074e232c0b7921b2d720dcc028848d0036023406540078002005430f811703fd000e0008047022d0006000832f000e018c00380030e5a0034008802b29ca11cca94400780020cbc001800d0df200240038061064602dc04740078002007c150800706f2004a003c001065e000c0038042802700441508001065e000c006801f019a0074a979447010e49ac4cf8013013e0d7c931401d80020cbc15080cd0016007c35c801d009e0304049836b04c215842b186e7013e006c0348064803b00240008003003e014c01d809f119e021a008c001065e00241c84001801201f4008801d001a0a54001872d0df2000400381bb0042015c01c86db06be00ccafd802706150086006800303760184003801f012619e400880c100b60a5437c96ab00421fdc38691dd0d863aa404f402180b6000c0c28093046a09a4043809d1922539c02e4001801a016c0498269003e012c00886f913da018404e800126ca015c77892f280230054001818500b600342c882950006029c052801f00fe0d4c049837f00220d7cbac809f003604549474003806a000c04180770181000e044802100ba109c00f809306fe000a010c01f0096008c001c05b0c9a09d400f866b006a00240068093003a08d4008851523ce01948e1891300060c4419180211d11008e01a80090112003437c801f084610a400d805b04ea0134049801d0022470c2bb86630db6019424f820708be06b403e818f135a0a54011404d8096007a01ac09f0112003437c80a7014a007c05d80bf01960214c0888df11b6238c9998749111647d4419805b015e09d403e872f052a00b4030809d0216045402b83732922074cafd8208805b0c8c1b489750fe22834b0c80350d410036048800d00b2015c2dc8095010e1b4c03a809f005a0174253809701360182016c4a70e5e007c1be86eb0e4600b403588dd10c222ec04280c10a12158493a84d507c60b8403d8065112a006c026842d01021a5c2404075810e003404c86dd051e0284060891f00e9028604a808500ba003404c8087013700242a089f901110266043805900ae00340488061012e129425480892ed203049e1854700b9025e00f86eb0e4629fc46d806a812b016400f80930022016a02cc05900b6007c04886eb06fa4a1c46f926f012a019433a8092812b0164004805b003e19ac04886eb06fa4a1c46f82750c9a49bc391809512fe0e4c049949d00364b847a18a12812b007c04886eb00b607c417e809280b3016c01c801f01221bac049937f00b20bf2035c01f06fa1bacbe68092801b007c04886eb06fa003494388e3106601f405388df0e92236c8fa888b015e00a2006c09100fa0a2c00f86eb001a518c049400d812201f41458009071e007c1be809504ce0e8c035800d05ce013c40880c111ba60d445592a1003615840328069013d025603e8091003e0df437580930cf2600446f926f24fe07c402c406b83e2031402cc05900d500c63458030805f1a2c017403d8d1600f200ec68b0039003e0ba800e80331a2c00c4015802a003a045c68b01b9021615b800e81070c940074081866a003a01cc039001d01ee755800e80f31a54007406f8cde003a034d2df001d017e402800e80b3189400740538d16028a028c76f001d013e3bd800e809b1a04007403f8cfe003a016c65f001d00060058001015600b2018c031007e011c049403f805e2c92018c02f164a00bc0188b250ace2c5a018cb19162e15842b580c131ca006a017c031005e1d14026804e806300fc21880312ed61d6408f403f809a00fa027c0c1003e152c588403f98ee00be01f8771005e01260dd80ca805f00bc01f8771001203040078549165a260c5a2403d807a16da01fc0e3001d00de1b4809a806b198c0f18034801f2e5c03d8549018201ec36785430a9a2ec45bc950b08622e9401b804d006263945e883733056003c37497c2806f01ec2a18bb1007e15d401b403f96ca01ec2a18bb10a9a2de4a858ba50d9e2f44374833d001e5f0c45a975b305500c60c282e2802f201408f400d800200347ec8247000a016a006c05106a620248758169027a003436e82a106a620248758051000200142c880fb007e46e40b48f8d033241940c7815321565d7c25d81050f7e21e40298555237613dc84b804f01e6105422595f52362083c1108f8700b100360288353101243ac01f91b9000a00340cc906509760122006c05106a62024875803f237200141aa8199001a41940c7805f006212ec00b40538b26148c2a8405183d6461a025c37f0125010e066800a807f640401f85ad0002005453a403f8e26) (ReplayFast.packedGroup 3 0x3a00bc00906fe000c58540098022000c000800500120ef2008c0030022005c00e80190dd22cba00ec5910002001436894992f96235437488331236246458b98fb30d6105c07740198cd600043248003000a005c9d786cf1659005e003837f0061001e0038b0f002e03040008003000e2ca4a4c88d30e921924002849516aa00a450281d5039a52445b040178002000c0038b290da2001400b8a870a2a2da45ad86e9003d005e0008003000e2ca4a4c88d51066232c8ee8005002e2da400c837f31360524c354019800e2c3a00bc771161e00f42264003800e000c00e802116d2005c2ea8323003203043b88a872cb5))) (q (ReplayFast.packedGroup 2 0x1433580090182011c00698cb1d5a232c46a8b2f23ba20cc007802506fe1674c35400f8002019c008400d80060032004c003001a000402380090c920014c6588d31196222c8ee9713001e0046c388b16801f00240008649000a632c469888b2e2600c4003400980020014008800906fe005c3688e7b0dd2) (q (ReplayFast.packedGroup 1 0x6003800300a201140008005000e0144005805f007e005419f800900f201b2004c007002a032a003c009000e00bc5cd808b0025002600086490006) (ReplayFast.packedGroup 0 0x1c00d80090002001c00a806d030a1cb42c5805500dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37169 : (runProg 6 (evenMask 217) (s37169,get4 s37169 0) p37169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h46 h64 h78 h79 h86 h87 h96 h104 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37169 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,Z6971,(R u1 Z4 1)⟩,⟨Z952,Z4380,Z952,Z952⟩,⟨Z1816,(R (R Z5105 u86 86) u106 106),Z1816,Z1816⟩,⟨Z2669,(R Z5755 u106 106),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z164 68),Z3756,(R Z7237 u64 64),(R u68 Z164 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4576 u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2026 u104 104),(R (R Z5276 u87 87) u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2835 117),Z5970,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z387,(R (R Z4062 u15 15) u79 79),Z7502,Z387⟩,⟨Z1384,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1384,Z1384⟩,⟨Z2239,Z5411,Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z6309,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4184 u86 86),(R Z7696 u64 64),(R u78 Z633 78)⟩,⟨Z1564,(R (R Z5003 u15 15) u79 79),Z1564,Z1564⟩,⟨Z2441,Z5575,Z2441,Z2441⟩,⟨Z3318,(R Z6566 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7021 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z4475 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5144 u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u53 Z2732 53),(R Z5777 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3799,Z7332,(R u1 Z186 1)⟩,⟨Z1288,Z4636,Z1288,Z1288⟩,⟨(R u40 Z2055 40),(R Z5309 u87 87),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z2917 57),Z6050,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z456,(R (R Z4092 u15 15) u79 79),Z7567,Z456⟩,⟨Z1423,(R (R (R Z4933 u15 15) u79 79) u87 87),Z1423,Z1423⟩,⟨Z2295,Z5457,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6382,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4230 u87 87),Z7751,(R u78 Z699 78)⟩,⟨(R u32 Z1614 32),(R (R Z5023 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u46 Z2467 46),Z5673,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3373,Z6678,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3641,Z7087,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,Z4498,Z1079,Z1079⟩,⟨(R u40 Z1925 40),(R Z5182 u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u117 Z2751 117),Z5810,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3841,Z7425,(R Z253 u14 14)⟩,⟨Z1328,Z4674,Z1328,Z1328⟩,⟨(R u46 Z2154 46),(R Z5353 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2939 121),Z6129,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4118 u15 15) u79 79),(R Z7617 u64 64),(R Z544 u79 79)⟩,⟨Z1476,(R (R Z4954 u15 15) u79 79),Z1476,Z1476⟩,⟨(R u46 Z2353 46),Z5501,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3208 u110 110),Z6456,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4284,(R Z7802 u64 64),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5042 u15 15) u79 79),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5701,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,Z6803,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,Z7138,(R u4 Z147 4)⟩,⟨Z1151,Z4529,Z1151,Z1151⟩,⟨(R Z1975 u110 110),(R (R Z5248 u87 87) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2784 117),Z5843,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,(R Z7451 u116 116),(R u4 Z335 4)⟩,⟨Z1355,Z4718,Z1355,Z1355⟩,⟨Z2220,Z5384,Z2220,Z2220⟩,⟨(R u121 Z2979 121),Z6222,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4152 u86 86) u106 106),Z7655,(R u68 Z581 68)⟩,⟨(R u32 Z1511 32),(R (R Z4973 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2407,Z5540,Z2407,Z2407⟩,⟨Z3259,Z6502,Z3259,Z3259⟩⟩,⟨⟨Z894,Z4324,Z894,Z894⟩,⟨(R Z1764 u106 106),(R (R Z5066 u86 86) u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2609 u116 116),Z5726,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,Z6975,(R u1 Z9 1)⟩,⟨Z967,Z4397,Z967,Z967⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5114 u86 86),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2679,(R Z5760 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z168 68),Z3776,(R Z7247 u64 64),(R u68 Z168 68)⟩,⟨(R u57 Z1242 57),(R Z4585 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u40 Z2033 40),(R Z5286 u87 87),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2857 u87 87),Z5986,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u15 15) u79 79),(R Z7510 u116 116),(R u65 Z415 65)⟩,⟨Z1390,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1390,Z1390⟩,⟨Z2243,Z5420,Z2243,Z2243⟩,⟨(R u124 Z3085 124),Z6322,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z645,(R Z4190 u87 87),(R Z7730 u116 116),Z645⟩,⟨Z1592,(R (R Z5010 u15 15) u79 79),Z1592,Z1592⟩,⟨(R Z2450 u79 79),Z5654,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3331,Z6582,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R (R Z7036 u64 64) u116 116),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4480,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1885 53),(R (R Z5153 u86 86) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z5784 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3806,(R Z7361 u64 64),(R u65 Z206 65)⟩,⟨Z1305,Z4651,Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z5322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2922 57),Z6070,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4098 u15 15) u79 79),Z7578,(R Z466 u14 14)⟩,⟨(R u124 Z1435 124),(R (R Z4938 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2321,(R Z5472 u106 106),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6409,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4246 u87 87),(R Z7766 u116 116),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1623 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2487,Z5682,Z2487,Z2487⟩,⟨Z3380,Z6716,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,Z7109,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z4509,Z1093,Z1093⟩,⟨(R u46 Z1933 46),(R Z5192 u86 86),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2755 53),Z5819,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3868,Z7431,(R u78 Z269 78)⟩,⟨Z1335,Z4686,Z1335,Z1335⟩,⟨Z2194,Z5359,Z2194,Z2194⟩,⟨(R u121 Z2945 121),Z6150,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4126 u86 86),Z7640,(R u4 Z551 4)⟩,⟨Z1495,(R (R Z4959 u15 15) u79 79),Z1495,Z1495⟩,⟨(R u46 Z2360 46),Z5521,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3233 u64 64),Z6463,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4290,(R Z7831 u64 64),(R u65 Z854 65)⟩,⟨Z1729,(R (R Z5047 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2560,(R Z5708 u106 106),Z2560,Z2560⟩,⟨Z3430,Z6821,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,Z7190,(R u4 Z152 4)⟩,⟨(R u32 Z1184 32),Z4548,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u40 Z1981 40),(R (R Z5258 u87 87) u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u53 Z2807 53),Z5849,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3910,(R Z7459 u116 116),(R u4 Z345 4)⟩,⟨Z1367,Z4731,Z1367,Z1367⟩,⟨Z2224,Z5392,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6238,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4160 u86 86),(R Z7665 u116 116),(R u68 Z589 68)⟩,⟨(R u78 Z1532 78),(R (R Z4978 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2415,(R Z5547 u106 106),Z2415,Z2415⟩,⟨(R u124 Z3291 124),Z6533,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4332 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1787,(R Z5076 u86 86),Z1787,Z1787⟩,⟨Z2622,Z5731,Z2622,Z2622⟩,⟨Z3495,Z6910,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R Z6981 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4406,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z5131 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u60 60),(R Z5766 u106 106),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z172 68),Z3783,Z7254,(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),Z4596,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u40 Z2040 40),(R Z5294 u87 87),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6002,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7522,(R u65 Z424 65)⟩,⟨Z1394,(R (R (R Z4925 u15 15) u79 79) u87 87),Z1394,Z1394⟩,⟨(R Z2268 u60 60),Z5430,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3094 124),(R Z6346 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4210 u87 87),Z7736,(R u78 Z681 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2454,Z5662,Z2454,Z2454⟩,⟨Z3341,Z6610,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7068,(R u65 Z31 65)⟩,⟨(R Z1018 u116 116),Z4488,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u117 Z1905 117),(R Z5165 u86 86),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z5792,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3828,Z7400,(R u65 Z213 65)⟩,⟨Z1315,Z4657,Z1315,Z1315⟩,⟨(R u121 Z2125 121),(R Z5330 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2930 121),(R Z6094 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z493,(R (R Z4105 u15 15) u79 79),(R Z7587 u64 64),Z493⟩,⟨Z1464,(R (R Z4944 u15 15) u79 79),Z1464,Z1464⟩,⟨(R Z2342 u110 110),Z5481,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3158,Z6422,Z3158,Z3158⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4256,(R Z7775 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,(R (R Z5032 u15 15) u79 79),Z1659,Z1659⟩,⟨(R (R Z2502 u104 104) u110 110),Z5687,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3386,Z6734,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,Z7119,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R Z4514 u106 106),Z1099,Z1099⟩,⟨(R u46 (R u40 Z1939 40) 46),(R Z5204 u87 87),(R u46 (R u40 Z1939 40) 46),(R u46 (R u40 Z1939 40) 46)⟩,⟨(R u53 Z2759 53),Z5827,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3876,Z7435,(R Z303 u15 15)⟩,⟨Z1339,Z4694,Z1339,Z1339⟩,⟨Z2207,Z5369,Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z6182,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4134 u86 86),Z7644,(R u4 Z560 4)⟩,⟨Z1499,(R (R Z4964 u15 15) u79 79),Z1499,Z1499⟩,⟨(R u46 (R Z2371 u14 14) 46),Z5526,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3243,(R Z6486 u116 116),Z3243,Z3243⟩⟩,⟨⟨Z871,Z4296,Z871,Z871⟩,⟨Z1738,(R (R Z5053 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2580,(R Z5715 u106 106),Z2580,Z2580⟩,⟨Z3446,Z6839,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3733,(R Z7201 u64 64),(R u4 Z156 4)⟩,⟨(R u32 Z1193 32),(R Z4557 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1992,(R Z5266 u87 87),Z1992,Z1992⟩,⟨(R u53 Z2817 53),Z5862,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R (R Z4049 u15 15) u79 79) u86 86),Z7480,(R u40 (R u4 Z352 4) 40)⟩,⟨Z1372,(R (R (R Z4906 u15 15) u79 79) u86 86),Z1372,Z1372⟩,⟨Z2230,Z5398,Z2230,Z2230⟩,⟨(R u57 Z3015 57),Z6262,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z618,(R Z4165 u86 86),(R Z7672 u64 64),Z618⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z4994 u15 15) u79 79),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2428,Z5557,Z2428,Z2428⟩,⟨(R u124 Z3296 124),Z6541,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z917,Z4350,Z917,Z917⟩,⟨Z1792,(R Z5081 u86 86),Z1792,Z1792⟩,⟨Z2639,Z5736,Z2639,Z2639⟩,⟨Z3503,Z6936,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7002,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4470,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R Z5140 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z5770 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3793,(R Z7291 u64 64),(R u1 Z176 1)⟩,⟨(R u121 Z1277 121),Z4624,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u40 Z2047 40),(R Z5301 u87 87),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6026 u64 64),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4085 u15 15) u79 79),Z7534,(R u65 Z431 65)⟩,⟨(R u32 Z1400 32),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2278 124),Z5453,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3101 124),Z6361,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4218 u87 87),Z7743,(R u78 Z689 78)⟩,⟨(R u32 Z1608 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u40 Z2459 40),(R Z5667 u106 106),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3355,Z6634,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7080 u116 116),Z35⟩,⟨(R u53 Z1038 53),Z4492,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5173 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z5798,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,Z3835,Z7418,Z225⟩,⟨Z1320,Z4668,Z1320,Z1320⟩,⟨(R u46 Z2147 46),Z5336,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2934 121),Z6110,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z535,(R (R Z4114 u15 15) u79 79),Z7597,Z535⟩,⟨Z1472,(R (R Z4948 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2347,Z5489,Z2347,Z2347⟩,⟨Z3199,Z6450,Z3199,Z3199⟩⟩,⟨⟨Z811,Z4267,(R Z7790 u64 64),Z811⟩,⟨(R u65 Z1694 65),(R (R Z5037 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5692,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z6754,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7132,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z4522,Z1134,Z1134⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5218 u87 87),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2763 53),Z5837,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3881,(R Z7443 u64 64),(R Z329 u79 79)⟩,⟨Z1346,Z4706,Z1346,Z1346⟩,⟨Z2215,(R Z5380 u106 106),Z2215,Z2215⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6194,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4144 u86 86),(R Z7650 u116 116),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2402,Z5534,Z2402,Z2402⟩,⟨Z3247,(R Z6492 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z888,Z4310,Z888,Z888⟩,⟨(R Z1760 u106 106),(R (R Z5062 u86 86) u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2585,Z5721,Z2585,Z2585⟩,⟨Z3472,(R Z6855 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3749,Z7228,(R u68 Z160 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z4566 u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2020,(R (R Z5270 u87 87) u106 106),Z2020,Z2020⟩,⟨(R u53 Z2821 53),Z5954,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4054 u15 15) u79 79) u87 87),Z7490,(R u68 Z366 68)⟩,⟨Z1376,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1376,Z1376⟩,⟨Z2235,Z5404,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6294,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4174 u86 86),(R (R Z7687 u64 64) u116 116),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z4998 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2433,Z5565,Z2433,Z2433⟩,⟨Z3304,Z6557,Z3304,Z3304⟩⟩,⟨⟨Z941,Z4366,Z941,Z941⟩,⟨Z1808,(R Z5090 u86 86),Z1808,Z1808⟩,⟨(R Z2661 u116 116),Z5745,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3528,(R Z6958 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z6972,(R u1 Z5 1)⟩,⟨Z958,(R Z4381 u106 106),Z958,Z958⟩,⟨Z1817,(R Z5107 u86 86),Z1817,Z1817⟩,⟨Z2670,(R Z5756 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z165 68),Z3757,Z7238,(R u68 Z165 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z4582 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R Z2027 u104 104),(R Z5281 u87 87),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2843 117),Z5974,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4064 u15 15) u79 79),Z7503,(R u1 Z389 1)⟩,⟨Z1387,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1387,Z1387⟩,⟨Z2240,Z5414,Z2240,Z2240⟩,⟨(R u121 Z3040 121),Z6310,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4185 u86 86),Z7702,(R u78 Z634 78)⟩,⟨Z1566,(R (R Z5004 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2444,Z5576,Z2444,Z2444⟩,⟨Z3319,(R Z6567 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7028,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4476 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1871,(R (R Z5148 u86 86) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z5778 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3800,Z7333,(R u1 Z187 1)⟩,⟨Z1299,Z4644,Z1299,Z1299⟩,⟨(R u40 Z2056 40),(R Z5312 u87 87),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u57 Z2918 57),Z6054,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4094 u15 15) u79 79),Z7568,(R Z461 u14 14)⟩,⟨(R u124 Z1424 124),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2299 46),Z5462,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6394 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4234 u87 87),(R Z7753 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1617 32),(R (R Z5024 u15 15) u79 79),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u46 (R u40 Z2469 40) 46),Z5676,(R u46 (R u40 Z2469 40) 46),(R u46 (R u40 Z2469 40) 46)⟩,⟨Z3375,(R Z6682 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3642,(R Z7093 u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z4500,Z1087,Z1087⟩,⟨(R u46 (R u40 Z1926 40) 46),(R Z5186 u86 86),(R u46 (R u40 Z1926 40) 46),(R u46 (R u40 Z1926 40) 46)⟩,⟨(R u117 Z2752 117),Z5816,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,Z7426,(R Z254 u14 14)⟩,⟨Z1329,Z4677,Z1329,Z1329⟩,⟨(R u46 Z2155 46),Z5356,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u121 Z2942 121),Z6130,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4120 u15 15) u79 79),Z7633,(R Z545 u79 79)⟩,⟨Z1479,(R (R Z4955 u15 15) u79 79),Z1479,Z1479⟩,⟨(R u46 Z2354 46),Z5502,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3209 u110 110),Z6457,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u65 Z845 65),Z4285,(R (R Z7817 u64 64) u116 116),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5043 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5703,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z6805 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3721,Z7140,(R u4 Z148 4)⟩,⟨Z1153,Z4536,Z1153,Z1153⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5251 u87 87),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2785 117),Z5845,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R Z7452 u64 64),(R u4 Z339 4)⟩,⟨Z1358,Z4719,Z1358,Z1358⟩,⟨Z2221,Z5388,Z2221,Z2221⟩,⟨(R u121 Z2981 121),(R Z6226 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4153 u86 86),Z7657,(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),(R (R Z4974 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2409,(R Z5542 u106 106),Z2409,Z2409⟩,⟨Z3260,Z6522,Z3260,Z3260⟩⟩,⟨⟨Z899,Z4328,Z899,Z899⟩,⟨Z1765,(R (R Z5071 u86 86) u87 87),Z1765,Z1765⟩,⟨(R Z2610 u116 116),Z5727,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3489,(R Z6900 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z6977,(R u1 Z11 1)⟩,⟨(R Z968 u87 87),Z4398,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1827 4),(R Z5127 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,(R Z5761 u106 106),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z169 68),Z3778,Z7248,(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),(R Z4586 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u40 Z2036 40),(R Z5288 u87 87),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2859,Z5989,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4074 u15 15) u79 79),(R Z7511 u64 64),(R u65 Z418 65)⟩,⟨Z1391,(R (R (R Z4921 u15 15) u79 79) u87 87),Z1391,Z1391⟩,⟨Z2264,(R Z5421 u106 106),Z2264,Z2264⟩,⟨(R u124 Z3088 124),Z6330,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4194 u87 87),(R Z7731 u64 64),(R Z651 u79 79)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5011 u15 15) u79 79),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2451 u79 79),Z5655,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3335,(R Z6594 u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7038,(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4482,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1893,(R (R Z5155 u86 86) u106 106),Z1893,Z1893⟩,⟨(R u117 Z2739 117),(R Z5785 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,(R Z7369 u64 64),(R u65 Z207 65)⟩,⟨Z1310,Z4652,Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),Z6074,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4100 u15 15) u79 79),Z7579,(R u78 Z472 78)⟩,⟨(R u124 Z1436 124),(R (R Z4941 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2332,Z5474,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6410,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4250 u87 87),(R Z7767 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5029 u15 15) u79 79),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2490,Z5683,Z2490,Z2490⟩,⟨Z3382,Z6719,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7115,Z88⟩,⟨Z1095,Z4510,Z1095,Z1095⟩,⟨(R u46 (R u40 Z1935 40) 46),(R Z5196 u87 87),(R u46 (R u40 Z1935 40) 46),(R u46 (R u40 Z1935 40) 46)⟩,⟨(R u53 Z2756 53),Z5821,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3873,(R Z7432 u116 116),(R Z277 u86 86)⟩,⟨Z1336,Z4689,Z1336,Z1336⟩,⟨Z2196,Z5362,Z2196,Z2196⟩,⟨Z2946,(R Z6162 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z554 4),(R Z4130 u86 86),(R Z7641 u116 116),(R u4 Z554 4)⟩,⟨Z1496,(R (R Z4960 u15 15) u79 79),Z1496,Z1496⟩,⟨(R u46 Z2362 46),(R Z5522 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3234 u64 64),Z6466,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z859,Z4291,(R (R Z7832 u64 64) u116 116),Z859⟩,⟨Z1734,(R (R Z5049 u15 15) u79 79),Z1734,Z1734⟩,⟨Z2575,(R Z5709 u106 106),Z2575,Z2575⟩,⟨Z3441,Z6826,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,Z7191,(R u4 Z153 4)⟩,⟨Z1185,Z4552,Z1185,Z1185⟩,⟨(R u40 Z1982 40),(R Z5261 u87 87),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u53 Z2808 53),Z5852,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3914,(R Z7460 u64 64),(R u4 Z346 4)⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨Z2225,Z5393,Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6253,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4161 u86 86),(R Z7666 u64 64),(R u68 Z590 68)⟩,⟨Z1533,(R (R Z4991 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2418,(R Z5549 u106 106),Z2418,Z2418⟩,⟨Z3292,Z6534,Z3292,Z3292⟩⟩,⟨⟨Z914,Z4344,Z914,Z914⟩,⟨Z1788,(R Z5077 u86 86),Z1788,Z1788⟩,⟨Z2623,Z5732,Z2623,Z2623⟩,⟨Z3498,(R Z6916 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R Z6991 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z5133 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2721 53),(R Z5767 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3784,(R Z7256 u64 64),(R u68 Z173 68)⟩,⟨(R u121 Z1271 121),Z4600,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u40 Z2042 40),(R Z5296 u87 87),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2907 u116 116),Z6010,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7528,(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2273,Z5443,Z2273,Z2273⟩,⟨(R u124 Z3097 124),Z6350,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4212 u87 87),Z7738,(R u78 Z683 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z5015 u15 15) u79 79) u106 106),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u46 Z2455 46),(R Z5664 u106 106),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3351,Z6618,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7070,(R u65 Z32 65)⟩,⟨Z1023,Z4489,Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5168 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z5794,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3829,Z7401,(R u65 Z214 65)⟩,⟨Z1316,Z4658,Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z5331,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2931 121),(R Z6098 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4106 u15 15) u79 79),Z7588,(R Z514 u15 15)⟩,⟨Z1469,(R (R Z4945 u15 15) u79 79),Z1469,Z1469⟩,⟨(R Z2344 u110 110),Z5486,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u46 Z3177 46),Z6430,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u78 Z797 78),Z4258,Z7779,(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),(R (R Z5034 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u110 110),Z5688,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3390,Z6736,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7126 u116 116),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z4516 u106 106),Z1100,Z1100⟩,⟨(R u46 Z1942 46),(R Z5206 u87 87),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2760 53),Z5830,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z304,Z3877,Z7439,Z304⟩,⟨Z1340,Z4702,Z1340,Z1340⟩,⟨Z2210,Z5371,Z2210,Z2210⟩,⟨(R u57 Z2954 57),Z6186,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4136 u86 86),Z7645,(R u4 Z561 4)⟩,⟨Z1500,(R (R Z4965 u15 15) u79 79),Z1500,Z1500⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5528,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3244,(R Z6489 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z875,Z4298,Z875,Z875⟩,⟨Z1741,(R (R Z5056 u15 15) u79 79),Z1741,Z1741⟩,⟨Z2581,(R Z5716 u106 106),Z2581,Z2581⟩,⟨Z3469,Z6843,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3735,Z7217,(R u4 Z157 4)⟩,⟨(R u32 Z1196 32),(R Z4560 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1995,(R Z5267 u87 87),Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z5868,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R (R Z4050 u15 15) u79 79) u86 86),(R Z7482 u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1373,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1373,Z1373⟩,⟨Z2232,Z5399,Z2232,Z2232⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6266,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z619,(R Z4166 u86 86),Z7679,Z619⟩,⟨Z1553,(R (R Z4995 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2429,Z5559,Z2429,Z2429⟩,⟨Z3298,Z6542,Z3298,Z3298⟩⟩,⟨⟨Z935,Z4354,Z935,Z935⟩,⟨Z1796,(R Z5084 u86 86),Z1796,Z1796⟩,⟨Z2658,Z5737,Z2658,Z2658⟩,⟨Z3505,Z6941,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,Z7006,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4472,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),(R Z5141 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),(R Z5772 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3794,(R (R Z7292 u64 64) u116 116),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),Z4625,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2050 40),(R Z5302 u87 87),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6030,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z436,(R (R Z4087 u15 15) u79 79),(R Z7538 u64 64),Z436⟩,⟨(R u32 Z1405 32),(R (R (R Z4930 u15 15) u79 79) u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2285 124),(R Z5454 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6362,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4221 u87 87),Z7745,(R u78 Z690 78)⟩,⟨(R u32 Z1609 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2461,(R Z5668 u106 106),Z2461,Z2461⟩,⟨Z3357,Z6642,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3635,(R Z7081 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4494,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5174 u86 86),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z5800,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z3837,(R Z7422 u64 64),Z228⟩,⟨Z1322,Z4669,Z1322,Z1322⟩,⟨(R u46 Z2149 46),Z5338,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2936 121),Z6114,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4115 u15 15) u79 79),Z7600,(R Z540 u79 79)⟩,⟨Z1473,(R (R Z4950 u15 15) u79 79),Z1473,Z1473⟩,⟨(R u46 Z2349 46),Z5490,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3205 u110 110),Z6453,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),Z4268,(R Z7795 u64 64),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5038 u15 15) u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5693,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,Z6781,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R Z7135 u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z4524,Z1135,Z1135⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5223 u87 87),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2780 117),Z5839,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3882,Z7444,(R (R Z332 u79 79) u87 87)⟩,⟨Z1347,Z4708,Z1347,Z1347⟩,⟨Z2216,(R Z5381 u106 106),Z2216,Z2216⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6202,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4148 u86 86),(R Z7651 u64 64),(R u68 Z574 68)⟩,⟨Z1505,(R (R Z4970 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2403,Z5535,Z2403,Z2403⟩,⟨Z3256,Z6493,Z3256,Z3256⟩⟩,⟨⟨Z889,Z4312,Z889,Z889⟩,⟨Z1761,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1761,Z1761⟩,⟨Z2605,Z5723,Z2605,Z2605⟩,⟨Z3475,(R Z6862 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3750,Z7229,(R u68 Z161 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z4567 u106 106),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2021,(R (R Z5271 u87 87) u106 106),Z2021,Z2021⟩,⟨(R u53 Z2822 53),Z5958,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4056 u15 15) u79 79) u87 87),Z7492,(R u68 Z371 68)⟩,⟨Z1377,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1377,Z1377⟩,⟨Z2236,Z5406,Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z6298,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4175 u86 86),Z7688,(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R (R Z5000 u15 15) u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2435,Z5568,Z2435,Z2435⟩,⟨(R u124 Z3307 124),(R Z6561 u116 116),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z942,Z4368,Z942,Z942⟩,⟨Z1813,(R Z5095 u86 86),Z1813,Z1813⟩,⟨(R Z2663 u116 116),Z5749,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3530,Z6961,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z6973,(R u1 Z7 1)⟩,⟨(R Z964 u87 87),(R Z4382 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1818,(R Z5108 u86 86),Z1818,Z1818⟩,⟨Z2672,(R Z5757 u106 106),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z166 68),Z3763,Z7243,(R u68 Z166 68)⟩,⟨Z1235,(R Z4583 u106 106),Z1235,Z1235⟩,⟨(R Z2028 u104 104),(R Z5283 u87 87),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2844 117),Z5978,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4065 u15 15) u79 79),Z7504,(R u1 Z392 1)⟩,⟨Z1388,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1388,Z1388⟩,⟨Z2241,Z5417,Z2241,Z2241⟩,⟨(R u121 Z3041 121),Z6314,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4186 u86 86),(R Z7703 u116 116),(R u78 Z635 78)⟩,⟨Z1568,(R (R Z5005 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2448,Z5583,Z2448,Z2448⟩,⟨Z3321,(R Z6568 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7030 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4477,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1874 53),(R (R Z5149 u86 86) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z5781 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z188 1),Z3801,Z7334,(R u1 Z188 1)⟩,⟨Z1300,Z4645,Z1300,Z1300⟩,⟨Z2083,Z5316,Z2083,Z2083⟩,⟨(R u57 Z2920 57),Z6061,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4095 u15 15) u79 79),(R Z7576 u116 116),(R Z462 u14 14)⟩,⟨(R u124 Z1429 124),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2302 46),(R Z5464 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4238 u87 87),Z7760,(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1618 32),(R (R Z5025 u15 15) u79 79),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u40 Z2472 40),Z5680,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3376,(R Z6702 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3644,Z7107,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4506,Z1088,Z1088⟩,⟨(R u40 Z1928 40),(R Z5188 u86 86),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2753,Z5817,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z256 78),Z3861,Z7427,(R u78 Z256 78)⟩,⟨Z1330,Z4678,Z1330,Z1330⟩,⟨Z2160,Z5357,Z2160,Z2160⟩,⟨(R u121 Z2943 121),Z6134,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z546,(R (R Z4122 u86 86) u87 87),Z7634,Z546⟩,⟨Z1485,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1485,Z1485⟩,⟨(R u46 Z2356 46),Z5505,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3211,Z6458,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4286,Z7824,(R u65 Z849 65)⟩,⟨Z1720,(R (R Z5045 u15 15) u79 79),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5704,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3425,Z6819,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3722,(R Z7144 u64 64),(R u4 Z149 4)⟩,⟨Z1154,Z4538,Z1154,Z1154⟩,⟨Z1977,(R Z5254 u87 87),Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z5846,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3898 u15 15) u79 79),Z7456,(R u4 Z340 4)⟩,⟨Z1359,Z4720,Z1359,Z1359⟩,⟨Z2222,Z5389,Z2222,Z2222⟩,⟨Z2999,(R Z6230 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),(R Z4156 u86 86),(R Z7658 u116 116),(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),(R (R Z4975 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2412,(R Z5543 u106 106),Z2412,Z2412⟩,⟨Z3261,(R Z6526 u116 116),Z3261,Z3261⟩⟩,⟨⟨Z905,(R Z4329 u106 106),Z905,Z905⟩,⟨Z1776,(R (R Z5072 u86 86) u87 87),Z1776,Z1776⟩,⟨Z2611,Z5728,Z2611,Z2611⟩,⟨Z3491,Z6904,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,Z6979,(R u1 Z12 1)⟩,⟨(R Z969 u87 87),Z4402,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1828 4),(R (R Z5128 u86 86) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2690 u60 60),(R Z5763 u106 106),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z170 68),Z3780,Z7250,(R u68 Z170 68)⟩,⟨(R u121 Z1265 121),(R Z4588 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u40 Z2038 40),(R Z5290 u87 87),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u40 Z2878 40),Z5994,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4076 u15 15) u79 79),Z7513,(R u65 Z421 65)⟩,⟨Z1392,(R (R (R Z4922 u15 15) u79 79) u87 87),Z1392,Z1392⟩,⟨(R Z2266 u60 60),Z5424,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3090 124),Z6338,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4198 u87 87),Z7733,(R u78 Z679 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2452 u79 79),Z5656,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3337,(R Z6600 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7042,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4486,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R (R Z5156 u86 86) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z5788 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,(R (R Z7397 u64 64) u116 116),(R u65 Z208 65)⟩,⟨Z1313,Z4655,Z1313,Z1313⟩,⟨(R u121 Z2121 121),Z5328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2928 57),Z6082,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4101 u15 15) u79 79),Z7580,(R u78 Z478 78)⟩,⟨(R Z1441 u96 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,Z5476,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6414,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,(R Z4252 u87 87),(R (R Z7768 u64 64) u116 116),Z758⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5030 u15 15) u79 79),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2499,Z5685,Z2499,Z2499⟩,⟨Z3384,(R Z6730 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3651,(R Z7117 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,Z4511,Z1097,Z1097⟩,⟨(R u40 Z1936 40),(R (R Z5198 u87 87) u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u53 Z2757 53),Z5822,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z3874,(R Z7433 u64 64),Z281⟩,⟨Z1337,Z4690,Z1337,Z1337⟩,⟨Z2198,Z5365,Z2198,Z2198⟩,⟨(R u57 Z2951 57),Z6174,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4132 u86 86),(R Z7642 u64 64),(R u4 Z555 4)⟩,⟨Z1497,(R (R Z4961 u15 15) u79 79),Z1497,Z1497⟩,⟨(R u46 Z2365 46),Z5524,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3235 u64 64),Z6474,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z864,Z4292,(R (R Z7848 u64 64) u116 116),Z864⟩,⟨Z1735,(R (R Z5050 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2576,(R Z5712 u106 106),Z2576,Z2576⟩,⟨Z3443,(R Z6827 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,Z7197,(R u4 Z154 4)⟩,⟨Z1186,(R Z4553 u106 106),Z1186,Z1186⟩,⟨(R u40 Z1984 40),(R Z5263 u87 87),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u53 Z2809 53),Z5856,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z3934 u106 106),(R Z7466 u116 116),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1369,(R (R (R (R Z4904 u15 15) u79 79) u86 86) u87 87),Z1369,Z1369⟩,⟨Z2226,Z5395,Z2226,Z2226⟩,⟨(R u57 Z3013 57),Z6254,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4162 u86 86),Z7670,(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2423 u15 15),(R Z5550 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3293,Z6537,Z3293,Z3293⟩⟩,⟨⟨(R Z915 u86 86),Z4345,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1789,(R (R Z5078 u86 86) u106 106),Z1789,Z1789⟩,⟨Z2634,Z5733,Z2634,Z2634⟩,⟨Z3500,(R Z6931 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,Z6992,(R u1 Z16 1)⟩,⟨(R u4 Z978 4),Z4416,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5134 u86 86),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2722 53),(R Z5768 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3787,Z7260,(R u68 Z174 68)⟩,⟨(R u121 Z1274 121),Z4605,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u40 Z2044 40),(R Z5297 u87 87),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R (R Z2908 u104 104) u116 116),Z6018,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4083 u15 15) u79 79) u106 106),(R Z7529 u116 116),(R u65 Z428 65)⟩,⟨Z1396,(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),Z1396,Z1396⟩,⟨(R u124 Z2274 124),Z5449,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6354,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4213 u87 87) u106 106),(R Z7739 u116 116),(R u78 Z684 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R (R Z5016 u15 15) u79 79) u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u46 (R u40 Z2456 40) 46),(R Z5665 u106 106),(R u46 (R u40 Z2456 40) 46),(R u46 (R u40 Z2456 40) 46)⟩,⟨Z3352,(R Z6622 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7071,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z4490,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R Z5170 u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),Z5795,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3830,(R Z7410 u64 64),(R u65 Z218 65)⟩,⟨Z1317,Z4659,Z1317,Z1317⟩,⟨(R u121 Z2128 121),Z5332,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2932 121),(R Z6100 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4108 u15 15) u79 79),(R Z7595 u116 116),(R Z515 u15 15)⟩,⟨Z1470,(R (R Z4946 u15 15) u79 79),Z1470,Z1470⟩,⟨(R Z2345 u110 110),Z5487,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u46 Z3178 46),(R Z6442 u116 116),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u78 Z799 78),Z4265,(R Z7781 u64 64),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),(R (R Z5035 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5689,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3412,Z6740,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7128,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z4517,Z1101,Z1101⟩,⟨Z1957,(R Z5207 u87 87),Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z5833,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3879,Z7441,(R Z306 u15 15)⟩,⟨Z1341,Z4703,Z1341,Z1341⟩,⟨Z2212,(R Z5373 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2955 57),Z6190,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4141 u86 86),Z7647,(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),(R (R Z4967 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 (R Z2374 u14 14) 46),Z5531,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨Z3245,(R Z6490 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z882,Z4306,Z882,Z882⟩,⟨Z1744,(R (R Z5057 u86 86) u87 87),Z1744,Z1744⟩,⟨Z2582,Z5717,Z2582,Z2582⟩,⟨Z3470,Z6845,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,Z7220,(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),(R Z4564 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2014,(R (R Z5268 u87 87) u106 106),Z2014,Z2014⟩,⟨(R u53 Z2819 53),Z5871,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4052 u15 15) u79 79) u86 86),(R Z7486 u116 116),(R u68 Z361 68)⟩,⟨Z1374,(R (R (R Z4909 u15 15) u79 79) u86 86),Z1374,Z1374⟩,⟨Z2233,Z5401,Z2233,Z2233⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6274,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4170 u86 86),(R Z7681 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R (R Z4996 u15 15) u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2430,Z5562,Z2430,Z2430⟩,⟨(R u124 Z3301 124),Z6549,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z938,Z4356,Z938,Z938⟩,⟨Z1802,(R Z5086 u86 86),Z1802,Z1802⟩,⟨Z2659,Z5741,Z2659,Z2659⟩,⟨Z3506,(R Z6944 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,(R Z7008 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z4473 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),(R Z5142 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R Z5773 u106 106),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3795,Z7295,(R u1 Z181 1)⟩,⟨(R u121 Z1280 121),Z4633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2052 40),(R Z5305 u87 87),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2914 57),Z6042,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R (R Z4088 u15 15) u79 79),(R Z7545 u64 64),Z440⟩,⟨(R u32 Z1406 32),(R (R (R Z4931 u15 15) u79 79) u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2287 124),Z5455,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6370,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4222 u87 87),(R Z7747 u64 64),(R u78 Z692 78)⟩,⟨(R u32 Z1611 32),(R (R Z5021 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u40 Z2463 40),(R Z5670 u106 106),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3359,(R Z6646 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3637,Z7083,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4496,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),(R Z5176 u86 86),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z5801,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3839,Z7423,(R Z249 u14 14)⟩,⟨Z1325,Z4670,Z1325,Z1325⟩,⟨Z2151,Z5339,Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6122,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4116 u15 15) u79 79),(R Z7604 u64 64),(R Z541 u79 79)⟩,⟨Z1474,(R (R Z4951 u15 15) u79 79),Z1474,Z1474⟩,⟨(R u46 Z2350 46),Z5493,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3206,Z6454,Z3206,Z3206⟩⟩,⟨⟨Z833,Z4272,(R (R Z7796 u64 64) u116 116),Z833⟩,⟨(R u65 Z1700 65),(R (R Z5040 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5694,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,Z6794,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3713,(R Z7136 u64 64),(R u4 Z145 4)⟩,⟨Z1137,Z4526,Z1137,Z1137⟩,⟨(R Z1973 u104 104),(R Z5234 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2781 117),Z5841,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3883,Z7448,(R (R Z333 u79 79) u87 87)⟩,⟨Z1348,Z4714,Z1348,Z1348⟩,⟨Z2217,Z5382,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6206,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4149 u86 86) u106 106),Z7652,(R u68 Z577 68)⟩,⟨Z1507,(R (R Z4971 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2404,Z5536,Z2404,Z2404⟩,⟨Z3257,Z6494,Z3257,Z3257⟩⟩,⟨⟨Z890,Z4314,Z890,Z890⟩,⟨(R Z1762 u106 106),(R (R Z5064 u86 86) u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2607 u116 116),Z5724,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3477,(R (R Z6883 u64 64) u116 116),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3753,Z7230,(R u68 Z162 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z4573 u106 106),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z2024 u104 104),(R (R Z5273 u87 87) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u117 Z2833 117),Z5962,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4057 u15 15) u79 79),(R Z7500 u64 64),(R u68 Z372 68)⟩,⟨Z1378,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1378,Z1378⟩,⟨Z2237,Z5407,Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z6302,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4176 u86 86),Z7694,(R u78 Z631 78)⟩,⟨(R u32 Z1560 32),(R (R Z5001 u15 15) u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2438,Z5570,Z2438,Z2438⟩,⟨(R Z3314 u96 96),(R Z6562 u116 116),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z945,Z4374,Z945,Z945⟩,⟨Z1814,(R Z5101 u86 86),Z1814,Z1814⟩,⟨Z2665,(R Z5753 u106 106),Z2665,Z2665⟩,⟨Z3531,Z6964,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,Z6974,(R u1 Z8 1)⟩,⟨(R Z966 u87 87),Z4393,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1822 4),(R Z5113 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,(R Z5759 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z167 68),Z3775,(R Z7246 u116 116),(R u68 Z167 68)⟩,⟨(R u57 Z1239 57),(R Z4584 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u40 Z2032 40),(R Z5285 u87 87),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u117 Z2846 117),Z5982,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4066 u15 15) u79 79),Z7509,(R u1 Z398 1)⟩,⟨Z1389,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1389,Z1389⟩,⟨Z2242,Z5419,Z2242,Z2242⟩,⟨(R u124 Z3084 124),Z6318,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z644,(R Z4188 u86 86),(R Z7704 u64 64),Z644⟩,⟨Z1571,(R (R Z5008 u15 15) u79 79),Z1571,Z1571⟩,⟨(R Z2449 u79 79),Z5586,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3323,Z6570,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7035 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4478,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1879 53),(R (R Z5150 u86 86) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z5782 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3803,(R Z7342 u64 64),(R u65 Z202 65)⟩,⟨Z1302,Z4647,Z1302,Z1302⟩,⟨(R u57 Z2086 57),(R Z5317 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2921 57),Z6066,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,(R (R Z4096 u15 15) u79 79),(R Z7577 u64 64),Z464⟩,⟨(R u124 Z1430 124),(R (R Z4937 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2304 46),(R Z5471 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6406,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4240 u87 87),(R Z7762 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1620 32),(R (R Z5027 u15 15) u79 79),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2486,Z5681,Z2486,Z2486⟩,⟨Z3378,(R (R Z6710 u64 64) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3645,Z7108,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z4508,Z1090,Z1090⟩,⟨Z1931,(R Z5189 u86 86),Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z5818,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3866,Z7429,(R u78 Z263 78)⟩,⟨Z1331,Z4680,Z1331,Z1331⟩,⟨Z2189,Z5358,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6138,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4124 u86 86) u87 87),Z7635,(R u4 Z548 4)⟩,⟨Z1487,(R (R Z4958 u15 15) u79 79),Z1487,Z1487⟩,⟨(R u46 Z2359 46),Z5508,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3232 u64 64),Z6462,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4289,(R Z7825 u116 116),(R u65 Z851 65)⟩,⟨Z1726,(R (R Z5046 u15 15) u79 79),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5707,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3427,Z6820,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3725,(R (R Z7172 u64 64) u116 116),(R u4 Z150 4)⟩,⟨Z1182,Z4540,Z1182,Z1182⟩,⟨(R u40 Z1979 40),(R Z5257 u87 87),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨Z2806,Z5848,Z2806,Z2806⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z3902 u86 86),Z7458,(R u40 (R u4 Z341 4) 40)⟩,⟨Z1363,Z4730,Z1363,Z1363⟩,⟨Z2223,Z5390,Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6234,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4157 u86 86),(R Z7659 u64 64),(R u68 Z587 68)⟩,⟨Z1518,(R (R Z4977 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2413,(R Z5544 u106 106),Z2413,Z2413⟩,⟨Z3263,(R Z6530 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z911 u86 86),(R Z4330 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1782,(R Z5074 u86 86),Z1782,Z1782⟩,⟨Z2613,Z5730,Z2613,Z2613⟩,⟨Z3493,Z6905,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3568,(R Z6980 u116 116),(R u1 Z13 1)⟩,⟨Z970,Z4405,Z970,Z970⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5130 u86 86),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R Z2691 u60 60),(R Z5764 u106 106),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z171 68),Z3782,Z7252,(R u68 Z171 68)⟩,⟨(R u121 Z1268 121),Z4589,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u40 Z2039 40),(R Z5291 u87 87),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2881 u64 64),Z5998,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4080 u15 15) u79 79),(R Z7520 u116 116),(R u65 Z422 65)⟩,⟨Z1393,(R (R (R Z4923 u15 15) u79 79) u87 87),Z1393,Z1393⟩,⟨(R Z2267 u60 60),Z5427,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3091 124),(R Z6342 u116 116),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4206 u87 87),Z7734,(R u78 Z680 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2453 u79 79),Z5661,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3339,Z6602,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7056,(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z4487,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z5161 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z5789,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7399,(R u65 Z212 65)⟩,⟨Z1314,Z4656,Z1314,Z1314⟩,⟨(R u121 Z2123 121),Z5329,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6090,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4104 u15 15) u79 79),(R Z7586 u116 116),(R Z490 u106 106)⟩,⟨Z1447,(R (R Z4943 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2339,Z5479,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6418,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4254,Z7771,(R u32 Z777 32)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5031 u15 15) u79 79),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2501 u104 104) u110 110),Z5686,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3385,Z6733,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3663,Z7118,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R Z4513 u106 106),Z1098,Z1098⟩,⟨(R u40 Z1937 40),(R Z5199 u87 87),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2758 53),Z5824,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3875,Z7434,(R Z302 u15 15)⟩,⟨Z1338,Z4692,Z1338,Z1338⟩,⟨Z2200,Z5366,Z2200,Z2200⟩,⟨(R u57 Z2952 57),Z6178,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4133 u86 86),Z7643,(R u4 Z557 4)⟩,⟨Z1498,(R (R Z4962 u15 15) u79 79),Z1498,Z1498⟩,⟨(R u46 (R Z2370 u14 14) 46),Z5525,(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3237,Z6482,Z3237,Z3237⟩⟩,⟨⟨Z869,Z4294,(R (R Z7852 u64 64) u116 116),Z869⟩,⟨Z1736,(R (R Z5052 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2577,(R Z5713 u106 106),Z2577,Z2577⟩,⟨Z3445,(R Z6828 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,(R Z7200 u116 116),(R u4 Z155 4)⟩,⟨(R u32 Z1191 32),(R Z4556 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u40 Z1986 40),(R Z5264 u87 87),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u53 Z2810 53),Z5859,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3958,(R Z7472 u116 116),(R u4 Z351 4)⟩,⟨Z1370,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1370,Z1370⟩,⟨Z2228,Z5396,Z2228,Z2228⟩,⟨(R u57 Z3014 57),Z6258,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,(R Z4164 u86 86),(R Z7671 u116 116),Z599⟩,⟨(R u78 Z1545 78),(R (R Z4993 u15 15) u79 79),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2425 u15 15),Z5552,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u124 Z3295 124),Z6538,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z916 u86 86),Z4346,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1790,(R Z5080 u86 86),Z1790,Z1790⟩,⟨Z2635,Z5734,Z2635,Z2635⟩,⟨Z3501,Z6934,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,(R Z7000 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z4418,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5137 u86 86),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 Z2723 53),(R Z5769 u106 106),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z175,Z3789,(R Z7264 u64 64),Z175⟩,⟨(R u121 Z1276 121),Z4608,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u40 Z2045 40),(R Z5299 u87 87),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2909 u104 104),(R Z6022 u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R Z7530 u64 64),(R u65 Z430 65)⟩,⟨(R u32 Z1399 32),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2276 124),Z5450,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6358,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4214 u87 87) u106 106),(R Z7740 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1607 32),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u46 Z2458 46),(R Z5666 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3353,(R Z6626 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7072,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),Z4491,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),(R Z5171 u86 86),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z5796,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z7411,(R u65 Z219 65)⟩,⟨Z1319,Z4660,Z1319,Z1319⟩,⟨(R Z2131 u106 106),Z5333,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2933 121),Z6106,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z517,(R (R Z4113 u15 15) u79 79),(R Z7596 u64 64),Z517⟩,⟨Z1471,(R (R Z4947 u15 15) u79 79),Z1471,Z1471⟩,⟨(R Z2346 u110 110),Z5488,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3180 u64 64),(R Z6446 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4266,Z7788,(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R (R Z5036 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u104 104) u110 110),Z5691,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3413,Z6752,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7129,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1102,Z4520,Z1102,Z1102⟩,⟨Z1969,(R Z5214 u87 87),Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z5834,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3880,(R Z7442 u116 116),(R (R Z328 u79 79) u87 87)⟩,⟨Z1343,Z4704,Z1343,Z1343⟩,⟨Z2213,(R Z5378 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2956 57),Z6193,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4142 u86 86),Z7649,(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),(R (R Z4968 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2401,(R Z5532 u106 106),Z2401,Z2401⟩,⟨Z3246,(R Z6491 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z885,Z4308,Z885,Z885⟩,⟨Z1750,(R (R Z5061 u86 86) u87 87),Z1750,Z1750⟩,⟨Z2583,Z5718,Z2583,Z2583⟩,⟨Z3471,(R Z6847 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3743,Z7227,(R u68 Z159 68)⟩,⟨Z1205,(R Z4565 u106 106),Z1205,Z1205⟩,⟨Z2016,(R (R Z5269 u87 87) u106 106),Z2016,Z2016⟩,⟨(R u53 Z2820 53),Z5914,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4053 u15 15) u79 79) u87 87),(R (R Z7488 u64 64) u116 116),(R u68 Z365 68)⟩,⟨Z1375,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1375,Z1375⟩,⟨Z2234,Z5402,Z2234,Z2234⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6286 u116 116),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4173 u86 86),(R Z7686 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),(R (R Z4997 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2432,Z5564,Z2432,Z2432⟩,⟨(R u124 Z3302 124),Z6550,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z940,Z4362,Z940,Z940⟩,⟨Z1803,(R Z5087 u86 86),Z1803,Z1803⟩,⟨(R Z2660 u116 116),Z5742,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3527,(R Z6945 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7015 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4474 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),(R Z5143 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z5775 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3797,(R Z7305 u116 116),(R u1 Z182 1)⟩,⟨Z1282,Z4634,Z1282,Z1282⟩,⟨(R u40 Z2053 40),(R Z5308 u87 87),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2916 57),Z6046,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z450,(R (R Z4090 u15 15) u79 79),(R Z7551 u64 64),Z450⟩,⟨(R Z1418 u60 60),(R (R (R Z4932 u15 15) u79 79) u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2290 u106 106),Z5456,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6374,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4229 u87 87),Z7749,(R u78 Z695 78)⟩,⟨(R u32 Z1612 32),(R (R Z5022 u15 15) u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u46 (R u40 Z2465 40) 46),(R Z5671 u106 106),(R u46 (R u40 Z2465 40) 46),(R u46 (R u40 Z2465 40) 46)⟩,⟨Z3372,(R Z6650 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3639,Z7086,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4497,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1924,(R Z5177 u86 86),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z5809,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3840,Z7424,(R Z250 u14 14)⟩,⟨Z1326,Z4672,Z1326,Z1326⟩,⟨(R u46 Z2153 46),Z5352,(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u121 Z2938 121),Z6126,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z543,(R (R Z4117 u15 15) u79 79),(R Z7611 u64 64),Z543⟩,⟨Z1475,(R (R Z4952 u15 15) u79 79),Z1475,Z1475⟩,⟨(R u46 Z2351 46),Z5498,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3207 u110 110),Z6455,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4273 u106 106),(R Z7801 u116 116),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5041 u15 15) u79 79),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5697,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3420,Z6797,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,Z7137,(R u4 Z146 4)⟩,⟨Z1146,Z4528,Z1146,Z1146⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5247 u87 87),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2782 117),Z5842,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z334,Z3884,Z7450,Z334⟩,⟨Z1349,Z4717,Z1349,Z1349⟩,⟨Z2219,Z5383,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z6214,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4150 u86 86) u106 106),Z7653,(R u68 Z580 68)⟩,⟨Z1509,(R (R Z4972 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2406,Z5538,Z2406,Z2406⟩,⟨Z3258,Z6498,Z3258,Z3258⟩⟩,⟨⟨Z892,Z4322,Z892,Z892⟩,⟨(R Z1763 u106 106),(R (R Z5065 u86 86) u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2608 u116 116),Z5725,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3481,Z6889,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3754,Z7231,(R u68 Z163 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R Z4574 u106 106),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨(R Z2025 u104 104),(R (R Z5275 u87 87) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2834 117),Z5966,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4058 u15 15) u79 79),Z7501,(R u68 Z377 68)⟩,⟨Z1381,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1381,Z1381⟩,⟨Z2238,Z5410,Z2238,Z2238⟩,⟨(R u121 Z3038 121),Z6306,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4182 u86 86),(R Z7695 u116 116),(R u78 Z632 78)⟩,⟨(R u32 Z1562 32),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2439,Z5571,Z2439,Z2439⟩,⟨Z3317,(R Z6565 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z947,Z4376,Z947,Z947⟩,⟨Z1815,(R Z5103 u86 86),Z1815,Z1815⟩,⟨Z2667,(R Z5754 u106 106),Z2667,Z2667⟩,⟨Z3534,(R Z6970 u64 64),Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37169 ok37169)
