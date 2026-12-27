import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506545) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 1026932875830526028) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 9298239979323086733370) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488242360368) (lf 140752723837016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5033385995) (lf 113258757996596) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 1035930175722176558) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348809) (lf 1035947767908483156) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001689) (lf 8560009907512451268628) (lf 17249001689) (lf 17249001689))) (node (node (lf 10182981044251920580612) (lf 1035940071326973957) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 112155823800372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556769312) (lf 1022425976460066828) (lf 193520556769312) (lf 193520556769312)) (node (lf 3416479) (lf 747685504442744864) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 1135032458745249797) (lf 10805747853) (lf 10805747853)) (node (lf 127008023060679) (lf 1008906378532257846) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 1022425978070679588) (lf 893003) (lf 893003)) (node (lf 3227975) (lf 855785089639366712) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 131951999451220) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192777) (lf 1080976068271833164) (lf 62128917192777) (lf 62128917192777)) (node (lf 958547) (lf 1153030365653811212) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 138546787024903) (lf 13758505101) (lf 13758505101)) (node (lf 29140480991253) (lf 1135020364117164078) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 8412697199984778100822) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913395896) (lf 8560145015501272629268) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1253401) (lf 1080977169192976462) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 1135020364117164084) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779)) (node (lf 3211535) (lf 140748226428960) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282383) (lf 10603626542) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028805) (lf 9298239977124063477814) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 140752723427366) (lf 1958091) (lf 1958091)) (node (lf 3342673) (lf 990900782423916606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1613957) (lf 10604306516) (lf 1613957) (lf 1613957)) (node (lf 1400995) (lf 1135030262003892320) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 9371954907919625748556) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 7305658328797149446158) (lf 2056371) (lf 2056371))) (node (node (lf 3288473615) (lf 1144014369970962486) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957927) (lf 1080987063388209198) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 9298185953719744233562) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 1153025968278323222) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416393365) (lf 131950455947348) (lf 12416393365) (lf 12416393365)) (node (lf 401441) (lf 1135026961187029044) (lf 401441) (lf 401441)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195163) (lf 1153018272770555942) (lf 3195163) (lf 3195163))) (node (node (lf 1297089471455625232) (lf 10603888692) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107521035) (lf 8486430117691059191866) (lf 6107521035) (lf 6107521035)) (node (lf 16175177933) (lf 124809335210040) (lf 16175177933) (lf 16175177933)) (node (lf 3473755) (lf 1044943972181082182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 113258757996590) (lf 1646727) (lf 1646727)) (node (lf 129754184581260) (lf 119852807651374) (lf 129754184581260) (lf 129754184581260)) (node (lf 12618104419007622332438) (lf 8855419053356566134862) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 140752253468686) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1135009369000722439) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 1026920777309929524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114554575) (lf 9372026978707803340900) (lf 17114554575) (lf 17114554575)) (node (lf 17114718399) (lf 792718202181648410) (lf 17114718399) (lf 17114718399))) (node (node (lf 12550627475) (lf 1035947767908483077) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 8043618185729653817398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960214593576) (lf 1022408385615937568) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3522863) (lf 1153022671488221232) (lf 3522863) (lf 3522863))) (node (node (lf 1351717) (lf 1135007172259708982) (lf 1351717) (lf 1351717)) (node (lf 12248998395249496195084) (lf 8265123232001670463546) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735119) (lf 140752723673156) (lf 8523735119) (lf 8523735119)) (lf 3424615)))) (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 1035927981128999046) (lf 1144026466142371916) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071970524325265550) (lf 7896134317226884448332) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419363505) (lf 17181925596) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11476787339) (lf 117656804573236) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 927853678659469358) (lf 3959857203) (lf 3959857203)) (node (lf 12691792317210304249880) (lf 1026943867054456916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985321) (lf 738671708118220820) (lf 17248985321) (lf 17248985321))) (node (node (lf 1237015) (lf 1135019264605519877) (lf 1237015) (lf 1237015)) (node (lf 1024053) (lf 1026932871938015284) (lf 1024053) (lf 1024053)) (node (lf 15101304993) (lf 1044959917515800588) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 990888685782564896) (lf 3178761) (lf 3178761))) (node (node (lf 87971266199692) (lf 1080990361923141637) (lf 87971266199692) (lf 87971266199692)) (node (lf 7896134315035445444742) (lf 8043744286519220420662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 1044959919126413348) (lf 909387) (lf 909387)) (node (lf 3391821) (lf 1153025970560024632) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 1008923974879150166) (lf 15637749927) (lf 15637749927)) (node (lf 101553901350691461298454544) (lf 8265105227498765598796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 111830139851395718072385586) (lf 7010429358823966933006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593089371192508422) (lf 139646432870407) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3557072917) (lf 131948912214062) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 8486511197877514797142) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 6789122477532624715798) (lf 2056315) (lf 2056315))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 5972893719) (lf 5972893719)) (node (lf 105015844192414) (lf 123151745450036) (lf 105015844192414) (lf 105015844192414)) (node (lf 107598678076773038304280644) (lf 1022425976996937748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 140752253616160) (lf 3178773) (lf 3178773))) (node (node (lf 10671579287) (lf 113260301500462) (lf 10671579287) (lf 10671579287)) (node (lf 13490512069) (lf 918836584202731578) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 124806381568048) (lf 2056395) (lf 2056395)) (node (lf 3490133) (lf 990910678028714046) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 125354929872996) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 1144039660281905252) (lf 12550758539) (lf 12550758539)) (node (lf 64327135043605) (lf 9298194953222417596492) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056518695862450) (lf 1153018271159943182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 918836587625283642) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 1135032458745249838) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101288655) (lf 9371981937213971415130) (lf 15101288655) (lf 15101288655)) (node (lf 1153060609606910172) (lf 140747555340310) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14564139161) (lf 981902375571374166) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 1080987063388209204) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1044959918186889238) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 855775194034716710) (lf 3211553) (lf 3211553))) (node (node (lf 15100813465) (lf 125354929586228) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 981886979388637242) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 1022424880303865918) (lf 1941733) (lf 1941733)) (node (lf 3375457) (lf 1153049061244076102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253521) (lf 123154362794030) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 139646432870446) (lf 34637904994319) (lf 34637904994319)) (node (lf 16577667287) (lf 8486511193479468286030) (lf 16577667287) (lf 16577667287)) (node (lf 7986667575) (lf 6789077440436839301140) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1144016568389681159) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 918836583665713204) (lf 3825655833) (lf 3825655833)) (node (lf 14430101663) (lf 9372081023002843512934) (lf 14430101663) (lf 14430101663)) (node (lf 141304359002337) (lf 828746999200677914) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14698373275) (lf 1135026961925505114) (lf 14698373275) (lf 14698373275)) (node (lf 918844288368394372) (lf 918834385179476022) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404873) (lf 1130507970812559392) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408183) (lf 882802289357127728) (lf 3408183) (lf 3408183))) (node (node (lf 15369281699) (lf 102265185271866) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849541) (lf 9371927876426256826426) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114734831) (lf 124809335324742) (lf 17114734831) (lf 17114734831)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 1026933975342153806) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 8855365009061525962828) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314353) (lf 990873291277369356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7453250302387237781643) (lf 125351036878855) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691405347) (lf 1008918473160097838) (lf 3691405347) (lf 3691405347)) (node (lf 14564384921) (lf 1080989262411497556) (lf 14564384921) (lf 14564384921)) (node (lf 16443580601) (lf 8560081965106489327636) (lf 16443580601) (lf 16443580601))) (node (node (lf 10256777044238889312262) (lf 1144026464598868044) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341807) (lf 1144026463994478644) (lf 4228341807) (lf 4228341807)) (node (lf 123709890961569) (lf 1022405085873045518) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 990893083829141536) (lf 3293449) (lf 3293449))) (node (node (lf 120956615032972) (lf 1135033558995271782) (lf 120956615032972) (lf 120956615032972)) (node (lf 8486466157489704943750) (lf 8486484158687564480566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 1022418281623388198) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408207) (lf 1153040264211398712) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7158066364012550996100) (lf 131950455947269) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1008926173902405722) (lf 12416589993) (lf 12416589993)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1153003977508569102) (lf 2007251) (lf 2007251))) (node (node (lf 711647915559436422) (lf 927841587856785462) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 1080981565829988398) (lf 34638441930791) (lf 34638441930791)) (node (lf 120410684874907) (lf 9298239994716249522262) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007675) (lf 6494001593950499291158) (lf 1007675) (lf 1007675))) (node (node (lf 3825475609) (lf 123151745449991) (lf 3825475609) (lf 3825475609)) (node (lf 516153) (lf 138546787287092) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 1153018272636338212) (lf 3293461) (lf 3293461))) (node (node (lf 105014031999119) (lf 126454441230382) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638012101) (lf 8486421110491804434490) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 140752723509296) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 8560181070686570725444) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 138549069316103) (lf 1368199) (lf 1368199)) (node (lf 15906250917) (lf 1135039058096914544) (lf 15906250917) (lf 15906250917)) (node (lf 102762974708232082422267924) (lf 9372081008709192351820) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 1153025967741452302) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 981886982408585274) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 1144040757645852718) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603735) (lf 9371972933313251541088) (lf 17114603735) (lf 17114603735)) (node (lf 14093884496544902529086) (lf 6493974574551758274586) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1270064574753816586) (lf 1080981565829988359) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624729795) (lf 1144039658134208564) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 1022413882771505178) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227941) (lf 1153030367398641702) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 139648580960308) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 1135009369000935482) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 140752723623998) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 140753058463824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 138547525812270) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 981884780365135918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134423) (lf 9298185947122674466894) (lf 14430134423) (lf 14430134423)) (node (lf 2023607) (lf 5903651739295679725588) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 112155823800327) (lf 10403111059) (lf 10403111059)) (node (lf 101717040758936) (lf 981886979388424244) (lf 101717040758936) (lf 101717040758936)) (node (lf 1008926177661403294) (lf 1022399588180606988) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 17249050865) (lf 120956614475802) (lf 17249050865) (lf 17249050865))) (node (node (lf 120409073868947) (lf 1026943869403299936) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878649892996) (lf 8486421108292781178934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388457) (lf 1022435873407041568) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277113) (lf 120958090870832) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 1080966175754420282) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 9371954898024021098554) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718415) (lf 124809065988176) (lf 17114718415) (lf 17114718415)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 117658348077140) (lf 3825541157) (lf 3825541157)) (node (lf 62127843418185) (lf 981896874993287244) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837104) (lf 7231979437793722482700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1207006482650996740) (lf 131948911951877) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12550824099) (lf 1008919572671741998) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 1144040757645852756) (lf 1794139) (lf 1794139)) (node (lf 17248755897) (lf 7969822183543728963604) (lf 17248755897) (lf 17248755897))) (node (node (lf 6715326495144419672198) (lf 1008919575289135182) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341871) (lf 1008919572671742004) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 140752723230734) (lf 827491) (lf 827491)) (node (lf 3244301) (lf 1153025968949411872) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 1144046255808168048) (lf 10805829787) (lf 10805829787)) (node (lf 5973286983) (lf 8855446061760190873654) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 124805710479398) (lf 1941707) (lf 1941707)) (node (lf 3178833) (lf 990899682912272446) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 102265185689658) (lf 565253) (lf 565253)) (node (lf 3154468899) (lf 1144034162723766362) (lf 3154468899) (lf 3154468899)) (node (lf 14698602707) (lf 9371927886321861476428) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 990879888481452046) (lf 2023635) (lf 2023635))) (node (node (lf 927828394254614662) (lf 1035927978913873974) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855654) (lf 1035947767908483118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853197) (lf 8486511200076538052698) (lf 14832853197) (lf 14832853197)) (node (lf 2056379) (lf 828744800177422358) (lf 2056379) (lf 2056379))) (node (node (lf 10805780631) (lf 126450682986501) (lf 10805780631) (lf 10805780631)) (node (lf 4228325409) (lf 1144031961552699444) (lf 4228325409) (lf 4228325409)) (node (lf 9003074085041039229092) (lf 1022407285433204758) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 1153025969217847332) (lf 3227927) (lf 3227927))) (node (node (lf 7010483411371519295630) (lf 100066161770548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5302231115) (lf 927843783457488954) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 1022424879901212728) (lf 7315693645) (lf 7315693645)) (node (lf 3342681) (lf 8560262135479863541828) (lf 3342681) (lf 3342681)))) (node (node (node (lf 79791760605869320014184452) (lf 9060122670) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 129754184630436) (lf 102258474123310) (lf 129754184630436) (lf 129754184630436)) (node (lf 48934106488855) (lf 1135020364117213262) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072821) (lf 120955809169422) (lf 2072821) (lf 2072821))) (node (node (lf 11879456909) (lf 1026922978682372154) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 927841584031383604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603679) (lf 9372026976508780085344) (lf 17114603679) (lf 17114603679)) (node (lf 17249067255) (lf 6789140494130157486106) (lf 17249067255) (lf 17249067255))) (node (node (lf 10671579283) (lf 1144031962157006934) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 1135039055815114804) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1022435873004388378) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 7231952435987167510576) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 963870386419318838) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 8412679170193105797178) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 124807723745348) (lf 7584210991) (lf 7584210991)) (lf 3457381))) (node (node (node (lf 1812045835) (lf 102263507337268) (lf 1812045835) (lf 1812045835)) (node (lf 3288719401) (lf 1144014369366392878) (lf 3288719401) (lf 3288719401)) (node (lf 135804116066455) (lf 9372081009808703979598) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 6789122476433113088020) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 1008918475777507404) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078634) (lf 1080966172666970164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1144034166482518174) (lf 1022413881831981068) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 1157564759124345056) (lf 140752253567002) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 14832378011) (lf 1144037459715145824) (lf 14832378011) (lf 14832378011)) (node (lf 98530627489893313900199942) (lf 927841584434233398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175145129) (lf 140754333990944) (lf 16175145129) (lf 16175145129)) (node (lf 3522881) (lf 1153040263674527792) (lf 3522881) (lf 3522881))) (node (node (lf 88858040197222780681601030) (lf 112160789921868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 9371972912422530613306) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 17181728848) (lf 62129454063665) (lf 62129454063665)) (lf 3408241))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 155653) (lf 155653)) (node (lf 819747502366670982) (lf 1035940075085283404) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197967) (lf 9372026955618059157562) (lf 13893197967) (lf 13893197967)) (node (lf 13577312604388730732592) (lf 140754334449752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9597722763) (lf 5637570565) (lf 9597722763) (lf 9597722763)) (node (lf 131953274978448) (lf 1080966172666970158) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332287348761) (lf 1080983764853276756) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001657) (lf 1153009475469443092) (lf 17249001657) (lf 17249001657))) (node (node (lf 10182981059645284720644) (lf 1035940073407561804) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 483381) (lf 963882476215304244) (lf 483381) (lf 483381)) (node (lf 193520556703776) (lf 124803965648908) (lf 193520556703776) (lf 193520556703776)) (node (lf 3514795) (lf 8560036935707285307424) (lf 3514795) (lf 3514795))) (node (node (lf 14832378005) (lf 1135032459349426276) (lf 14832378005) (lf 14832378005)) (node (lf 118211393151171) (lf 1080963973643927606) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 124805576261668) (lf 892971) (lf 892971)) (node (lf 3260743) (lf 7969849224932702535736) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 138549069316180) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 1135019264605585484) (lf 62128917192721) (lf 62128917192721)) (node (lf 974947) (lf 140746884251660) (lf 974947) (lf 974947))) (node (node (lf 1679501) (lf 138547525812276) (lf 1679501) (lf 1679501)) (node (lf 3825639461) (lf 1144027563506122798) (lf 3825639461) (lf 3825639461)) (node (lf 14832853203) (lf 8855419057754612645974) (lf 14832853203) (lf 14832853203)) (node (lf 1108019664322756792) (lf 1153025968144105492) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1677910037) (lf 1080977169327194190) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866551) (lf 1144027563506122804) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859747) (lf 1022413882368851988) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 990910676015448096) (lf 3244303) (lf 3244303))) (node (node (lf 10805829775) (lf 100066161770542) (lf 10805829775) (lf 10805829775)) (node (lf 5973352521) (lf 9372026953419035902006) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 140754334040102) (lf 1958059) (lf 1958059)) (node (lf 3375445) (lf 1153030369009254462) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 117658348478550) (lf 1105927) (lf 1105927)) (node (lf 1532075) (lf 1144037461258649696) (lf 1532075) (lf 1532075)) (node (lf 981902380672499858) (lf 8855464088253328293964) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 1153012773601722382) (lf 1859795) (lf 1859795))) (node (node (lf 5435957263) (lf 918836583665713157) (lf 5435957263) (lf 5435957263)) (node (lf 101717107957911) (lf 1135030259721961518) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353229) (lf 9371972930014716657754) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131228) (lf 990900779739562006) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563877013) (lf 138546787287045) (lf 14563877013) (lf 14563877013)) (node (lf 3825606689) (lf 1144034160575987764) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 124804636737558) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244315) (lf 828753596270444582) (lf 3244315) (lf 3244315))) (node (node (lf 10805829785) (lf 117658348077108) (lf 10805829785) (lf 10805829785)) (node (lf 13893214411) (lf 8855364999165921312826) (lf 13893214411) (lf 13893214411)) (node (lf 1974509) (lf 1044959920468590648) (lf 1974509) (lf 1974509)) (node (lf 3490139) (lf 140750776565830) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 9060384814) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 125351036878894) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564384979) (lf 9298140911126400680014) (lf 14564384979) (lf 14564384979)) (node (lf 8523800631) (lf 1153049057485979662) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 1135009369739460666) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 1080963973643681844) (lf 1515577) (lf 1515577)) (node (lf 14698537119) (lf 9372081021903331885156) (lf 14698537119) (lf 14698537119)) (node (lf 9445881521099734106302) (lf 7969786158045244817434) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111123) (lf 1035947770123173978) (lf 14698111123) (lf 14698111123)) (node (lf 112713432342723) (lf 8486340043499488362550) (lf 112713432342723) (lf 112713432342723)) (node (lf 132506789404901) (lf 1022413883174158368) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309873) (lf 855780691592855600) (lf 3309873) (lf 3309873))) (node (node (lf 10773132748219717271556) (lf 1144014371514466358) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12249124497688531386380) (lf 8486484160886587736122) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735087) (lf 140754334285892) (lf 8523735087) (lf 8523735087)) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 1035927981061849222) (lf 113260301549646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523156041) (lf 8043708269816829296716) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419347177) (lf 140753059471464) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 119852807651333) (lf 13624270987) (lf 13624270987)) (node (lf 3557187619) (lf 112155823800366) (lf 3557187619) (lf 3557187619)) (node (lf 123709622509769) (lf 1080987063388209236) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248985305) (lf 990882087907393556) (lf 17248985305) (lf 17248985305))) (node (node (lf 10256632912558071889926) (lf 1135019265209892940) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 173731159162932) (lf 1035940071326974004) (lf 173731159162932) (lf 173731159162932)) (node (lf 17248821465) (lf 140752723214348) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 8560081971703559094304) (lf 3211529) (lf 3211529))) (node (node (lf 990879889287708812) (lf 1080990363466727526) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486430125394151096454) (lf 8486466144289054965814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 140752723410980) (lf 909355) (lf 909355)) (node (lf 3440973) (lf 990899682509619256) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1080981568917209174) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461164236816) (lf 8855401037858544992332) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 1153002877996924942) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723237347941498886) (lf 139647037456436) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7852171285) (lf 138546787287086) (lf 7852171285) (lf 7852171285)) (node (lf 14698569931) (lf 8855446079352376918102) (lf 14698569931) (lf 14698569931)) (node (lf 1024123) (lf 7969714098252183502870) (lf 1024123) (lf 1024123))) (node (node (lf 2214797333) (lf 117656804573268) (lf 2214797333) (lf 2214797333)) (node (lf 139650796044470) (lf 125351037141044) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280612) (lf 124804502519828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 1153049058693939232) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 10603888686) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 7896125300132025040954) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 124809335144496) (lf 1663147) (lf 1663147)) (node (lf 3359063) (lf 1153040264614051902) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 126454441500774) (lf 581639) (lf 581639)) (node (lf 11879669901) (lf 1080990365010231398) (lf 11879669901) (lf 11879669901)) (node (lf 12544308436063486623812) (lf 9371981929517390020684) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 990893082621181966) (lf 2007157) (lf 2007157))) (node (node (lf 3288604689) (lf 927843786880041018) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 1144039658134208558) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114603739) (lf 9298239996915272777818) (lf 17114603739) (lf 17114603739)) (node (lf 1139548161054703836) (lf 990910675344359446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969822190145161576596) (lf 1008923973335646294) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13356277955) (lf 1135030259721961524) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 140754333909014) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244321) (lf 7969849215037097885734) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 126454441230388) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 1008908577555513402) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 124807321092158) (lf 16980484301) (lf 16980484301)) (node (lf 3408225) (lf 1044953867785797712) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384593) (lf 126452897726510) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 837769590141796398) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564384919) (lf 8855446074954330406990) (lf 14564384919) (lf 14564384919)) (node (lf 2089207) (lf 7010438369321756573716) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 927843783054671924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17114521759) (lf 9372081028500401651824) (lf 17114521759) (lf 17114521759)) (node (lf 17249067249) (lf 1153022670011826202) (lf 17249067249) (lf 17249067249))) (node (node (lf 102815008776339) (lf 1144034161046044762) (lf 102815008776339) (lf 102815008776339)) (node (lf 8412634141899923931268) (lf 7896125297933001785398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1022424878290599968) (lf 15638257865) (lf 15638257865)) (node (lf 3424567) (lf 8560172052492199690288) (lf 3424567) (lf 3424567))) (node (node (lf 15369314469) (lf 1008908581716361274) (lf 15369314469) (lf 15369314469)) (node (lf 121509793800333) (lf 8486511182484352008250) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 1044959921408114758) (lf 16175194319) (lf 16175194319)) (lf 3309929)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 1035941174596911182) (lf 3825541159) (lf 3825541159)) (node (lf 53331750412305) (lf 9298086866831360507980) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837160) (lf 1153009474932572172) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 125353386082356) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 1135019264605519918) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 1144039658134208596) (lf 15101272265) (lf 15101272265)) (node (lf 16443449529) (lf 1153018271562596372) (lf 16443449529) (lf 16443449529))) (node (node (lf 100615985488019) (lf 113258758045774) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 113255335444532) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 1022424877082640398) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326217) (lf 1153022670414479392) (lf 3326217) (lf 3326217))) (node (node (lf 120957017686156) (lf 1144040758250029158) (lf 120957017686156) (lf 120957017686156)) (node (lf 1646665) (lf 8855419040162426601526) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 1130507971215212582) (lf 1958125) (lf 1958125)) (node (lf 3440975) (lf 1044956072177893432) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106501) (lf 10604306478) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1035947771666677850) (lf 15637815465) (lf 15637815465)) (node (lf 6107619411) (lf 8486484170782192386124) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 6125039686479826386958) (lf 2007219) (lf 2007219))) (node (node (lf 7600770206283894702214) (lf 963870384875814966) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930775) (lf 1135024762163740718) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 9372026971011221946454) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 7305658333195195957270) (lf 2072827) (lf 2072827))) (node (node (lf 5972959257) (lf 123154362794068) (lf 5972959257) (lf 5972959257)) (node (lf 516145) (lf 139646433132596) (lf 516145) (lf 516145)) (node (lf 134705812644005) (lf 140752723279892) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326229) (lf 828752496758816804) (lf 3326229) (lf 3326229))) (node (node (lf 10671546511) (lf 131951999451182) (lf 10671546511) (lf 10671546511)) (node (lf 15638143177) (lf 8855355991966666555450) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 140749300523056) (lf 8389533805) (lf 8389533805)) (node (lf 3211609) (lf 972885277557784644) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 138549069406332) (lf 1630343) (lf 1630343)) (node (lf 15906250893) (lf 1144046257351671920) (lf 15906250893) (lf 15906250893)) (node (lf 12544308434414017740820) (lf 981897974504915022) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 1153029266276384782) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805715087) (lf 1008908580172857402) (lf 10805715087) (lf 10805715087)) (node (lf 135802505322647) (lf 1135039055815114798) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101255839) (lf 9298194964217533874272) (lf 15101255839) (lf 15101255839)) (node (lf 1720444884832141374) (lf 720660608143589402) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1270064576834265106) (lf 1080981567373705302) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161600707) (lf 1080990361923141684) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 1022424877887946778) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260709) (lf 140748629082150) (lf 3260709) (lf 3260709))) (node (node (lf 2885984291) (lf 837769596852715574) (lf 2885984291) (lf 2885984291)) (node (lf 14698504331) (lf 1144016568389894202) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 140750240047166) (lf 7584211047) (lf 7584211047)) (node (lf 3375461) (lf 140752254074968) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646761) (lf 139647037456430) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 1008906378532012078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 9298194954321929224270) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 6493947549655459119124) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 112159246417996) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1008908577555300404) (lf 1531963) (lf 1531963)) (node (lf 1144037465285902494) (lf 1022405085738827788) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 17249050849) (lf 140747823775770) (lf 17249050849) (lf 17249050849))) (node (node (lf 8043618172539877081226) (lf 1035951068658057312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 124809335013408) (lf 15638241481) (lf 15638241481)) (node (lf 3309881) (lf 1044931877553176624) (lf 3309881) (lf 3309881))) (node (node (lf 56628003282983) (lf 1135009371282964538) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472097464460) (lf 8486529196882861523002) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144046262788341966) (lf 15235514448) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 119857371365460) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192781) (lf 1008918473160163404) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804336) (lf 990896381021896716) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1155211) (lf 131950455947316) (lf 1155211) (lf 1155211)) (node (lf 12550824083) (lf 1026933971449659438) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547387064394) (lf 1135039055815114836) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 15638143161) (lf 990893083023835156) (lf 15638143161) (lf 15638143161))) (node (node (lf 7895918115861830975622) (lf 1026933971449659397) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823216705591) (lf 1026933971449659444) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 140754333843470) (lf 843875) (lf 843875)) (node (lf 3260685) (lf 1153029267484344352) (lf 3260685) (lf 3260685))) (node (node (lf 88521357582479) (lf 1144052852273938437) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 9298167919530025418806) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1022435873809694758) (lf 1941675) (lf 1941675)) (node (lf 3211601) (lf 8560172060188781084734) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 112160789856261) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 1026943870946803808) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1153009475066789902) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 1080963975187660854) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1080983764853276718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 8855446081551400173658) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 1153022669743390742) (lf 2072701) (lf 2072701))) (node (node (lf 12416393367) (lf 126452897726548) (lf 12416393367) (lf 12416393367)) (node (lf 4228259873) (lf 1008926169741606964) (lf 4228259873) (lf 4228259873)) (node (lf 9003056068993060733092) (lf 1022408384944848918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 140752253648932) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 102265185058868) (lf 1318945) (lf 1318945)) (node (lf 6107537483) (lf 7896134307331279798330) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1022425979412856888) (lf 8389501005) (lf 8389501005)) (node (lf 3359067) (lf 140752253911108) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 100064618266670) (lf 1187975) (lf 1187975)) (node (lf 1062946280492531852) (lf 112155286732846) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 65426780905495) (lf 1144027563506171982) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 140747018469390) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1080966174210916410) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 100061195714612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698602703) (lf 9372081019704308629600) (lf 14698602703) (lf 14698602703)) (node (lf 17249067247) (lf 6494001596149522546714) (lf 17249067247) (lf 17249067247))) (node (node (lf 10671579275) (lf 1008926172358901850) (lf 10671579275) (lf 10671579275)) (node (lf 55531042086981) (lf 1144046255204073524) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 124809334964250) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244331) (lf 7305739412282139934768) (lf 3244331) (lf 3244331))) (node (node (lf 12013838499) (lf 1008906382693105718) (lf 12013838499) (lf 12013838499)) (node (lf 59928820162629) (lf 8486466146488078221370) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143)) (lf 3506533))) (node (node (node (lf 1812062219) (lf 112155286732805) (lf 1812062219) (lf 1812062219)) (node (lf 7583703087) (lf 918836583665713198) (lf 7583703087) (lf 7583703087)) (node (lf 9076770979996205891734) (lf 1080981565829988436) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 720657309608706068) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1026932871938015237) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 1135009369000722484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 1022418279878557708) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 6789140497428692369440) (lf 3187075) (lf 3187075))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 10403094669) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 8043708257722201391158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855486620552901755048) (lf 1022408385884373028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 140752253747248) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 963882481047224396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 8855473085556978401338) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 17181925456) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 1035920284480454790) (lf 1080976071359070284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893165199) (lf 9372080998813587701818) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363561) (lf 127558584336488) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403029131) (lf 5637570567) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 1135009369000722478) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 1135026961187029076) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798361) (lf 6493992585651732906004) (lf 16577798361) (lf 16577798361))) (node (node (lf 10268876947) (lf 1035940073541779532) (lf 10268876947) (lf 10268876947)) (node (lf 1024059) (lf 981896874993221684) (lf 1024059) (lf 1024059)) (node (lf 15101305049) (lf 1022435872064864268) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 1153012774809681952) (lf 3547567) (lf 3547567))) (node (node (lf 14832377997) (lf 1135032459483644004) (lf 14832377997) (lf 14832377997)) (node (lf 127008023044291) (lf 1135007169977679926) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 1022435873675477028) (lf 909411) (lf 909411)) (node (lf 3342663) (lf 990896383974686776) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 139648580960340) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 1144026463994544204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974931) (lf 1153040261258608652) (lf 974931) (lf 974931))) (node (node (lf 1171471) (lf 139646432870405) (lf 1171471) (lf 1171471)) (node (lf 3825639445) (lf 119852807913518) (lf 3825639445) (lf 3825639445)) (node (lf 14832853195) (lf 9298140915524447191126) (lf 14832853195) (lf 14832853195)) (node (lf 1153056760108089528) (lf 140752253517844) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2214797335) (lf 1135020364117164037) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866527) (lf 117653516222516) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069)) (node (lf 3260687) (lf 1153040262600785952) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 102265185058862) (lf 12819112095) (lf 12819112095)) (node (lf 7047094345) (lf 9372080996614564446262) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787)) (node (lf 3424597) (lf 120959030394942) (lf 3424597) (lf 3424597)))) (node (node (node (lf 122887) (lf 119857371734106) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 1035953269224816740) (lf 1400971) (lf 1400971)) (node (lf 46734814781461) (lf 9298185946023162839116) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 6789194530728616263694) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 1144037459110920238) (lf 105015777091751) (lf 105015777091751)) (node (lf 1135030266232520908) (lf 8855473103149164445786) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1153060609606975724) (lf 1153030366324899862) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416458905) (lf 138547525812308) (lf 12416458905) (lf 12416458905)) (node (lf 1441185969377509408) (lf 1026943867054456884) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 108203214782563847118798886) (lf 1022435872735952918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277083) (lf 1153022670817132582) (lf 3277083) (lf 3277083))) (node (node (lf 10805829777) (lf 119857371365428) (lf 10805829777) (lf 10805829777)) (node (lf 13758980291) (lf 9298086856935755857978) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 140752723574840) (lf 16980484325) (lf 16980484325)) (node (lf 3539291) (lf 8560262136579375169606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384581) (lf 117656804573230) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 131948911951918) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311441748119) (lf 9371927887421373104206) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 5682272796012252938260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1144016568389681157) (lf 1812127763) (lf 1812127763)) (node (lf 3825655861) (lf 1135007169977434164) (lf 3825655861) (lf 3825655861)) (node (lf 17114554527) (lf 9298240003512342544486) (lf 17114554527) (lf 17114554527)) (node (lf 17249067261) (lf 8560081968405024210970) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627467) (lf 1080983766396960858) (lf 12550627467) (lf 12550627467)) (node (lf 125907840311491) (lf 9297996782744185028662) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257893) (lf 1022418281220735008) (lf 15638257893) (lf 15638257893)) (node (lf 3424565) (lf 990896383437815856) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927599102173188) (lf 918836589168787514) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12249124496039062568972) (lf 8855419042361449857082) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 124807857963078) (lf 7449731119) (lf 7449731119)) (lf 3539303)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 981897979068366926) (lf 1384489) (lf 1384489)) (node (lf 53331750412365) (lf 8265069198701746569292) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856689) (lf 1152999579327774732) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476885643) (lf 119855827861556) (lf 11476885643) (lf 11476885643)) (node (lf 3557187603) (lf 963882476215304238) (lf 3557187603) (lf 3557187603)) (node (lf 15101272279) (lf 1135030259721961556) (lf 15101272279) (lf 15101272279)) (node (lf 17248985273) (lf 6789194534027151147028) (lf 17248985273) (lf 17248985273))) (node (node (lf 10256777027746147745798) (lf 1135019265344110668) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 1080976068271767604) (lf 1564735) (lf 1564735)) (node (lf 15101272225) (lf 140754333827084) (lf 15101272225) (lf 15101272225)) (node (lf 3227913) (lf 1153018272367902752) (lf 3227913) (lf 3227913))) (node (node (lf 120957017735316) (lf 1135033558256893957) (lf 120957017735316) (lf 120957017735316)) (node (lf 8486466154191170060422) (lf 9298122883533751631926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 140754334023716) (lf 811083) (lf 811083)) (node (lf 3457357) (lf 120958627741752) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 9060122629) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 1135024764445753430) (lf 12416524453) (lf 12416524453)) (node (lf 1728595) (lf 9298122895628379537484) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 6124994650483552600078) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105863934074886) (lf 837769595309211702) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568007182266614972436) (lf 139646433132590) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698569883) (lf 9298185951520720978006) (lf 14698569883) (lf 14698569883)) (node (lf 1040507) (lf 990879889018322966) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 119855827861588) (lf 3825410069) (lf 3825410069)) (node (lf 139650796044446) (lf 126450682986548) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598382910851810972958756) (lf 1022435872601735188) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227925) (lf 6494001601647080685604) (lf 3227925) (lf 3227925))) (node (node (lf 10671579279) (lf 119857371365422) (lf 10671579279) (lf 10671579279)) (node (lf 15638012103) (lf 8043699252721969889338) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1044959919931719728) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408215) (lf 140752253861950) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 131951999639664) (lf 1171591) (lf 1171591)) (node (lf 11476967565) (lf 1135033560538775654) (lf 11476967565) (lf 11476967565)) (node (lf 12544182333624451366932) (lf 9298239989218691383372) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436088337) (lf 102263641767994) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 1080990361923141678) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101288607) (lf 9372026973210245202010) (lf 15101288607) (lf 15101288607)) (node (lf 2089087) (lf 1153040261929697302) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 1022405086678351898) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277089) (lf 1153025969352065062) (lf 3277089) (lf 3277089))) (node (node (lf 1008894837821472912) (lf 131951999451188) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14698537163) (lf 1035930175722389562) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 138001460625470) (lf 2072813) (lf 2072813)) (node (lf 3473761) (lf 140751984590928) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646737) (lf 131950455947310) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 918834384642424878) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441649815) (lf 9298167932724164952142) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 7969669061156398088212) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 927853682484691020) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 102260219002932) (lf 12416639145) (lf 12416639145)) (node (lf 17114456223) (lf 1022395190134030348) (lf 17114456223) (lf 17114456223)) (node (lf 17249067233) (lf 1153025968546758682) (lf 17249067233) (lf 17249067233))) (node (node (lf 102815008776331) (lf 1144034161180262490) (lf 102815008776331) (lf 102815008776331)) (node (lf 1026930679425286276) (lf 8043699250522946633782) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145189) (lf 1022425977802244128) (lf 16175145189) (lf 16175145189)) (node (lf 3473719) (lf 1153029268558086192) (lf 3473719) (lf 3473719))) (node (node (lf 1026913085091496068) (lf 1026922980225876026) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062970472097464516) (lf 8855446063959214129210) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 140752723689542) (lf 17114718439) (lf 17114718439)) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080977170870698062) (lf 7046766631) (lf 7046766631)) (node (lf 62127843434513) (lf 9371873843126332932172) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014896) (lf 1153018271025725452) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1206973497100812292) (lf 126450682724357) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388643) (lf 1144026463994478638) (lf 12282388643) (lf 12282388643)) (node (lf 15101272217) (lf 1080990361923141716) (lf 15101272217) (lf 15101272217)) (node (lf 17248887001) (lf 7010591491709087449108) (lf 17248887001) (lf 17248887001))) (node (node (lf 118209782145171) (lf 963883579015348302) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 963883575726948404) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691488) (lf 124804099866638) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178765) (lf 855771895499833376) (lf 3178765) (lf 3178765))) (node (node (lf 88521357615247) (lf 1135039055815114757) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528773) (lf 9298140897932261146678) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1022424878693253158) (lf 1941731) (lf 1941731)) (node (lf 3457359) (lf 140752253812792) (lf 3457359) (lf 3457359)))) (node (node (node (lf 172037) (lf 10604306484) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1080983767940464730) (lf 15637881001) (lf 15637881001)) (node (lf 6107586627) (lf 8855419052257054507084) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 6493974567954688507918) (lf 2056439) (lf 2056439))) (node (node (lf 927820697673220230) (lf 981884783385329718) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 31339772698647) (lf 1144031961552699438) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 9372081014206750490710) (lf 15101305051) (lf 15101305051)) (node (lf 2089211) (lf 747680006884605974) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 125351037140999) (lf 5973155865) (lf 5973155865)) (node (lf 516129) (lf 981902372551442484) (lf 516129) (lf 516129)) (node (lf 128108474179749) (lf 140754333892628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162391) (lf 990893084097576996) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 138549069316142) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874296258756) (lf 9298077849736501100602) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194637) (lf 140754334122032) (lf 7584194637) (lf 7584194637)) (node (lf 3227993) (lf 120959433048132) (lf 3227993) (lf 3227993)))) (node (node (node (lf 335889) (lf 139648581017726) (lf 335889) (lf 335889)) (node (lf 15906152589) (lf 1144052854421438588) (lf 15906152589) (lf 15906152589)) (node (lf 12544308436063486509076) (lf 1008919572671791182) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564533) (lf 990900779202691086) (lf 7852564533) (lf 7852564533))) (node (node (lf 11879456911) (lf 1026922976333217797) (lf 11879456911) (lf 11879456911)) (node (lf 135801968320663) (lf 1144052852273938478) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114603727) (lf 9371981940512506298464) (lf 17114603727) (lf 17114603727)) (node (lf 1720444884832075838) (lf 990879889286758426) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1270064576834265098) (lf 1135024762163740677) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161633475) (lf 1135033558256894004) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1022425977399590938) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 8560262118987189125158) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 927841589400289334) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 8043744288718243676218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 140754334236734) (lf 8523751535) (lf 8523751535)) (node (lf 3391845) (lf 140753059414120) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7379454317793767374980) (lf 100064618266676) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 1026920777309929518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650887) (lf 9298239990318203011150) (lf 16577650887) (lf 16577650887)) (node (lf 17114783959) (lf 6789095454835348815892) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161207443) (lf 963882479503720524) (lf 14161207443) (lf 14161207443)) (node (lf 4228341787) (lf 1026922976333217844) (lf 4228341787) (lf 4228341787)) (node (lf 1144037465285836958) (lf 1022407284762116108) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 141304224686305) (lf 990910675612794906) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10805797013) (lf 1080987064931844192) (lf 10805797013) (lf 10805797013)) (node (lf 47834058006599) (lf 9298077847537477845046) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241449) (lf 1044959918857977888) (lf 15638241449) (lf 15638241449)) (node (lf 3244349) (lf 140749300170800) (lf 3244349) (lf 3244349))) (node (node (lf 30239724199971) (lf 1144016570537721914) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854107422429315212) (lf 8855464078357723643962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 127558583386192) (lf 1974385) (lf 1974385)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 123155906297940) (lf 3825606697) (lf 3825606697)) (node (lf 53331750395921) (lf 1026932871938080844) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153054011597586608) (lf 1153025967607234572) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13758472331) (lf 138546787024901) (lf 13758472331) (lf 13758472331)) (node (lf 3825639475) (lf 1035941170838618158) (lf 3825639475) (lf 3825639475)) (node (lf 1558312547387064346) (lf 1144046255204073556) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1153056760913527000) (lf 855765298430066708) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 7896026202252887867526) (lf 1026933973798649934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216705583) (lf 1035941170838618164) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 1022401787740766228) (lf 1876195) (lf 1876195)) (node (lf 3326221) (lf 1153030366995988512) (lf 3326221) (lf 3326221))) (node (node (lf 105014166282391) (lf 1144052852743716988) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416069) (lf 9371954895824997842998) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 124809335062566) (lf 1958115) (lf 1958115)) (node (lf 3244369) (lf 1153029269497610302) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 112160790339660) (lf 1220741) (lf 1220741)) (node (lf 3154468875) (lf 1035951070201561184) (lf 3154468875) (lf 3154468875)) (node (lf 14430134419) (lf 8855446073854818779212) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1153011674090078222) (lf 2056419) (lf 2056419))) (node (node (lf 1140973581) (lf 1135007169977434117) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 1135026961187029038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218701) (lf 9371954915616207143002) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756268) (lf 855766397941694486) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 131948912214021) (lf 14563877015) (lf 14563877015)) (node (lf 466993) (lf 1026940568519524404) (lf 466993) (lf 466993)) (node (lf 1892455) (lf 1022418280549646358) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 7305703377987562766374) (lf 3326231) (lf 3326231))) (node (node (lf 6509830169) (lf 112160789856308) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 8265069188806141919290) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 124806918438968) (lf 16175177957) (lf 16175177957)) (node (lf 3391835) (lf 972886377069412422) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 102263641554990) (lf 1253511) (lf 1253511)) (node (lf 129754184630412) (lf 113254932578350) (lf 129754184630412) (lf 129754184630412)) (node (lf 12618104419557713788998) (lf 8855401038958056620110) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980549861) (lf 990910674807488526) (lf 16980549861) (lf 16980549861))) (node (node (lf 792721505079378060) (lf 1135009369000722437) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9076626847213796245654) (lf 981884780365135924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114554583) (lf 9298194966416557129828) (lf 17114554583) (lf 17114554583)) (node (lf 17249067199) (lf 8560036932408750424090) (lf 17249067199) (lf 17249067199))) (node (node (lf 12550660251) (lf 1026940570734198874) (lf 12550660251) (lf 12550660251)) (node (lf 97926090784102505085681668) (lf 1144052852273938484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 140752723329050) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440943) (lf 828759093828583472) (lf 3440943) (lf 3440943))) (node (node (lf 12013854883) (lf 1035927980457377846) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 8855401027962940342330) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 124809335308356) (lf 7449927759) (lf 7449927759)) (lf 3359079))) (node (node (node (lf 2885804043) (lf 112155286732807) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914795094032) (lf 102260219002926) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 1220629) (lf 1220629)) (node (lf 1126004372998013082) (lf 1144016568389681204) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 1022421578413490188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 738678305187987488) (lf 3195139) (lf 3195139))) (node (node (lf 14832328853) (lf 1080989262411497477) (lf 14832328853) (lf 14832328853)) (node (lf 118210990497987) (lf 9298086854736732602422) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 1022418281489170468) (lf 909421) (lf 909421)) (node (lf 3342661) (lf 1153049059767681072) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952419553286) (lf 981896879556739148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12322920481182758551622) (lf 9298194943326812946490) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992432) (lf 124809335472216) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 1135019266887614540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714383) (lf 927853679062138956) (lf 16040714383) (lf 16040714383)) (node (lf 132507192074417) (lf 17181728988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403045515) (lf 9060384820) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 1144016568389681198) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 1144034160575987796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577667257) (lf 7231862348601457147924) (lf 16577667257) (lf 16577667257))) (node (node (lf 83572884127876) (lf 1080976069815566412) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389091381) (lf 1008918473160097844) (lf 8389091381) (lf 8389091381)) (node (lf 17248821469) (lf 124809334849548) (lf 17248821469) (lf 17248821469)) (node (lf 3383707) (lf 792721500716531744) (lf 3383707) (lf 3383707))) (node (node (lf 14832279693) (lf 1144039658738401380) (lf 14832279693) (lf 14832279693)) (node (lf 127008023109831) (lf 1144014369366638646) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007727) (lf 124809335046180) (lf 1007727) (lf 1007727)) (node (lf 3375437) (lf 8560145035292481929272) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 981902377114878038) (lf 12416524455) (lf 12416524455)) (node (lf 101553901283135817486237712) (lf 8043744298613848326220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 140752253452300) (lf 811091) (lf 811091))) (node (node (lf 9961448974183116652550) (lf 139646903238708) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 123151745450030) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853147) (lf 9371927891819419615318) (lf 14832853147) (lf 14832853147)) (node (lf 1153055660596461752) (lf 7010456384819777716246) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 3825410071) (lf 1135020364855738446) (lf 3825410071) (lf 3825410071)) (node (lf 140200551833759) (lf 119852807913524) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326223) (lf 1044956070567280672) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031895) (lf 112160789856302) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047159881) (lf 7600977394952135344186) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1022424879364341808) (lf 1859755) (lf 1859755)) (node (lf 3473749) (lf 140750239694910) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 123155906617440) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 1135032461027147876) (lf 12550758563) (lf 12550758563)) (node (lf 48933972254741) (lf 8855473095452583051340) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 792711605111881742) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 918836583665713159) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1080989262411497518) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101288663) (lf 9298194960918998990938) (lf 15101288663) (lf 15101288663)) (node (lf 1153060609606975708) (lf 972859988790345750) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14563942553) (lf 139647037456468) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 108203214782563297027211302) (lf 124809334931478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178785) (lf 7305766428382346068006) (lf 3178785) (lf 3178785))) (node (node (lf 15100813471) (lf 123155906297908) (lf 15100813471) (lf 15100813471)) (node (lf 14698520779) (lf 9371873833230728282170) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 140754334187576) (lf 15906676941) (lf 15906676941)) (node (lf 3318163) (lf 140752253927494) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646725) (lf 119855827861550) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 138546787024942) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384967) (lf 8412724217184495861838) (lf 14564384967) (lf 14564384967)) (node (lf 7986798647) (lf 5903633724897170210836) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 1144016568860000314) (lf 3422773267) (lf 3422773267)) (node (lf 3825655849) (lf 1144014369366392884) (lf 3825655849) (lf 3825655849)) (node (lf 17114521807) (lf 9372026979807314968678) (lf 17114521807) (lf 17114521807)) (node (lf 141304359002353) (lf 1153018271965249562) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14698111115) (lf 1135026961187028997) (lf 14698111115) (lf 14698111115)) (node (lf 125907840344261) (lf 9371783759039157452854) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145191) (lf 1022421579755667488) (lf 16175145191) (lf 16175145191)) (node (lf 3473717) (lf 1153025970023153712) (lf 3473717) (lf 3473717))) (node (node (lf 11342749859) (lf 927843788423544890) (lf 11342749859) (lf 11342749859)) (node (lf 12249124497688531337228) (lf 9298140900131284402234) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194343) (lf 1022435875957178438) (lf 16175194343) (lf 16175194343)) (lf 3178857)))) (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1008919576832639054) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434573) (lf 8412643151291691417676) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 7010429357724455305228) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624369291) (lf 123154362794036) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 981896874993221678) (lf 3959873587) (lf 3959873587)) (node (lf 14564384969) (lf 1144037459110920276) (lf 14564384969) (lf 14564384969)) (node (lf 16443580633) (lf 792714903646765076) (lf 16443580633) (lf 16443580633))) (node (node (lf 84023517546404981246148614) (lf 1144026463994478597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 1135019264605519924) (lf 4228341815) (lf 4228341815)) (node (lf 17248821409) (lf 1022398488803180558) (lf 17248821409) (lf 17248821409)) (node (lf 3260681) (lf 828750297735561248) (lf 3260681) (lf 3260681))) (node (node (lf 120957017735308) (lf 1135033558256893959) (lf 120957017735308) (lf 120957017735308)) (node (lf 8486466157489772093574) (lf 8265123229802647207990) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1022413883576811558) (lf 614443) (lf 614443)) (node (lf 3490125) (lf 140749837041720) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 100064618266629) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1144031963700510806) (lf 15637749925) (lf 15637749925)) (node (lf 5839167571) (lf 9371909871923351961676) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 7305586271203111387150) (lf 2007267) (lf 2007267))) (node (node (lf 113810124955787) (lf 918834388602028086) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 981902372551442478) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 9298194958719975735382) (lf 14698504347) (lf 14698504347)) (node (lf 1007707) (lf 1153009475603660822) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 123151745449989) (lf 5972893717) (lf 5972893717)) (node (lf 139650796011678) (lf 131948912214068) (lf 139650796011678) (lf 139650796011678)) (node (lf 107598678058756990325784612) (lf 124809334915092) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277077) (lf 6789194542823244169252) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 123155906297902) (lf 12819095707) (lf 12819095707)) (node (lf 14564270277) (lf 8265060181606887161914) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 140749300326448) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1153049060707205182) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 138549069316101) (lf 1237127) (lf 1237127)) (node (lf 11879620749) (lf 1144040759793533030) (lf 11879620749) (lf 11879620749)) (node (lf 12544308436063486623764) (lf 9372026965513663807564) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566549) (lf 990896381156114446) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436219409) (lf 963872583899070522) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1135033558256893998) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255887) (lf 9372081016405773746266) (lf 15101255887) (lf 15101255887)) (node (lf 1720444884832141422) (lf 140752253534230) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1270046982567772170) (lf 1035945571099918422) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 14161584323) (lf 1135032458745249844) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 1022407285701640218) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195173) (lf 990900780813303846) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 138549069316148) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 1080966172667183162) (lf 13893197963) (lf 13893197963)) (node (lf 1941709) (lf 1130522266477199422) (lf 1941709) (lf 1941709)) (node (lf 3490145) (lf 17181671504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384601) (lf 138546786975749) (lf 1384601) (lf 1384601)) (node (lf 91276186993368266130636814) (lf 927841584031383598) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134471) (lf 9371954909019137376334) (lf 14430134471) (lf 14430134471)) (node (lf 2023639) (lf 1153003977911222292) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 112155823800325) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 963872580610506804) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465285902542) (lf 1022398488668962828) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 141304358904033) (lf 990900780007997466) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 120409073901723) (lf 1026943867054456839) (lf 120409073901723) (lf 120409073901723)) (node (lf 1026932878448541828) (lf 8265060179407863906358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 124805307826208) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522871) (lf 1153030368069730352) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 1035930179480633402) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 9298167921729048674362) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911055) (lf 140754334302278) (lf 16040911055) (lf 16040911055)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 1135020366399242318) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 963882476215369804) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587504) (lf 1153022669072302092) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9887797105876965343236) (lf 126452897726516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 113255335444526) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905540248) (lf 1135033558256894036) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248886969) (lf 828743700665794580) (lf 17248886969) (lf 17248886969))) (node (node (lf 118209782210711) (lf 981897977524863054) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 981897974504865844) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 124809334865934) (lf 1859683) (lf 1859683)) (node (lf 3195149) (lf 990896382364074016) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 1135039056553410672) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416071) (lf 9371927874227233570870) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 1022425978204897318) (lf 2056429) (lf 2056429)) (node (lf 3490127) (lf 882809985938522174) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 100066162434102) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1135026963469008986) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 9298140910026889052236) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 720654011073822734) (lf 2023651) (lf 2023651))) (node (node (lf 927828394321764486) (lf 1008906381149601846) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638307581975) (lf 1008926169741606958) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053766861) (lf 8412724223781565628506) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056411) (lf 1153018271696814102) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 125353386082388) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 1135024762163740724) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1022405086409916438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 990896382632509476) (lf 3211543) (lf 3211543))) (node (node (lf 12819095695) (lf 139648580960302) (lf 12819095695) (lf 12819095695)) (node (lf 1663051) (lf 9371864826031473524794) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 1022421581366280248) (lf 8389501029) (lf 8389501029)) (node (lf 3277145) (lf 1044942872669454404) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598057) (lf 139648581034110) (lf 598057) (lf 598057)) (node (lf 96768433094796) (lf 100059182432302) (lf 96768433094796) (lf 96768433094796)) (node (lf 1761367) (lf 1080977167783460942) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1153030365788028942) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715085) (lf 1026922978548154426) (lf 10805715085) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 918834384642424884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101190303) (lf 9298240000213807661152) (lf 15101190303) (lf 15101190303)) (node (lf 14093884496544902529086) (lf 8560009910810986151962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404369013426299748362) (lf 1135024762902249558) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8338874188302428700867) (lf 1144040757645852724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 124804905173018) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 140752253665318) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 100066162016310) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8265105217603160948794) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1022425980218163268) (lf 7584211023) (lf 7584211023)) (lf 3424613))) (node (node (node (lf 1006739467) (lf 102258474123269) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 1135007169977434158) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 9372026966613175435342) (lf 14430036119) (lf 14430036119)) (node (lf 17114783927) (lf 6051252713483388846100) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013756563) (lf 981896878013235276) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1035930175722176564) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465017401502) (lf 1022408384273760268) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 17248952545) (lf 1153040262198132762) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805797005) (lf 1135030260460388448) (lf 10805797005) (lf 10805797005)) (node (lf 56630687948871) (lf 9371864823832450269238) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145161) (lf 140752723378208) (lf 16175145161) (lf 16175145161)) (node (lf 3350935) (lf 8560262124484747264048) (lf 3350935) (lf 3350935))) (node (node (lf 56628540203047) (lf 927853684028194892) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 9298185936127558189114) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 17180680272) (lf 62129856913489) (lf 62129856913489)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 126454441230420) (lf 7046832169) (lf 7046832169)) (node (lf 62127843418129) (lf 1035940071327039564) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 990899679556829196) (lf 974965) (lf 974965))) (node (node (lf 1187981) (lf 138547391594548) (lf 1187981) (lf 1187981)) (node (lf 3557187605) (lf 1080977167783411758) (lf 3557187605) (lf 3557187605)) (node (lf 1558312547386998810) (lf 1144052852273938516) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1153056760913526968) (lf 7969849205141493235732) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 7896026205551489900678) (lf 1035941173053407310) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 69823216672815) (lf 1080977167783411764) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579)) (node (lf 3162383) (lf 120957017128992) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 1144052852877934716) (lf 10805829783) (lf 10805829783)) (node (lf 5973286981) (lf 9371972910223507357750) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 1044959919260631078) (lf 2056431) (lf 2056431)) (node (lf 3260753) (lf 891817185193279550) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1351813) (lf 113260301967438) (lf 1351813) (lf 1351813)) (node (lf 10994520702000933650442) (lf 1080987066475348064) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698569923) (lf 9298167931624653324364) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 7010510423617259749390) (lf 2056403) (lf 2056403))) (node (node (lf 2214731791) (lf 1135007170716205110) (lf 2214731791) (lf 2214731791)) (node (lf 105015777091763) (lf 1144034160575987758) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305037) (lf 8855464095949909688410) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719069) (lf 7969849206241004863510) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805780629) (lf 131948912214023) (lf 10805780629) (lf 10805780629)) (node (lf 466977) (lf 1080983764853276724) (lf 466977) (lf 466977)) (node (lf 65427989127239) (lf 1022424877619511318) (lf 65427989127239) (lf 65427989127239)) (node (lf 3162395) (lf 7969786164642314584102) (lf 3162395) (lf 3162395))) (node (node (lf 6509830161) (lf 113260301500468) (lf 6509830161) (lf 6509830161)) (node (lf 6107521091) (lf 8412643141396086767674) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 1022435875017654328) (lf 16980517101) (lf 16980517101)) (node (lf 3440987) (lf 120959567265862) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 112159246352430) (lf 1384583) (lf 1384583)) (node (lf 129753781928076) (lf 5637570606) (lf 129753781928076) (lf 129753781928076)) (node (lf 12618104419557713788950) (lf 9298122896727891165262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 1153040261392826382) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 1135009369605242938) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1008906378532012084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698602655) (lf 9371981942711529554020) (lf 14698602655) (lf 14698602655)) (node (lf 17114783935) (lf 6789194537325686030362) (lf 17114783935) (lf 17114783935))) (node (node (lf 14698143899) (lf 1026940570868416602) (lf 14698143899) (lf 14698143899)) (node (lf 97926681079912863791333380) (lf 7600896327959819272246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960348811304) (lf 1022407286104293408) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457327) (lf 990893084902883376) (lf 3457327) (lf 3457327))) (node (node (lf 8338730055520019054755) (lf 1080963976731164726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 9298122885732774887482) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927727) (lf 1044959921273897028) (lf 7449927727) (lf 7449927727)) (lf 3408231))) (node (node (node (lf 2885902347) (lf 112159246352436) (lf 2885902347) (lf 2885902347)) (node (lf 16174686377) (lf 981886979388424238) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348821) (lf 1008926169741606996) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249001705) (lf 990879888884105236) (lf 17249001705) (lf 17249001705))) (node (node (lf 10182836929063844724740) (lf 1026932874287022156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126002723126591642) (lf 927853678659469364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556769360) (lf 1022424876948422668) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260675) (lf 1153011675298037792) (lf 3260675) (lf 3260675))) (node (node (lf 14832328845) (lf 1080989263955099748) (lf 14832328845) (lf 14832328845)) (node (lf 127007486189767) (lf 981884780365381686) (lf 127007486189767) (lf 127007486189767)) (node (lf 893027) (lf 1022424878559035428) (lf 893027) (lf 893027)) (node (lf 3162439) (lf 7231979461982978293816) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 1008918477321011276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12322920481182758551566) (lf 9371981919621785370682) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 1044959922616074328) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p28227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37541f890e106da00bc10246a9a1b21aa26c9c8110e2d1aa635b86b90d522f9c4b490d08d5343542b386b90b3e16a431a86410d521a6c6c989830af243746e3833f1af1434686889830c2a149486a857921c6159c35b86b50b52167c102802f21ca124403a836d01b20fc42628e08a1cb13bc279838d036e1022871c69b0d6e1ad432086350d720c4c6ea90e109e606d416e832aa1c3124424b832b065a045c16e50dd828e3f8606d80749b27013c026805100a6238c4c882dd0812176c32f88bf124e0c6c1de86d71046205c3de8fe1128923f60fb8d928c2b167c30a88d78ada184a30ac9830b3e23f446b82310af218524c1c59f11b315dc30948d78b3e186486e86b913060c1446c88d721a5260e86e8983130a434a47ed0dd0c6a18b434f85790aee371c19f88fca1bf027c12e50dd8d7243742b690df17ee0c0c5a750df8ada2bd6184830515e9437631a862d0d3a402e0a4869e91fb35e42d4859f0c3237ec47e80db00ea402c0268def0812346c1fd891ca1b70ddc48e50d98a0a38224aec95f12ba01d2803c74f0e15006e0289007040a0bbc00d90108e1f1c3c08087f50e5d435e386880b0f3923f66fd85a9008200ec1f88de31a1a0f7447e50d58b3e184a3a8c80b0ea1434e1408074a1a30c4c6ea50cf829201d2866cfe30c9e160435e50cb88720d4c1c450c985c20b64078813b0235431e85884b30b5a110421f8245048200c2862c15d1fd5430e14d829920e1430635a86730bda1b8a36ac6af0da942fe06d81cca14f429c37147af901a1eba3cbc7d10f2d42f63b687e38ffe1f8a36ac3130da942ee1c38550a17310cc24d4ded86ee37b285bc8170f95412e28d904aa16b197c2ed86cea167035405950b18b4a190c25950af86ee150a834c7cf20d142b62ad85fca157156430950738d723f6417f8fdb05320a6c839473f901e1cfa816d02d00b13f6635c85ab048e09247ec47738f8e1dca854c5c10c251c1e2ea8706a14f18ec17c47f18baa1b3a2c8c7f10b211c063808814a14b103c2ff50598d5e0eec2dd90588e0f1abc3e7870720d1428e0ae9090a13f173c84f50a18486427e051825c8e0f1eec36787070c3e204c35e509d90421eea834c6af093e12742c49068a1371ab436a50998bc21b527fac6b91fe9425e2f59012903f198c36947cf8d56207c41187070e02204c3de90968e071c0c3e75097893e12742c086210d7942562ea90938cc61b3a821c6b90526410a22fc47f08bd424635c829306420bea847c7bb0e0e1fdc2ff46d18bc61ab4331831f0da142362f585aca1170f3c1e58030a1131ab435e8761210f1ab432f85db0da1151e28d8546a10b147c2f783870cf2155a841c3c320b5420611482230a711fb638387ed0b2141fe28f852304091f0e38187c2a0fb1ae4365507b8b7641e635690770d7a204c38387bb103e325283bc3bd0bc21ab430f86210d9e339c24d5075902e1ef2839c3d307a200c2838c3c9078a00c2837c6cf19cf339c3de506d8b9a0962835d04f104941a631286cea0cf14842918030a0cb10447d350638cc21b3a830c81b0f1b1ffc3c6505f8bfa1bee40a88170ff10ba637d871f01510af617482bd024a0d1282ecfdd0fed416e2e79012a0b3208c38087bd103e1c1c40986bd0c42126a82bc5d520ab1ab4368505383ba0a4c10550338a3a17248094761a066207a382c7050ec1414619e82b88ebb1d74827c80d0fc1413611d82708fdf1fbc2c8504b86ee151a824c25f208f036414150318dae40c413850458b221f043ff87f0a0870c8417c50418146097a81fc42f08b91b3e35686cea07b126c1f19039a0721eea81dc81f207320843c35037847609ec13850358f7640ce41088128ebf1ffc3af50318ebe1ffc413502f81d2041a101c051040540b63fa870ea0570d2c1c55029807e088c0eb81eca04f0b1c1785025807204bc2238102a04701441128202a0431cac0aac8110e91054e0aa800d02a53a6607780ed0c910a7614f829d1d3111a623184690c91407e07c84ad0885407601e814100e940362a583ad2019406e28f854d0b594066029835107860e2280bd0130b5a1adc0b95015844a088c12c440188020d441c450138d72090c2d64f038422087c781500d80a24032808c051044e01d2807c3c70b594036103802f071911d623a846f0c91402e02983ad00e93cae79585f91e411d3e408874ea01305140e6500780a20894104477f801e001c000805906f21c24407877ea00b090c12f817f05fd400e35985c50cba1b12800c069092d1fce3c785910e061fca7ffc42f08fe11727fecfef09fd339e3808822988f10341dc83e296a710342814acd959a33941848b52959b196467386ad0b9a1acc3658c470f7a1c044118acc9ff71acc2e686590d893fe623f84fe9fef147429b4ff585f60bf4319859b0d953fce39c880b0e453fa633e8648998b1adc1e384b2959b3fa436a83191599325635685e1077a1b3c312849a988f1ab425d8cc5192a311a3bcc7050ef13fc61d7869c9fdf3f743e44c478976130c6628c470776126a7f6c6ad0f761ef438387011026208c35e857d0d9d3fae12182fc9fd3178c5664fe785260cba7f2c59110461fbe40b87ee9fc71abc7f0c43109353f7e1a583a90cb60db27eec821103d32562188c949fb712cc32382fe9fb312cc21f844100613f5e1dc837707f9) (ReplayFast.packedGroup 6 0x1c4e40887408c5320243144711900618a211fc75b047d016638980588e171c4402c47098e16016237fc70900b1005637f80148dfb1bf400a50ff86b616e432983e50126097c0f085308f7b208c40b87bd0941426635690988d7b1aac35e449f8d5e127a24dc6af09351276357849c89431abc250452b8a3214aa297c5190a5d14b628c852c8a631464298438b80a60e2a43cc6b510f11f5e35a87d6a16701348594d358b8234d2850c5cf2141006e359801aa197014c8654feb8d723faa862c6b92189414e02890528447088c10150818a3a4202817c03d205d40ae029902aa0db090c83650fd8bc2418a200c05308014036114900c840b0144102420780a2081a105c05104150e36029838c8723014c1c8438980a60e221c7c053071d1b8e35a86e28413014410443018d720c02259c6b709651b1e35986c683bf148c0ef43578a420d5a05ac04d016902e602680b88aaf147c2ab411b809e046a08ec04f0239047e027811e816f013405b40b1809a02c2059c04d0165041e01e81068233013c08c45398a3a14e229dc51d0a75155628f85548aa7147c2a945518a3e15420f6c03f03d90dae020836a86d301041b4436f80820dba1b6c04106d90dc6020837085f31ae417c42fb8d720bea17ec6b905f90bfe35c82fe8d971acc36546c98d661b22362c6b30d891b0e35986c2a16f1aac85b4d8d807e36322cfc5bd0b3d42c635b90b0a0ff014483f4fdf80823f7a045c50d092d02260588089011616b287dc38d0a420d4c32450ed8c9203ec87650f78b4e0924123864921eb10ec21e8030a1db169c8764903825e00e448150ed8b4a024483350e985b206d416e50d78bb615121c5c3510715435631786370d39378e32d851d0a721a7c1168de2a177196c2b6869ca16f1abc3568ccea04b19bc2f5851f0ace42ea803c3b9081a0ffa704c65f0cc232ba6e3ce5104ce3d32353c2ef1b8d14de32d8ff10a6d1a962f185db159d0f3e352862b0d4d02be1e780af0121380e24990f49bf704f409d86a09bdf18ec3198de38d3a1a7c0a482f09b8f0bb403a4da38ce215e4176869e9b1b017c01081ec9af3013c02882e09a9717ac46c490b8a36177c333890a902b42dc40a490b83ee15123d8c51f0f6121e633587d68fb30ef47f147bb8f76242c3ec830510f11ec62b3866d0f6134d62f586189a1b0c8c3eb4983886612723cac7ff0f29242e18487ba9207111c87648e7a17a231246fc5ab04bd231614382e50571227e01d803f04bd203e1078d9e8fc3016487480988fb300ec01f824304bd1f5e2f486e28f77227c01d803f04be090c18188de8f6b179c30947b18bce154a3cec5eb0c251cae3dd88210f9213fa386d03907bd18d6337848d0d39167e28e859e8c2b1f8440687928b3f196c2b685368037006c30a803b008216a41f8859f1215185600d803b008243542b386150d6a16a435c85b70c9a0fc431a859f1206231418990888c6b0c14473462d8ffe1f622cfcdfb1bc60f7468642e9808a0ba22a1c5db0a851226405870d00b110a686b805880371cac3168635130643542bc859f0c32185400d8da321f2159c2fa8d7908521a6c244471f80b2401c0f147178fae203440c4489867e371a214cdfb0c5a18d487c8d79019a1a8470183a3026613f4214879d0f321e6c405880f10221ed438f87170912121c22b87b1071a0d2c6f1803906b6111c69a8e09203a061c06a8d0d1a3601dc04b47b19bde012c22c8d4b027601d406c80d51a1a346c03b80a88e5718b431a898321aa15e42cf86190c2a006c6d190f90ace17d41fc8dfb1af2033487d86a11c060e8c09984fd0e560e3c87b8def01aa012c03a901d027634d43d88d4a8e5737ec70183a307f218fc31a8457090e1ed43d9880b10221e74395842b1b1a43dc23d80d5027601d26c6d02b1bc60f746868e09049e061c6c68d350552409287dd0fb092201d406a846721ed43ee1fc86b70d6a0e3c87b80d500ea125427748e391c6121a87cd0dd1fc21a823d8c0e108b2121c08687b10e6b203c39a50f5892a01d2879c7e30f813f860a28fe09b47167c2db85a9009a014c2048da30d3643cc87b90f4900b205c4028628a1ef37ec6f783fb1a3543d631f804f00a618d423d89151c0611646f750f3809e352a6d1c5a9009a167c029840900a2013c35b86b50c8218d416e90f31a96368c15a8dc69b4701446d150f3916a22c483c88c08e1f1c3c02c46a983821aa439c50f184ce116443250eda1da04043d990ef90221caa876c39f091143ae02c809521d3364c38550e781c2043200dc59f003618620aac1550e2d438618990e0a1cb0c3c5d242bb857620943b5c80d0ed5438e32a8807901a201c31450d990161ed2868c80f0e3d238e3da86a990161d2a00dd0d50ace15e44c186b50c6a1ae431686a90d42006c47182ef11fa0cac6ea48fd86260c5c5b246d78cbe176c23d83730dae41ac2a148e38af21ae414080751147238c18188a280371ad44cf90d30d6a2b5467486b9180a01a4177801b174a0cac18888fc8d5343542bc86a913061ad44cf90d90ace434403a84910d6a1adc27984ef133e16a42cf8e09098a438c204838d0696028c1f850e38d6a1ae460281b71baa43861888ad4a1a31aa435a90d9130643542bc899f0d72301434d85670c2a149435b86410c6a16a403480d9092e2b547048311098a)) (q (ReplayFast.packedGroup 6 0x48b68db8496a4570cfc7c7522980e601bc24b51b780de46da913c7211b260252912c283046208cc1e7522384620a0a8b6c4b922d948861d6838ea43f164c2d083f28e671ddc399521d9ece0cc47b042e980f60ba290dc18704bd417e2d9905ea4330e6c244521780e60a0a16fc5990b56096216bc2df0c760b5a90ac12f01c2116408743f58b9e0fd2909c37106d2125c01185751c0518a63f18628a42303dc324520f83b607b2906c0ff2417003404a42cd8cb614e2161c2cd05861922904c0e30201481e8778100a40b038408087290e6a1ffa3a0c7410e61480e1a590270aca0db2900cd930e4147fe2e485ad049a14e28e1c0ff23860432055c077015547f60728151021a47ee39c87428167020c06880b2a3f3191431b82dca3ef090c891829904ba097c8fac22b03d9417e82f86bca383422c8e051f3834a47c606d9008a3df04948ee80e50e461ce408651eda05a016439d8763021e004c1bc51eb878647a625f9156a3cf10cc2178c84a3cb15f482a51e38e2e14a28f0c0e50215477e06080bf1e0d477603d80a89c6b03340618e349d0f00d401c80371d0d476e1d18df4a3b30b1c08f51d78e161d6c2b051d580d202c2813c3a9204d474e0e881e2a3a30aa46c18d851abe35fc27e8902a39f34c41548d88a39b0db41f651cb8c9a42228e4d09b1fde140a8e3c63305fd113e217844ea38b03fc8e1d0ef0e6d47062f785aca37f178c82a51bd850e461a8ddc40d185546e610d902ca33716e48cd51b780d20a0a8dac3bb07c946ce32c869ca1ef43dc17c51b18cc21b4a8d7c0f1023546b63128589093546ae414881d21361b4c2be91a98c3e1af25e1cbc3081a2eca8d3c67706461b8a8d2c5cd0d89468e1498648a29f11f48a74fd78bc63f5a1c3c5ef0cf20e1c2a851778bc6426a408d17710221b128d0c2950409467e0628098a2eb0c8c149867722e94676218849ca3370d6c2984b1f961a103458f519984560a0a8cbd08b0b59465635e87610da5464e33c8648a297196c8a551918b1a126a8c7c083006146363368556a31741ac48551898cce07dc48590bda17a0ae28c3c51b0cce201a8c2c7111025460e2448722a30307dc7a6445f885e117a8bfc5ab04b931ee219843118f545f609e811ea2f70f0c2785179844e0822408c5930b3620428bbc62b0c6645d637185a305f145ce8778708a2e3193c8849035200945be0b49072a2db0f1c8ab516b82d245828b4c5cd0d95459e0b48ff4a2cb198423f86d31fde14028b1c24305f145861e384b9096510a62148426a2bf208c38086bca2bb16dc32686bca2b7130c3654fed88623fb28a5c66d22954556327866108fe45542805159869e0da28abc5cf01460fca8a8c657100d3fb6327881f1fda126c4119150a2ab1f2c3e487011fba1af42be86cea2a73f7424d91518b121b3a8a7c5590d3945362ac83730aa1452e2b29144a2931f0c24e51458aa215542c99081228a080a8a3c7a9103945160eb8538a2870d2c1c45141a2121034880d101103944fe2dc847f0ca610bc887c35b08960f7c3c687a6897b12f4887513d8bda19cc1d583b30aa13c767908f1d07f638ea89dc229040544e60a082f0a26f41d424d51358c9e4422899c5c50cba1b0a29bc5730a6d0d9e2e383671fed44c64028822a2271714889512f86b6429a896c087016144ae078912982760462893c65921cd449611a857aa247090c17f512184620bc288fc45d0f5e1efa88ec215091140c62dc9030a14f429c802511b904641d4802481fa0ea1c0440f511986b611fc21786530895445e37e8720a22b1cd437f51138cba3fda888c4c10d8d443e2e586c2a21b021c059510b8a52112c3d487daa21316ec35e44b78b9612dc361480b881a202a883c5bb219a441681a86bca2071e543e051018e0613fa873c5cb21af130c36150cd886643261dd849aa18f196434f50b9846615ea857c3bd0935429e22590418efa1efa81ec5bb211140c61ad85288f271e4c3d7845ca04f0d2c1c6501f8f86126a802c3bb1fc51b5e35686d69fc300cc3f04fdb8d6e431a7ebc6ad20613436357903c93071ae48024089809a0222410cd792191207e35590cc8a6f147429b48178cca42ba408c6b5214d203635c8fda901717747eb48098a36435a401c6b51a191ffe02390e68a87146c2a147fd84623f823fac6ad13051fae35790b88fd304ec81347dd8b9e41023eac6ad103d1f46231901e8a53146429440ff806a03fa0f1c03703c50d7e01c835e86bb00e41ae436180720d8204ac0330129025e0198096813300cc04c410f808e043a086c0470219044602381108217011c08540a7808a029a055c045015502a602280a8815b011405641fb809207ea0fcc04903f107fe02481fe820700d408141e5806e07920fec04903f9040601a810086f7012c1bd437980960de2369c6ad0da5151628d85448f13205c3c447c7902e1f52388c8210e211ee641087dc8f5720843d540158fea00523a9c7f50ea51c6e3fa871a8e4b1fd4392479f8fea1e7a3c1c7f50f051e0640587e88eb3202c3ac473990161ce2396c80b0e591dee40587808edf1dec3b747a98fa21ea23c7c7d10f1d16463ff85908f4b1ffc3fe4765901a1d923bec80d0f491dde3bb877c8f431ddc3dc47858eee1e823b1c7770f091d6e3e387ea8eab1f1c3b147418f8e1d5237ec8110df9) (ReplayFast.packedGroup 6 0xdbc96b85a7113e190c322817f013e026c0c3824f2246353c8e8831b20ce03ec0f2823102760454178431b8a3a14841b788871126226c447929310fd0796958812b0a3a14841b7804f20ce037c07f872f0ea64ad418d833f03ca35f218dc5170a3a147c34a8ae125b62bcc5a28b4d168e2ca459d86b106360a3c84386630ca610c489852db867e4b666de84fd1b7d2b8628e852106de2b8456d8ae315ae4a4c56f52b5809e419c322863705b2044c19651d18c8a169c44f86430a3e148c0289015040e419c07d81158226045427941e59b86221410d81e49a4b4ad46be82a91a49353e12792b51a9e488c6924d4fa56a06ec1548d4f1afa038c34c91d0a5af169c44f86370c86191428e85230c5e097412c817f0136061c950929503da3634351807300de419c24b846b01f54b4e05f8d148e631cc42e6862f25a61b2a96acfdd0da54b4e2d381850ee54b462fc8d6ea59b347c0978d708e63173431786c50b4e1b2c2618731030e1dca398c5a70e6205fc3b9c25f25760972398cd1f0a3a14841b78d6b1a9a062407192d11abe0aa43988d650d2e1a646ba928925991cc615485a70a3e148c096821901fe1cbc39887530ee64b141758d61055e405410352d1849e358c950833d1ac94b3e1ee80c901314b362938b2aa5970a9409680fea593048c070810aa58f1c640de8488a5671e943e052b1867e34926c4d2b11bbe0e746fa480fa566203c6c452c58552474a961c133025634b2960c0d1010602c295fc0c5257b01e404a52bb8a3a148c8fa52b9819e030468a52b7856a2b6a95ac2a505463482959c21b042a35ea958c3a507423762957c1d10e3d1dd639687748207040c38452ad818a0334681520da1de4832081d0ef02054aae1f5836ea55337d427e8dfe9b5b020c05a42678bf2099a6c7cd8f1b5a08446cf4d8f843e08546c7427d875609f2953cd2d09fa34aa952c0e312054a8e05e902c82ab031403c809502aa0702950c51d0a46197294fc12502194a7602580471a814a6e6b992999be613f46fe52958a3a148c11781eca21716e41ad910aa527106c1ad8dd8a51b37842238e00a51335ac2238d70a01b0a0430c4d1b8a3a14841b6454f8a3a147c89290b90a9d34663ad870a84fb147c29084670719099e133827c91cf199c18a890b03ee239a649ce011bf213f46bb49358a3a147c6498c9d0ab63262448c51d0a3e018402f857a910b35f42938db88cbb08b40f6454f9aee37141a18db08a9b08941024479846a0bc2239c51d0a3e01c4037857a859f1974365416782ce058c01840f3808e03cc718411d8b923fda079c0491c8604741658e4d01e6012c72b902f1c5611cc72f8fdf0cb61a3c7299029059e398a239d02f1c560124721811d059639340798479088e11cc72944798092390c44282a71c7a196c814447381e6012c7ef8e56823b012c72b847702390b561a5836c823b03cc0248e430096395c8068e6305aa397c23c807100e6047401580e908e6081a23cc2d51cbe012c72b80491c8640347318479252a047223cc0f30096395c016802b01d20e34239ce2b0096395c0248e430a9a18ac7ef865b2512394c71e84470a4e24d216ac04b1cae0124721900d1cc603cc09e811d01d23f7c349865b1c56394c7269029059f38f41538527112103ce0248e430096395c68d8d1901e604f423683ab059e0474016923d0a9e0e32167c04f05aa0b3c165869f0a9643ea079c4791c760124721804b1cae4a4c94680491c86012c72b8d1b1a324a64016802b01e6081c239807307194a6609c80491c86012c72b8d1b1a32047408c8473033a07747288207044a089c72483371c994a4e02492931c854a462f5828288f3012c72b8d1b1a324a6423992910096395c024928d1c8511ce23984790c914a660248e432532012c72b82cf03ba4a341035299844a089c72483431c994a5e3a490ef01fd4a460248e430096395c949900d25224a5609d83cea5270b5416586a0a5230474806802b079e4a3e1138206a51b152c2a7869ca05f04dc817528b844a08cc2aa528983da40a41178552a50f0a6412382f8a50b155c89d8550a507106c2088a88a503173c12f527f81b20fc293ec6830d1a1922839c169097241ca294c35b0a5149ee3319054a4f300ac0f652778bce159c3095275835e13d2939c7250e8949c633882da8c3b10cc81a461b8c3a164c30d48178a36205a937c647094612b47ec8300a06b1af481a90ae8e571cac857526d8056080a935c6590dca12da934cf071e2a0cdc787526790361e942fd5265895a41ca931c671234549862e4825ca4bf0ee41fe51a38d72468a92ec29305f11ed62b187b4a4b718b43e045298a520f7c92cc78f0fb53fc61b883b11fe1495e1d88370a4ab1594351525386ee43f4413879507f949461ac83dea49f1e3c400524d8baa16d420d85faa497075c10147c78f8e1fe2924cfdd20a9491e31c86a2a48b057489152438c9e1af2920c5790f7601d2342c68f0d0a19220fcc26d03f148fe15381e2a47b03d40798648a477004c00683fb01520de4393c7630e4d48e60cd80b0a46348c437f52378b2616841f843f7a31a15ea1f7c3f70b320fba91ac29505e148ce14c824705fd48c639a810a8eab0314019804701c21c3a13ec70b0eaa09f25b3c31906220c545b3522f80e601b42fa828286bb0d743bbc7770e39))) (q (q (ReplayFast.packedGroup 6 0xc29e5c67b0aa94f1e2eb93c6a7930db41f753c7881e17ea3aec665100d1516138875d0a894f1625f93c38146487a9bfc4bf26fd4f062f686730aa54efe11b8590a77b03ac08353bb875e0da246fc59911bd4ee601f803b04ad4ede0168172a76b48440b953b386820ccc78b500f8b82403a9d8c3411ebd4e7e37b86ed273d4ebe0788254a75b2e8413d8a76a757294413d89b48eeb12fc051819286171dd418550a58bae42929d4ca4d13c207dc4da539f8a0e4e7a9d3c51b0cce07dc8f6539f8de64e7c9d353a18ca60d6c9d093a388624e8a9d3c6f304860bfc14d829316ba2e9417293a7020e4d8c09f8f11068246dc7af53a7831a071c52a53a58c5a1e3487f53a3877612829b7d04726dd1f1e3e385fca743496c298539f82ba29529cec5930b420fb21a6c34d06dd4e6e1d7836ca73317642fe53978cda154a29dc34d06d114e629c853b07520d2c2e38368a72b050c083438580a60e140185393844e08129c8d2850b420d5a1aac35508854e3e4db831513c54e360ae82fca717278418a89b4a7131bb452a538785260c841805137a0c610cc89b8822a70b1fb43fb53838b8618629c0c2b904e21d7c3b6411b81d2046a9bfc0a3038e063a295c5b70c9a14aa99ec5d926794d7e10081de87eb0f1c05183f486a700bc1a9935ea6fb170c9bdc24304b14de637693778cd61b8a80ac2430b8640529bac24324b94dce1d68388a15b09ec8565371896a45ba84bc5c3079a425a940c16905260bfa8fac5cf250247d412e536fa36e0a0c08381cb03254db62dc85b118414dae1499122a48315dc9205213875e484a8e0c51f238143de35c90f68daf146c36b4fe58d5a3f92047c5a9011d457e2d9915e800b0e640025207825e481a18dc05f063540860959020a3ff14748ff50fb80a643ea686c3bb1a194cf62d9933c8d53039435441fd842a07f29b4c125038148ee061923a8eab04943aa52538bc2494a932c4a324c9429e21890a6a25f194c897535f8bda4d7a93dc5d524f51b9e2df86e6a5cf04b497352f981864be29b3c0c7012d4bde1d092f6a5ff0ea497f52e982524ba2962c20f25894d960958100a47f086491f52038762480a167c5c7059d4d4e1179352a3a7083c8e947318b2a1cc29b1c141020d205e2ee88168f6b16f43da40ab817a02aa8efc0c323bd38d60678e34a3b304ec8ec48098cbe20223ffc1230ffd150e32f85428fa30d3c3e848038cee200a25ec6f3097903ce02280f285ab0ea416a4dad81a236b29b0c3af1a35450e1d491428037165c00d422383ae088a815c3a920554d7e33992849fcb146c7f29086811f48440478172a6bb0c8c92e515fa2be49ea861d0712186058417f4c8d8b5e4d7464585b10b6a16cc6448c1b191a0b3e26182cea6bb4d549adcc8d06122ca29acc30316511b9e37386c8a6af07140e18074a6ab1bc47fd52918cf6155a867c231219d47b6402876905711dde33c8554800b012c22c91ed000a000c39d810e86bf011c0948488813301cc036929080af19b42a8405580ae015404c877706bd44360d6910ca6a714d40f653518b86185a9a7c0d522594d360118368a697164c2d18258a693023c04685aca68f119c27853458bd60f0c2e085ac82e305c401846758cea1f5a9a1d12320264d060b2816120cd4cfe1dc83dea67b09ec2fe44bd8cb212f299dc6310c721a8298bd1dd01ca4c5a99cc5d904e517162e282cea66f419c7ef834b0c920a6401853358bce185a999c73f0e514cc623b811a84ab04ec1638118849b0954126532f9b264c2a908c0f924214cb603b932c83fb09b40fe532d817a025a995c039073a40b2994c3f923b94c9e1d58074a64b13f40e052f980f64be2991c033019a049402387092643364c95f531f8d0e1a4c74c531d8a1e073298dc3d7012d460e8c191dca63340b4130c74d038107f62a081fc81170eac0a384670115095e12b859b04c1093612685aca62f3fcc0855207890a481c3d95297a52e070298ac3b106d9047608e81eca62704ec178531180ee0252987c34b07520da2986c3af092d4bce06492f2a61701e404b46a9824a1aa40865309828e034c0e6530783320732982c077017a02a2981d23d023521e63758878a5e30eac1c442c985920afc324485590ae215403a52198096486200cc019003e01d200bc017003a01d20d4c1a925e148366c9920ca60319bc336838ca5ff0d2c813838925fb17bc2a9520982564822978c46b25e14bee13680a6a5f30fec054470f806a1c3a97bc3490a820dea97ac1ab22594bce1ee8096a01b170c80652f1827a46ba977c7450e36025a976c5bd0f394bae80184c4a5d3116408652e781c60a9c07f45338a6640a2972c13d08d6046a971c02f00560db40388106a5c301b4035836d25bf00bc0f652dd806e04a402383a7237111c623880f502354b6e2028388a00301b480052d7846a08b429c520582464812002c783205a00141bc50218382408408052b5875210148a152b180f6029a949c4591a9147be80a82049b4b0cfc1a08da49b6f0cfc19a8db6a3a3021c8334d7d817e47ba3b9cd5909fa355a398c5a70ee5045639885cd0c5e1b1437286f10de6169c36584c309764b5c08a92bb04bd353e027805123f12b86206872b88621caa28bc43108221caa18dc05b050507960f289f5061e278a0f2c313062e274a08ac51d0a42) (ReplayFast.packedGroup 6 0x2ffa86bc6c317b619845e684cd1fda2f8a5b1cfdd0d862f6c330948095031bdc85d46c38d86134c5f546c3a4a21b0c23e8bcd290a52245fe86590fb22b8484e8bb10f92172ca198bfb0de2435a361cbcd290a13ac5ff86c308722f8c3ec87c31052426418c8a808d872f34a42948917fa19bc2758bff0cb251ec26f8be3077a1f64a4587c10f861e5441486cf0cc62d8c08b847b06e60ff420886c2a9172f34a42948917fa19bc2758bff28f60ef43ec87c10f861e5441486cf0cc62d8c08b847b06e60ff420684c317611b0e5fd85bf0de21b0aa44c30915ed521e1438657100952162748bc0a907426c40f8822a903506c540547f8c9e2f32928c4df17c51e262ac87f922261e24928547d8c421af2a3dca810bc613ac5ff54798bc62a02957c20f255d029e03b80a6a47b4c7c0834119823e0464337923ca8ef0ebc020804d01aa433aa3acf791d26111c7b64f259e363c942238e82a8e70a6c180547186763e22a37d1a50c664e7aa05d4510976502aa36c0150e8a053aa35c5d720bd4e7e9cf9162a8d317ac8545467886642baa32c52b0e2e4572a31c0e10e1d51861dd8590a01f1adc807523b872e48ea2b1c5bd0ac5517e3309430a3271adc8c9519b8ca6466a2a3c65f0a8d4d7e2e0940682d7169c0b550318ca640c214ac29526bd51760ed865ca8a312ec0b482ff0c6651444065231809248c299bc053266d516e5598acf06ee2a82a2cc5b928a5515e2e686c8a7fb19cc9fe545587e60fbc90f83c5262a42a229cc2230a714f8e06593e2a8a70d6c99f47f387721fca99fc40d267d51462cc86caa89f1e942eb84110bf547f603d91fca89b0d642ac9112a387048c07091c2a14b16d4852544b89821b22a24c34b06d5511e2f58408a88b189c8645443882217faa20c41b0b6a17faa1fc5d50bf5497e206925e8ac7179c2b151978bd6465aa1ec76306f54fce2ac93f2a87714642dc86b10bc608ec2c854399fba4262607c4110836303aa1bc41b15fd50360a6940ca237446c82a5435a82250c27f9cff3256150ce20884fea863178482a542d8bc61784550462981d64e522b4c51b0c52242a2a8c7e312150e062b486790bce0e042a8507186e60ff22e3c5c720e250b4018526184864982a16c36507d94926218857ea327147c8c94819803e50b22bfc8190afe161492486bca85f16cc35e542d80ba041a8adc5cb22b50e0e1c1835698d717542f08c6aa3cb013c02681b8a28b3fdc9879144a32710e48c9514d877217ec8a683fca2bf17548af48198d5620144038823103247923fac7f52857339c83154158baa418a5e3c6af0d9e2094a0a88228cf719ec5e35429900e1efc24d47ed8bca0ee43f653ed877a4fb2a13c677284b1b8c2f884f0a847168c12e51e5a3ca1af22a3c5db0a8d0fd625c83f4a84316c42c8541f86de0ed2363c6c7160d50761498ff582d2448a14bc295052d1b1e5a4840f163104de0b484bb1fea1b7436386310c6605a425d82ff0b5612ca08dc1370235506e18c91be9fcb176c7f25419a2361b4a9dfd0a313fd43fe3c6862d0a3216e49df90fea0df41bc802540f8f864012579d40f15e60c245f74ea59d4a3f4c2238fbaa82f339c3ec52458b96130c365863324894e7e9cf9122a82b201c8c8d0752321504e2f58616a4934924409541199ce42baa07c30506062d2a1d8c3b11a355036051818ea42f01b490b540b82d23f62a04c677064e1f5a2b1c5630c2d501e1e183f0a80b0f0c8ab54038b7630ea9efc0e102464f7a88ad115021950060ae89c4a7ff051c0e6535d84864d729fec5ed0aa14e6613d9398a7f70ebc1b847f38fe64cfa9fbc35b08954fae13d85d90bfd4f5619290c4a70f15641c3524f87c6493c2ff512f886244ba0f3c27b0bb2423a0b6c6f703cd05ae31b829306424e1c0b68d7902d6419a9cfc15d065d4e3e1828c0283cf079c9cf86ed23d30c245ad4bc78bde15420f3c1e7060a4e7a4fac13302a91d76217875c83cf2f1c26681e70dda27d25e3c1e70dda2fa49cf864f0b661af4409909d03ce1bb44fa87d909ae2f1a0f3d1e903cd3d7e7b28f5ea3d31bb48f4536f874a4c62923cb97062a2afa8f4c30d218a4dd49c741e78dda079c9cf85070b6647a45f484cd09924f545e3832d27d547a632786bd102642748028fe3176e0edc8ab496b8c62491a0f3d3f70a1e141c37681e7048605a44069233031e448c1e383d307a200ec14d89110061079e9fb850f0a0e1bb412191e912da25ac61c91572142028c3ba87dd2186063c07581e726dd47a69cf864f0b661af4409909d1fc60edc8f493f986122c429fbd39f0c9e16cc35e8813213a40142878507273e1bb49f781692246063414d803d020e01749b853f586b64cfa9f9c35902390ba6061842505d21e629f8c6330c761a8a9ead3d5176d4fbe1848b42a7db17942c853eb881e3e929f4c05100a6155a9f3c2f306514f961b98546a7a70eec1f14f65a7a63d929f1c41f018a17fc2c483e2a7c30cdc1a18f16a7bf471408553dd81c603fa94bc0e302564a5a9edc0350072114a9eac3c723d11d7628d875ca73f1bcc9cf86ed27aa4f661818b5ca7af103c99f47c78ca616d43e390308bef0d6c3298519077616d4316878d0b2240c42fb83dea7ab1bcc60253d386723c229e8c5e726a1496692c91b4a79f146c2ee8590a79b10e43244297852e)) (q (ReplayFast.packedGroup 6 0x1bc449a4da19182264c0fb8872926b4a846d091cf126a53628e7d28d1bbe36842d385950d3238146ff921b239e34c42238b32a5134a2468f4da1aa0e147c0b585230462081c946851d1c1637846c58da10a4e337c5cf81f71595541e946851d1c1637846c58db10a4e338413d8acaa51b05ac11a928d08e60bc2a82c5a70b2a097aa7fcd33254a3572946c6970d364a3431b859d0b4a190c28f804f009a014c4c9840908f624a46f68958a51b1a5c28f816b0a4608d41038da1251a541434b869b0a3a148498a94feaa0b15dc34b82350b3a403480e528d846a05ac946806980d20bc2a81c1af05fd4a3628f816b0aee08d480e928d193207dc5c3528d8d2e1a6c28e8521262a4a32a80c1a1201153fe9468aac82d704540b5519f9b26467a9a1c3050b3a1694322859515fa22ac9a1528da51a34caa7ed3d9180953e62ca85a729f153ee1779240a9f34a8412f425b8b4e165412d54f78136097aa7ac5950b4e0962a79c229040953c6035806f0399434e01f822b21a511b628f852108da0e32a77c0db29b535ee6bd85271b2953b628f85230a9905ae0b5859529de1eeca7654ef861222aaa76c16b0b3a16943228595268653ae182830915f953a62ce85950c2547e628f85230a9a47e20b5cb5d29c226740b58a54a163148c29090b0a9cf06cc97254e58bb2174c56854e38b3a1694322859516ba4d0ca70c3031809537e64f94dd86122cca033c06700c218dc32186450c7a18bc0c1817921d9536e0ce81cca9b3045437c54d78c6e190c322863d0c5e06740cb90eca9ab147428f94d380da01ac2bd54d1a52a0962858c1672161533e2fc8db09b4b36946b2833d1ac54b466ba92d11ac553362ce85a50c8a16549a154cb82da3272a64cd870a4e3772a63c5a50a3a165429083f306dd53161818b5aa987169c2ca92a104b1530635083b32171474607891d0a97f1a84a5ec3b30af524d60b68934a36712348d950798b6641e22a3d0b520d6151aa5dcf2929733f4c27e8fcea96f1a4c2344fe9852e3fa2a5ac5770af201d2a59c1f710b952c6030805d092d52be2f58053009a52b61e18408a4a70ee4929544f8b6e42d42ad944f104d19ce2f6867327d152ae2f585990c254c9e2b38056a0a300b41c4504d844e080a490c663062e23123f2c923124200c229cc65b0aca14e23b7c053264d1c162f2828f061e19a40fb94210fca1c143b79051209952a60b48feaa94f0ef43f590f3a1e65082a1ec657237909d6a1e805884df09d42c5826ea94b0b948f651c78b9a090c8e386caa913522441354218cca412a8a8c43122a10f9e28c942087c30f9c2c083e0998b33144094717a26a1c5c8cd5373a18208122a9c5570aa60d449b954a38532091c180504b8bba412aa50c0850061472e2db91caa79b1adc9e6549f8fc6151aa4ec41b0b6a4faa29cc6730bda4ff429c85528fe714643f9549b8016078a957c049255d52662f490a8976316dc2068bb0a92f15443e0549582ba2892a49c5e72509478e2db91e322b952462db9034a2a7454c818548f860a2f4aa46c37327f9454e38b9134998b3f74368416f82de331284ed09d22a5522e3ec8ce71a3152263169030a90b17542f18aa88fab0c5c3ea54818bc60c6484d547f8ec2426a227c47f089d43fe1dd85e10fb243fc3e04fe39fc651e63e191aaa7db08ec9f647f386b616e43f95433885e50ca8b0c15f22c15156218835b08a547160708123238950ce23f844a8fe710343f94beb877610c42dc835b0d5a14644f79005225e1f043df862d0f1a16443be903107ca0f7c2ed845304360e94064812f17d549661ad9259233544fe2d8835b227e44d2386c5b106b60eec802841b0e194f5e3308feca76b175484d48158822490c40a8ff8a4d746dc85f46c38d86442289fd06127ad40d62189034a20b16cc921460d8c1a16b286fc4bf0146435e2e79454a0c7034c0584d198bc21b3a5f9c3bd17e52ffe82e905497fb10341dc913e97f717a446b4beb9a32157a4f7d00524b6466a25bc4b713dd2f8e1d5838c97b709ec8524bcd8b76189430f910521912f0682c91ab0da61f0c31290c891af16f446b4bb18c9a1af440a850296c7170c86f46fba6924ed2361c6fb27d512f61fd8ec8896f2d8c25b8beb0d8612f45d846c3979a2f8c1dd84b717d61b0c5ed84d909ae2ffc5e08bf38bc244da5e6c4b7099a2faa25bc6c317b612dc5e68bc109da138c5ff8be3077651e489b4bcd896e1b0c5ed8bf317c6433484e87c917992fce25b86c317b613945ff90fd10521c0c5e6cbcd0dcf10347fc44b797621b9c84e84b717f61b0c5ed8fdd282a2ffc5b1926b17c62f342768bf2896f1b9c7ee909d16c62ec43618bdb179a196437884b717c61f643f58bc10b12418c2768bfe97e71f645e046e78dce2ec2073c0e705162bde1df83c128d91b9e3618bdb179a11fc21787c90f462d8c2e58af708960d642618bf317c613fc1f683b707861fac5e087c3082220a45fd90fd0dce2ffa5f9cb630986172c1e383ec95ef195c57b4b638d862f6c5fe90d717d62fcc5ff8661179a10bc3278fed08fe2f8c5b187a31026112c884835907ea2ec25b1cbf316c62ffa928c4110b6613fc40a86bc97e72ff4335943317f61baca0492510b5e16dc5f9947b8ada378aa19c5b324a31b0c5ed84ed09ca2f045f1843328fe40d286bd0d709b2) (ReplayFast.packedGroup 6 0x2428e871d1aa60b546b64a9d82b2538a4cec51d05aa379238ec0090e3a35bc4ce8a9b8302060ca63499d876237d41cd85a506e6167405284090a3e34ac69f8dcb163a051454d80db133a4a646cc826d153926760209011133a0ebc15782cb1be2350c90a87371b26372254dcdcb1bea167428e85950a3e185c6d4826915362a742ad8a9e963b372c2d283730b3a02942048dbd163a0cdc6d44b1d9b7a34ac02086370a3e18bc95d8d83054e2c74440928f044a1a8c1d790dc9a7f34ac2d2859d014a102428f85231bae153494c8d3f1b7a4aec6c182a7163934fe28f891f01b6010428e852106de37cc69f84bf29ae40226ebc0351bea01140528da92572087c9b08df1025e122438c8dc98a3a14841b78df307ae0fac9968d029b734d846d3c6370c5e1a8a6cac12328c535fe09c94da9a430b2c690471d80120e5c6a98d730762030c28e85211a360dbc1eb83eb19e601dc04b871d0f0a109c2fa921725a1354e6a980089a8f37f422c8d469ad710bc2294d538a3a148469f836f014a531c25f8d1b00e2019c2d3909f033e42fa69fc5a5030a349e8ab8d138a3a14841b74cff8dba13d2455ce0b299e37e23d0c51d05a91cf62878df881e319348f140eb809e03c413340b7821a1cf43d08486807b13ec0e040098012349c01e845701d6376c05b84771bae0e646ee817d0306061c6a98d6b19fe04cc95f871921b2121c27e8dd8914f18dc3218751809e014c23d471f81ca0432075c03d08d602da01ec0091a4e00f408d80b79a7e37740048d2702fa060c6a980b71ad500f601e819f036a35ac19a8dc8807b34fc01e871f1aa500f60048d27007a18dc32280eb0022056c0d790671a2637240288d791b2a537c15b885a8e3f0024693871f0306377238fcd6b016e3772236c04d231d02de09280e50012349c0c38cff00f24afc38c87150e721d4439f810b029e0abc181833f29d236e46ca92a123a635fa04ac0e920cd00fe07494e680230134455400b9b264af2004c009016e36e410e82191b4e4aec6bf40099bb202dc6dc812d001234fc070801101fe1cbc0058753019e418c6d38d9523f22672008c0b7054a36e2005c0e1008e376405b8db9025a00d428f85210e521cbc39a902d072636241cb8dd7071a115c08782af056a229c6ca40099bb202dc6dc812d006a11b4005872f012a002468980450e121d3c01f8d7f054e03fc00881e284cf148c290803b294100fe6ec809508da002468980b72576369c0228db9025a00d428e9029252a36541338dde8013002c397804f016e36e409680091afe00fc8e88d5301c60a9407f400980161cbc6ec809508da02dc6dc812d006a0a9c07f800900221c7a04ac0bb018603240668d1319fe35ac0419238801737643a9800b019e418c6d394ed1b29002e01a8dd908da02dc6dc812d205a002c00387530e36377491f80951afe33fc95d81851b4911b61c983a3072e11b46ed475787f20de20fdc0e329ed02de0fd8d95016e1d3c9508756a0c7376406780c91b4e33fc1278757a58a35fa0fdc22720fd02de39b80b72a1e348205bc0351b2a012405b81fb1a7e048c86987570e12376406780cd1b4e35ac118928c9bc3115c3ff47578eae37626c0c0bd014d1d5e1d18d890d36376a0fdc1fb1b9202dc3ab86dd1bc11d5e0da832e83f707ec1998da683fb066c0e641fb846204ec17880b79b2a02dca8641f981921c2205bc2c71b920abc3ab80b7025604bc6b58ddb0116067c9728dd7004a07e434d8dde83f307f48318d12816f0b1c6e482af0eae00d46c090d3224a377c05b81d1254235fa05bc1f903f6344c2a081b3016e10146eb51259b020b1c6e4813b055e01243ab8235254235fc0e881f91a2606cc0588083002e33fc1c995090e11434e10a950b1bbd360609d804f0a3a147c0368d81041e084410a8d7f1b4e377c86991249b0302ec02487091b02377c34d8ddb07463762a86c2af0e6e5432a87c2cb055e54369648d3eaa171a5c6f05509819237626c0c3931b020e6c236c46d1bad541e11986110af553de09580fea9d334844ce8db90686369aa71c15b20cd29ae18b8a6aa9bf147c291826d04163652a60c5a70b2a53da9a1c6370c5e1a7c3508143296946162e9905e9a9318dc28e851f0c5e530434f499d8a3e148c1128206915700f42918521010e03ac01848a78a3e148c114820682d705ac28e88a7003e01746c688ab020e3492453c115114e2674a7148a78612229a6a0cd3b1a9215046a0489f886619a48c2416b82d6334444f5299a51e379244fcd1b113d476e8ed83a7074a37c28edd1db1bfd4a3e6fa85411b314a360a282f0a4370f5c1b751cf80e2346a6c0c3a1074e376a690c51f0a464a3a668c07100e60bc249acdd70a4e360244fd28d0c6e18bc90d869d254224d48e7921b113e1474a828187030253246b9929919a124d649a86f12436227c28e92a129be53a46908d7f1a4e0aa45ae88a7914e4d0a690c5271a4153a6671830916a134866c284471a41536667f8d05088e33ba8e7c9350dee473a90dc699239f24d494694e8913f4a347058699239e05ac44f807105e1473e2d38595045a08c412c489fa51a377c6ff8935239e147c0b58523040e4a346cf94d90b4e165444f921b028234c42238c9f299a523aa6cc16b0a3e368290dc5950b4e227c2ce807505024d428e7d28d1c16)))) (q (q (q (ReplayFast.packedGroup 6 0x1943dd8d109a43196468ec6f32221346e2d883190bc642b482e908691c7238c0e047bba6aa1eea68ac8131fba4ed2689c5e7264d1eee2e187ba9a230a0c9dc4d0f8b820fc2684c1f7124134161438b1c9a07209c3d2943e9a0317542fe46c98b7e1b225f5c65317d533ee0238d9499f3417484a4cf78cda159c34e4cf58c9a4422679c31722bd33c61dd913699df18943f84ced8836499a58ec51921c526761548efa926b193c2d99034910b16cc40a480f86ee40fa053c077017a489c05347e18ca6442a364c6f10d911e862d990888f0b1304a2b47418de646ca38ec051009e191c31c82e08ad30ea4a24452980660114951446da47e1d0497342a781864caa0cdc6670ad104fe2dc8528807704fc041803b0302061c6b9403b827e066c0bb808300760a9a0cdc13f0106190c32280fb03360a9c321864501f604fc0c2846d0336061468b446d818637ca153cd11018635ba01dc13f007602ec3218645009a066c07d8a9d2259066e01d85230a4211b20cac447240d04fe3c2819b032a031c05e80c9010602ec0048d6f1a8634546d48df129da36643d08dbd23f20ad438e813f1a564aec2238d83054e2b6a3d0c1450e391e160ca80c9017a34540418d6f028e066c05d871c8e7b00241ac85271af6221415a8d388337065406480830e7a35ba0cac195010633cc0cd8ced0346340c0678cf929da33dc3d087850a12341a3d0ccef19e200241ac8145028e4aec67d91f929b233d415392b68f0b020c67980bb0399066e0618d02832b020c67981831a0d020e95680cd033602ec04183351b95020e04181948eff00241ac89350a8235ea3abc34906f110ae071902087630e5c8164011873640b2004c00926c200241d88010812b363c127880e802300446d380950022083483f4095a542203a020c0d525e900466d38009163a476c00880410a3a14842158df10eae4aac9508d0502fa35649918d45298202523abc42b0f42379c3ab80111be203346ff92c31a5a00d490c8d568eaf002428e82d51b4e0b8c6dc8d63085634140088df1019a476c6908d1307ae1d5c6ac92c726151d5e58e91db085636e46828da705c6358c6908d1307ae00446f880cd02fa4b0c3f0442b802210ac0df80110856369c00491db0f42348468481330a3a14843bf80350e1201646c990ef0ec60dbc0048b1d0f42004427e8de509f604cc02086370c860f5c1f58d03133a025c99684a7001a003c68a9365009a47440d6847f08f61d5c278477f802210ac27e8da700122c748ed87a11a4204cc171851d0a424aac1b78d531ac6340c1eb932f0e1110ae004851d0a42486c0048b1d002214742908dbb163a00248ed8da71a121e843bf8d21002204cc1718dbf1aea358c680870900b2364c3c2930b085634a40be8d548857343c68d8d5302fa01b4039842b0bea17e41418d509a1f0fe46958d1d08560fec2fc8d0f1a4603548864d019a42004409982e31ac601643c28d009aeb35d40044dbfa3b6369c3d08d21002204cc01a84891aaf1d2c6ab4d019a06340421583fb0bea17e46768cf901aa488a6abc1c100211dfe690801102660b8c00480410a3a148468d836f00c20fac9568d630e1201646c98785084a3794681930b1aae025c996877f1a2a11648e88d429ac700dc0198d629a43351c690929c9b774aac9564d098012147416a80111bea0334954813323b637ac0258db91a1200cc98c4db980122c746bac51d0a424aaa6b6c0e30e1d354e695817d1aad1e863d08008933b004400480c50ee6267403c80330a3a148490c87191aa5358e67a92a119f5025602780949a9b04cc0928d449a8f012c0248d969a7f351c6f44d139a26002258ecb1d0011349e0988dbe9a3f0cfc6dd419b819a4b4a0cac1b70161019e6ff92931bd50046004819b0022019c68f81950302531a0cac0d30082473ca6381952639347e008819b0a2600240338d1b00e2034c38ec1a30399019e008819b0e3a002468b8513030a346c036807100ce067c0e640118e3a002428e85211a224c54008425b8a3a147ca8340119aea349c6af821b006e35bc1d2825b26c235c469f8d63019e00441af8d1e802300446a687191ae6147429092ab06de33cc1eb807926cd34fe2908d6f1a7e0324679851d255635ca69fcd271abe53b46b0825b26c235c40088d751ade0e9410d8037009a010429185211a7e33cc041803101be03a469b812924620abc15a8d65046244e269fcd61009235346ba8d6f074a357c10d80370a3a148403c8d3f0e12364c6a9d31b06dd34fe9b08d710252347e8178d3684b735d46b783a51a3e34fc67980c904b6354c096812f1aca51dc6b84d539a4e357ca768d61009235d410d80370082147429087091b26354c6a6921b2615354ea768d6101aa01342918521010e47440188d3701be48c415b92f51acd096e69f8d2704b534fe02685210a460104041803101a2190c32280b103662a7407d4d27a54236e258ec5a51a4d2a6e11a901c832b148c290804d010606520cdc00926c22a6a0cac0310c8619140cd819501f52a6e00483b121a91c76004851d0a421c7458e931526c22a6c28790d49537002468d85210a3a4c54038806d00c24d841b780a500122a6c02086370c5e1a8c31b86430c8a18f431790091a7e067c87680fb013a419a69fca9d03992c7628f83f9205635b41fd8d6e8e3b) (ReplayFast.packedGroup 6 0x1a82437c3091106193c9099147285d1f4e8fc830911051ee611682f08d93114418483050d92222a3d5c40f0d851b26416917d10ed114669084508a8f0c5ca1a452d89821b22228c4510a5914be140861a88a3250c2468955085e11f401c80350a5e1144412452f8f4e151c29789248a8f1e9c24689550cca250c23e83770a8e25843d187ab207d151e2a3894288a31df422885478cae2272296c7a70a5a151c4a14767a246404c14d908a8a8f151c26789548a8f14bc412877d007200d444e86571ad514be26a90b5133514b63d389252432255429688bd128614bc3b382ad113914be33287e3209607dc43742ad806e00d417282870cae0ab2296c9250f4e14b490c895506ee1994903851b0ce22274297865b0d3a1bb44cd86ad21fa209441185470f5e07bc4a1842f0cae1184402830302120a1446e82e10642213a297c665006600dc4c0855b132a1bdc4a1852f0f7224247278967099643f44cd47b9a932266ca0d886e8a5f250c4c08037104e18b48cd90df121114b690389250f4e00dc01c852f132a1f4c4c085b10f7214b23e9c7a7124a481c32d87d30dda48523e9c52f132a18d434e89550cd619c440b899b117a413c41290948a5f1bdc29789810cb62fec85d8635133619c44aa88bd102e0c5c871452f8a5e1ee63e987b9102e255490cc4d3109d14be01b80390a5e194c4a152078ab224943d39207242b266c42784d312aa41ae40b906b21f9481e26c884ea2073a649ca4e1f8ada4bb2708c2e3079d263618f910292c300e401a847d091a114421789548f4f1e9c4b09207131a262625d89398b9a372a44ac4c30b96372a3d3c8950f4e240618184b68f4f481c4c68243006600e401a88950f4e240405184c3059e384470f92e323e91e9e903898d127210c432b93db0f4e1e34019803907760f942da93551311484e21893daa40f0c2444a51f98c9e10c49ed87a70f1a00cc01c85bb236914c601b80390c9a14c28f1c309060a2ba28edc0e5029d474e15a93dea3a308b43f451cfa58a0aa43a9872f1bb1473633283770bba0ef4219879307f9018e0319342953b018c54e51c180c64d028dcc063299942c603190b0a367018ca5a51a180c64d5a3b7c0630edd3fa60318fe8a2df018c8b7519780c6502a8c7c063232d171e03185c6852f018c14b438580c60e128bec06326e1430e03190c2a19f018c867515180c64cda839c06320e5059e0318166a29b018c937513980c64992892c0632425444603191c0a1ef018c87b50f580c643d2876c06321d91a9e03186a69c07018c70150f980c643e286ec06321b91ff603187fc9fb3018c7ec4fdb80c63f6a845c0632115419e0319066a023018c808403180c600c203ac06300e944366678ce313de327a881c1f72205442e2f4832e8c83018c320829b0532090c8cb5103a842438e835945ea1a7146432a8287100942b62c1858b28fe1af27f7c5e10cc21b3c7f786e6a0ff17b4102507d824e042a361c5bb0d85418e2da93e28763012c1d850398d5e454281ac037255d3ed62dc93f49f63194ca484fa18d5e4fb26f3c64f206905c62d88de6811b02340b84d99a6c236626abc40f1aad0a9e02282a69ecb034ca8045538b42154a77dc65328a9393e2dc92589c3716e49d04dd982463762705c0e325951d5e1ca87569bff02fc958438388760e0a6fac64f249137be01793909bcf174c85645f78d5e17da6f2d3e11ec900160948004811f16940474ddf80c60ecc11990dc9bb3038407f4cc5869e4c5242bc2cb22510ec606683b0902b3314884436b86d6215c40a8dd909e537760b4880c9bb3211c4218053009a0f3420485eb109a505441388330f4a52746ec481590ae0134029836b07ee136c40a883d108a372c4298bcd20b242d4367884b0ba219e26edc65920f9372e32c86ca8cf319e49f44815a80a0daa3bbd171128d0fde2c9859908110dae42b8dcb108e008c030883f10920fdc41e836b081a21041ad8fb487ef372c424883f108e13d46ed88530b6e3774426944f10960fdc421881510810fde1e3805300a2008c02f80610eee0fdc2c991cc9bbb372c27a83c7004601842e091cc8c5718ac318847a9bb713d40118061078e172c8e64dcb907e376c4238dcb09ea13dc41a8651228211f421c4ddb89ea37668b6883c9baf0c644194dcb8b8a214a21cc053009e10e46e4c66f08f536fe02e805b039936f6802925b2061091e8669103101505c6031824702e111b62e085eb07860fb41ac80092105101e0e8846c8807101c20185ac99fb11ac8be4471827611c416181188f07002467e83dd1b9510ae2e0927686f302fc215400f8e4a1e0c054800f06f136ee293844716550d861a4839506c136e6116927926c536a61ce8039019a04c43844d99a63e4d8a6cad42709e5363e33e847b022e13d230ac61507f935ee16b91a105b535d67d08e4f07f63e926b7c0c52615358e1ce83a51f6135662eb87a50f2a103c8a64d578772175c1fe43379aae3c6419b8f129aaf0d0ca384d55834e4eba6a9c03723711886094810c88ab106c2078bbc889b1154310844c83b3095c12e81d903d9354637b861a9a8b018c03a90cf04661a7a6a1c5bd0ada0b32696c54d05b902b606183fb015934ae7d28e1b07ba3e62694c4d50711348e2d583f09a23516481c87d88f7707dca104065859237bc324406380c6)) (q (ReplayFast.packedGroup 6 0x3c7a759c99d1d7a3ad2746c3411d1909f613e91f894eb3dac7594a739e663ad2537c5f504f64eb45368a7514de2ec45395279a0520b72934cf331e3d45fe12582530b59303e6078c67181e103c61d514f8b2a169c12e420785a2081a7c3c59922fd3aa62c994229cd339a47544f8187560e3a00cc5cf07e5005e00c801702e53d8e45b841111613d0e13d8a909e670cfc19a8f809d733ae47af4e97825604c474b4e79a4d239e47b14eb98bf23ae273cc34306763e02131c263014d26764ce8e77054639e2744cf33054a0a8c7444e7b9e863af2203c4071cf535b60958d6c9e870c0c22a4f339e660aa474b4e41809601240228e409e4f009c7934f15823a483c93c42c1844e0b048a74e2f809638ba754cea91cce049c73c4f0fa4b627fa75ec5f50d8e1044a1b4eb986760d0c7c34eb59e2a0cc478742b780524eda158c2b11f023af415a8f4885630adc75c82b11d690ade15982b71e854a0e96084ed1b593c9e01581729e0319dc6bd40fb81f6419a130c0cd008e049499582609dfb3c242fc8f269c5b011c71644079e023c3c76984071df93dae19f83411eb93ace783833d1e1d358e06681c10e961d3424483b11ac5180e0238eb28197032c3014e379c6e180a734c12b1cd138de0678e369ed33dac7b452798a4619227b5c39d074a3daa937c16500613ace02580491d6538b602480451c590896028822500e92676152899c83fb034c09c81fca4cf106c20888ec9dff032405e8e5a820700d408141ab810e06ac0b94e35819a38d2754c12d0256048c7544eaf9d063bfc78291cf1d5d3a3619f8e8c9ed33dcc1d08f68880310049fe52659e1a3f4619f8f6085d70ad41754fc99f923f441cd8fc29f930e941cb8fc8a4b7106c20889f69ec73d7419c8f62882b107c20a89f6a3bf13c487d84089cd304c40928e689c8f013406880749c6b02fc72d4603a3be38d472346018392072c03a457d8c0615f43005259971641521bcce491e1a3a4c1bc8ee697ff1754a1f8b8b17fd49261a0833d1e25490e7c783431e413aae95990cc953304ac7554a918bea4a0c54c8a909c6f030471b4fc5872e3f1291fc053075201d2740c3411d0138be0228e2e821f03840874eab825e048c7554e6d824a04cc7364011809600426d4d0ef1b513fde2e48f458cb63fda6f0c7351bc2125a719c14726191d5e2ca85a507e11c9e1fd92f90e4e1d5a37fc0c90dfe12248688719260a103404b47338092011471943619e8a08447b0435d8e660d82009c431117900364818447001a004c1ae4c11982230843ec8c349c4f3f3c71383dd1f7548e60d286e2a4631b947fd522d9c920fec7b74e219c1a0fec71052278432087479852239ece48b47d5521b87c6029c1ff52198d6208ec2ec938527d52f1e2c28bc6a42b0cfc15c508f8822175c2d990af0666423a88fc433223e519a2fdc5b50f4a1e341ef944d0bf52fee3758bfaa427194481e518ba3161b42903c6af08360eec2ff87f920ea51143f740b781ca0e8c05b51f98b4a167420451ad87f64be4393837a93eb13f44fa51a9828e125a81fc31322c9201623f8ffd28291eb628d866508fe10bc1bb88050f5a40fa8a7c1dd040d2e2e331865f0cc22e2a7c8cf131f2213f47c75149809e014416b51478f921402114c051045201d20cdc2870335438e7fe93b4a1bf1754854c66122354206329865716a12a66560840f153141068209004978711545e18bec88ab11545d78411174d36ee1548dbaa097198c15c4ea78ab23842727c0e301c23a9a68cc22126452d4e41290869563149c1d091d6953f0eeca1d4a8190521c0c5a949b19b5a06e24cdd0390f7d265619188789303080c11382290d3d25f684082028faf19ac3eb90c1297e1a7a4b3c6f90d390d3e1a7836c92c312cc077810692ab01e40a74943846208b412b492581c24b2a48dc0bd2579243e094839908b2121a05bc129016d242617f92330c8a0a6c8c74589897645a22c2c5890b0a50a21aed2f307ba0d7247dc0e502a1235628e865b0c9122f68a486a49107428c9b5865f143e05a451988831362178c45e9483149922f632c915b1406222ea0786a49107428c32f8319136121be35286d321361f0c8d6483b9b7a453c89742cd8b920b323e9c14326191af633186a50f861ab4218849b0b12163482a948710451a9635287d310524d54a42909a8d4b20a49da881d0d4a21bc84c86d32136187c2be85e30d7a20ea437c829236120ee5698aa1204a2aca352c829213620a440e857d0d4a46a436947d3905220743e9883b0da6426c330886f0d4a178c5599025285921be9aa883b90524ed484c86d3213619842f18a9f156213a44d947db8bc62b4a3e9d4830afa490a0add30500ee489a057c2450136056c05747a78b8649da364c5bd0ada185a2e3c6af28c114c604e85c688a31a0488140f188a203c4364446d8cde123454040f18f4e21bc44187d3006e1f6c2ac85311076197c0788d19104e11b4316852b11f503c63e980f088db1bdc86f40f1807203c418288fb1236235425f846c90771bdc3e990df121e136441d453190de220c29847db90de220c445853192fa16dc32685310fb61ea4909893c911721bc44186f7111622669e290a891171f4c47d85b70c9a14c43ed87a9242623ba441c7d3061222646a1856d10f61bdc25f8d512152093c90f48778cd6) (ReplayFast.packedGroup 6 0x1960a48496808302fc0628e0c8033019400c8089008217d41d9849708e646a491494b10d3605ec08d80a3049a13840b491b71cf629d2126c6e10cd61a3c35a9211010a0ecc278817305ee06ac941868521f60d54204411b8d1e1a6c33586b52182509437187d7095a138425785930b4623547c0904704b214d40ed835702cd0066044811b094e12bc00c824c84eb10442108274849b01041d98497023605ec34d8065235213842fa91b714dd046e33580410d1e022435a85f50766125c239806509e217c408d824d0b9e1bea126c5f12105046e0bd80410d1e046c8d284c4835719ac34786b524220bdc191868506a6110a08dc041076646a40c94065808202240bd81af03321a6c1d9847d0bea48a480082830bea0cda020c06501460102047d2111d7222aa032c08900823aec1e4866b02f61ad42fa94b1245240040bf811b0dc2023c27084af2162093403286930506275c7468a75249214ec75e4065a16212b4032408f808205ec044900102fe515c91485f5011d046e0bd866b201602247fb817f28ae48a40d486b50bea509437184ad09c2411c9a58f1f241e3c5441086930235010675d83c90cd602240bd86b5035638cc36f86e1296248a48008193094e13c473c8041225a10247ef8eb29cf3470484141aba00241fc80092291cf21b8475d83c90cd602240bd84f10326131432c86c5218e16640a4876f225a1022047c2832279010634f808f02921dbc2048041035622ac9084e799d760f24335808902f61ad42fa90c1284a1b8c25684e1095e16747c094b124524004805828306ae059c7958693141e39e2795c69f0c92052491a4ebb9d76028c75d808902f606bc33586e3079211f42fa9237075e125c0a491b7066d3aee335817b011206bc371859309ca17d49149001050644f43e8c6590d891b7ea1286e3094e487a1e4c08920023daa08dca0f0791022608d80890a0a3d5c89286df0d6a1f4475d868f22053aee35a87d1092605ec79580a3226538d67178fc91d7638d498c513387de0db401693949e57196c79551258112046c28293c326f143b642581f7106d3d5e08d80a31ead172e1f785cb22660fcc1e2836c9eaf0224282850d031538ce1e3917a811338cc80093ff023602240a48497075e028c7ab84b909e20f0c759c5cf07e1022608d80a31c6640049ff811b1eae12e40bd811b245217d480082831d6638cc33586b509e217c487685cf011143b61e184090b9e0fc49018fdf0d3d38ce71980a302353c3e7878f7c867306149ce4337866e488c78683391ec138ce08d817b245217d480082831c6606242e787d31f0e0fc27abc3ef0fa6062a719c66b1c6648dc91c46438c5e191432190ec9e5f49247e84ebb824a04c475d4f0f9e8215047b74e378bf23eba065c0cb1c6d105624a84930cd61a3c6a2411ba29e3c3c2868505031a046c26a818f016605ec27d8f2f01b2125424982251c5a093c7e782619e763ca47678f57006e083c13084151f760e948928fd4882b105479d8f291d9e3d5c107812526313cbe79483411ef53c3e2fa922920020a0c7874f2b8d3e3a649b14f0f82f63fec8a78f2f09c240049ff8f2b0d363c3a795d14f20024ffc0bd89d71e5e13845078f2aa0170ebc1b884970cb6402a797d00127fe05ec2628f2ea29f05ec2fa84e509b248a48008283229e050c24b83b323f23ad28a7c4e509b217d40bd922920020a0c8a7818d23f33fec262514f82f646a491883b3227b131475a406580ca1a7a80dd22b1e413dc6924921c9e670cfc7ca4f2f9d6a1a6c9248f7a9a8b0364823805f1a893cae1a08f749e0349249324eb981b2351275acfcf1ef617e47ea4eb38bea147c28e94bd115529be5078a6e9a4740049ff40d581aa3512537d2431ee9276635382970d3e08a416e49d79e563c3244fc5190c9a4574357889e9363166c69147d1a6c21002201c4a709890f26158840281230f24048440393b627844ea89d9110a275a200c5950b4a0fb20bdc7d1014605ea07dc6450c8603ea129c30515d905ee3e886ed0dca10040c381810d321a5435a86dd02f6138475c824b04a626c47b8840293631a2c13e845082f71f4420086dd0dda061c0c0869902f6283c934417b8fa210040c086dd02f640bc4d8453b85520a9479744018dda1b9434586810d321a543e886b50dba1b6c29d913d27fa4f0420091a914de39e475c84e509c2283a537c24b04a6406a29dd2290bea14ec0bf8177208e3ad229dd0010a7613b427084c527fe063229dcfeb0d6a14ec7fb922914de3c04272818d09463c547598a0f1e653c062628e7b24d129be35a853b1fee48a48008147039a06140cf81bb0bea411c78082091cf629ba29dd3fb0a7647fa787ca75141f496c787840f141d3e36784833d1e211f462fa850b200248a43e88283229d3dc66db8d728fa31a2c35a84510fa129be1588a6f1ee11f4628586e50d1648a480086db0db217d47c6907f098a173c946818923f217d426285cf0d6a4d24908922920020ebc1f487d1092e16b4324805d0506090412b803106ca483a946c5cf2452400471991f987e20a0c7c3507f9f1a129c27293ff03113e360c981911ed7051c9834e2f808e38ba29dc3af0a753d7e7af8de506763e1275cc4c51d6b3ae475a4f1f83ae41fa77ec0c91fc1358e92d8d62880344f42004eb99bca3ae47c64eb59dfa))) (q (q (ReplayFast.packedGroup 6 0x43ee1ac8a6ea18f32e45c7890b156d430e3fd93989ab335643e050bd8cd207dc18a90bd284142c61df946c85d30e94174508d8c761a8283fc4af0b3e0d940185045877a4114a33507d904a208c8c89038a0174e4c1704d598b6a3562753cea7274d259e33889669fb7450c7fb4fc98cda196c92a498185ca0a1c18a93a683bb07744c045998b3216843094fbd8c6218e434f4f93a956511a126c24d1ecd3b5605e93169cfb14ec54c8e7c934b00d48b98e0a843b084c10e8f40934701ec0618ed503561034977475780120d643ab42298452269418789a29f1745342594f6b9b5a0c1418489ba91f7496c47d45719c2613f4711456f8ae215bc03a4f5f8e3a1a9a7abc07900f6383230bc5990b42185a735c129025e39aa797cdcb0df13cae75493509e47166c2d186169e3f04bc07f499d849e267278bcb3108fe2cda78ac341066a3d9a784c341067e3b7a076d36301da49f276ac0bd1d7706ac93991dc85670acc83e4eb58b6e500a759c37106de01cc96f4ead81ca4ba2344c6890cfe1922681cd0327693a6e38186e698ef2e2c367426184c231da6bdc6711af539b61cd8fbc95db2e2c36948bd8c9e19343288b2a8d9731645558c7d170a263464b4019803246e400c8e6d003218bc2ca86cb1d362bb428f816b1c1235cc45e833517ce2ed4a0c8bd09d3742c400c4e4b8baa41ba250c5d528561282577c65924c51fd62ea87f49273106c402401992722bbc8b7801915e538e61308cd88033006437c94ba9b5b27cc18189ce80332bbc8b78018895f07a46a1401980322bca255c6310c721a721a6d1b30d39058e958927303550066577916f2976058c5778019095e063c0c684ab095e0f441e983c709c61adc24c8dad069a3c8c76a8e3911aa06d41958ead055e04a407281ab23f6042a46ad02f03710d362fa81bd037e0cd419f8eb3036a0cac338829711aa19241a6868d0d123a6c79a8e4b1f263e2c01b804515613ace7598f169563086c558401995de170c75a8fdb0032063275ac16302be2bba0b1c5c315de1adc27b83cd0bd639e47ed832d27663acc78b8f090662092c788816326c6064a759c3351f5213f47d242df848200c200cc6090032168430284b308824d8c4b540198b861adc7ed935109560b7c33f86890ada00643244e9ba7e219c493c4aef95de3a6c37c8f290df2090c279904306820cfc7bd8f951d5f46dc89045698ad2389a74dcaef09e613bc35c82430b8615d448481af22c51ef61de87bd28613a3686687c30d492bbe5768e8d17ce2f7c2198c0515de2ed41dd91370bc62a12577d40d15dd3a3657688bd917a3a2e1818b409cf719c485d48bd917a32d418986a518fa1f0c218888b215e30b4a028c5e917b0c0c5ae843306060c4c35288bd0f860534866818f01462c3a577d405150a2f1418c83bd0d4a1f0c2504aed860a0c24578830506122bf41848aef06124f5c5764e798b86423263bcc4f081a31da6f2cde51ebe3c42736c00906b210025e3c431178d39a65f6831319b138de1d986169c6b0ecc30d4deb80120e841ca8dea9c5f24cc4b8835b11f137d63318317050e37d270fc5eb2959371e13f828100e936062f493828a8f198c2a34d63862e1b448438ab89a8b1ab432f913121692ee61828bb89a6b506c53f4c739a6a1a54637c5c1282502862e080a1246e186260acfdd192929be2b28ff693d3194c8c345018a021c0c35249d9862e1af24ebc31306322a0a4e9c9e9060e270247dca05081a28523f9c5e10fe50f161e283f291574cb49008d8081ab013406a4821828e42fa130c82104c2104460a43c5878a4f22383c5b30e0d208620d826084cb371c13282691c851f5e1cb91ac8b2f165c2d483f08e834c1472446fb8ffe003c39d46df821a1a1699087368c83039494f457b852e0b6a2bac6450c81153e2868f6a821f048c087453b825639b2256c6f71c3d105609c94ee879319bc3a040f18aea03c21c1c3cb07050d4e35690fe866f01c491e42cd8d72454215bc5ab21850986637840f1881093671b8fa684530c5418889d2844b26a44d58935135907ae7b38eb705663d820d5c07b11f505ee18c831314f505ce82b905d1a01046e7688ed70bf23b4a07cce9b05463a2a07bc12b1d3503c60f582cc81672f141818b20811f030c0678e488113031c0648f74810b31cc1de8cc6802f005c3148088803308bc9074017811206a40bd80190996135426c850d023606ac15b92f10eea1ad43358493092a02140b98017003e1a6c349808e802f0adc35a866b010a05cc07b80f911aa4e6c00f8495092617d400b868f0d0a1674a6a937913b20ca200bc08502e639a40598e2f01ee00ac9fe824d01e203641278d2d044a005c106832914e6358c75741ab83561a4c34d817b0032046c24a84930a0a19ac2fa8d451d6906ae00c81ab0a1a1dd20d5c01909aa136408d80b3092a124c282850d099613ec04481a902f617d419b841506a60f249bc854f14ea06ac7c094d30af638bc114822f04c10f2600c811b02f60cdc2fa850d082a1b847b843538bea05ec19b80190996046c2868089082a1a3c33586b50a3a48447b886e105ee1a141aa9032866f05ec044801909b2046c28681a909aa02cc24a849309f619ac2fa869f0cb60dc41269047049e083406c82251d0e4f047c08e351d5d093679789d68237006428685050325) (ReplayFast.packedGroup 6 0x225c39e8d411b86249469840838106099c09a409d813a088410a8d90813b370c1098d9e810703fc13380952576349400680630d2a00241ac85a70b2a147c2918d89010606340c980eb23de361c07b8d9d007640d2041c083012a4aec2d387dc8107045404184c504320254291852102ce46e4031826725763494041809d0dd603ec08981b50659044e6db8d670662359207dc09b01f5027637c86dd09c21b1c5394083801a142c031c063001a007c9ca80952576099c0068063009a09f400483591a4a220404e888f022621fc200800906b216942ca83f10086020a089c40d1bf10276031800d009a09f4440851f112e014c2468ded1111018e70380950c6e18bc133869f1a921654362800d00120d642d2811324fe0fc40319241027a02740bf80fa8227025495d839f0c5e099c2ca86c5001a147c291852108e612440a184c517c6059c0894473812a18dc31782670d3e00341d98dc71a910e7e04a86370c5e099c34f800d0766352424a8dc684cf025495d9505001a1a6c34c859d0b2a184c6f88094810705fc0414095801a025434c8da4812b02546bb42198a46148426281670311044e0898083801235dc6fc8d8b1a6635746e282191b524b9a006c00d026a00346d39295010605fca8240838106003409acd73067e3702089d4ed1a8d020e04180ff830e1cc2041c00d1b4a18bc31b800d0d42369c30882770c8a4a5469285a705fe156409a8473022a099c0418fc504a62cc2041c39f001200e404192a70ee6044c07180ff0e5e43bc3a9852704324b62293d49b0e11099e28e851f168a2d1c5948b491696194c8c240df8e364afa006d4f901be00346b940df873e4a8423980090072147404180df0d2e003494d8dfd1b0e3814099821b0a4e25bc98c400d830e0032089cd8509fa360a06fc00d030e381a04ac3411b61019e278832509dd0036239800906b20e7c03384012536025400680090a3a38bc13380df120637f204ace7700cf019c239800906b216942ca817f07e204542014067a98608c468f8189049e045432281890b4e0bfc6498697073e53043ee8067009e04ec833811305e1019e32285a705fe341c2398009007218dc317803b01f6010c028805300ba229c54e809500ce0bc47b5870b1af20c9c3ad89670bea157c3bf91d6823f11dc08f4d1f88e6169c32282ff022a2bca54ec0090a3a23d4495835b129911ce239862f0c6e34dc35086f70de6369c44891b9153911ce69b8da7252a541469b8da7252a35342d3862f0c6e1a8437b8473026a0e7c27d85950a3e148c0c3902f020e00ec06f8da504b647bc1d68d471a4e357c69c8d1f03821d1c39a8d3b25d2083c6c24d4d8c5e18dc69b86a10a0e063269bd2a11a6e541269dcd9725d2366a69ccd39041e34ea69bcd71073e13ec0c385150d2e4a8481785a70b2a34dca7682589a6f34dc01d80951a99357e6af820f1ac135c66b88e0121aa141c0c94e0189f635c434b8d0a9ae34a846b890d50dee53d46f8c231208d2a7654e8f6a9207240c6974d718d2e14540bf84fb0d2e35c2089c1131ed535c600494ff1c0135367dc8d269a6f353469b4d27801200e498c8d72826b04d46938d70873f00241ce839f1be1341e96192cc801b00246fe8df31a5e00346834fc9873a0032685c0091c020e7c0048e011bf234cc0068d0a9f8b00241ac9288826b04d40998d649a6f35c40948d369f7301240238d3a9a7b34f46b281271a6d34f609281311a79283e0bd8a9506222eda47dc73b0c4110a61fd84288c1b3e9c27e8faa8c0f23ec50743618c0e183210ec21d06c13ede75482571f0e40cc0f642dba0160b6a7d9c6b90486183c2d64f5d874a0e8c7e24a0f941e28fa7adcea91f0e10222bdc67d0af50be6a8182f89eb30e149454e259dbe3dd2139c5e304e509961328f671e8209b472445718ae23892788c66f267611ea76fcf6f1c923db43938ee69c8b3d747ad8edf1c8a1c9c7ac4e7f8a9653ca07bce7f026203da73fcf11025a39fa105d13b27a2082a7bbcc6f0b824cd48154a998b82185c1f8453b8a762a627aac2d51fbe48fc81592d71f9139f616a80f1247d39de0048d2f1ab64a946fe4bc397860c4c1304e67806a00dc73b4a99953239f40948e6687433d547db8fcb07423eca7aac3a3073a0e947dc4f3f9e7e3ddc1088f549e7f085410f8f3e9f6f0e7c1d38fb6a2f712442478074a2e715947a2514786ca48da15dc3170cc60aec84951138cc6522a71cc6972226517258fc115228d29ae1898a6a84c3098471c46c7963e1b1a8a8c32510f1451e12185cd1d523e1c2d64b1f89f63af458f406980d601a20ecc5cf03b143f661a840d18c12cb64c68b2c982b0a1c17290bc94af0c6418b8a5695032a0487e47c98822140c3e587c920ea3052407c665101d427684e914698bb4544604841b18b9454620891ba9337266c3ec4573881a494a214c39708510d9e32d857306cd453e55f8cc903ee2e5a250c4330941453670d8b50a27b05b4643438d805e0e32899c51b050e07dc172831523d944c618c831714e12e263348d04955f329c55786d11711392e3308e4a96bf0c5c5af50e5877a0eec5d34d458a36351237ac6f5299515ae2fd87c086ff23f487240578bde0dfc2b5805681eb03d41aa4a6b863229aa896ce030d3944962ac8f44a1ff519c879c1f721e53f6e2b28fdb2295)) (q (ReplayFast.packedGroup 6 0xd843d084c1097e12d485b88a70f5509be13d81f70aba0af48c1826e8f5710c453b9095104a198c3378a670cae46f46828acf12de2b223d0c5b50862392c5c68ab30cc6425418b854704f6209462f81730ed615643d08caf0cda4bf40f78921166d1e866848b3686c317546118b85077644dc63e8aab212a20943b588270f4a16d45ed939918b215641c38c971a122cc2175cc9f18a22b5426b900518f20bac3e0427583ce12d413a8361199a1e841828be48f4312d4641864f097e30d43d090a317251e8640a8aba86c309d425a81e706c2149c2698305121250bc4098fdd17aa198469a4527860a2fa21b0ca0d04ea079c25a84bf06c2149c32787a119e62db23d0c64f226a206c40987a51fba2864898915f0f422e4453887ab267a4e1c5bd4a198baa44c4557866120a9149e5bf909510461c0429343619872321c3278abf0f56135c632427583ce09d41b0938f1432134c9eb830517b928661828bce86c309d40f384bf06c228644b393d709a628be1828baa9433044c1b0c275097e0d8413a9171291d09d613a8a0da146079a4b7c65b0aca17248a247f185324e7a13ac275097e47a43f8917116e637d458647f19706308455488150ca22cba1b0c305176d09d60f384bf04ea193c1b093d7022633cc2698b6a86c312fc9fc84bf03ce45c413ac27520f2135c54b8b79180e20543288b1284eb309455684d718b61eac3288b3283cf12d426081e7146e079c13a84b5146909d60f387f1096a286c32784bf13fa26b43d584d51419079e3f881e7098209d4366938922ea36b213ac4c114a212fc260896f09a228b450384d5142e09d43ec87c10f1a1e547da83611aad25be2608a2283cf1fc40f384bf12dd278e182830915f125be51091711409079e25f81e692cf0c145d441e789a213542d981e722e2379c4fb41e793f216cc5058a191356103c0f3946691270b9c10a904a8fe3130425a87f1112628da492cc2722a63282449c7f1112524263278903860a2f22449c4b5061227120cdc2871d4e066a448c89320091fc625f84c10fe2224450389f9140a269c32793d70baa41e418c827b0f4227ec4fb905f270e280a471c5e3290522462608891144629444da88a7a00a0c64449c7c310524ed2448d171022628823f8c4bf0fe2282243acdbd19c51fc651284c122e229523c1c31f22351dfe87d8aca8ee710cca1a40638cae0c5c143843100c6446a3b3c5b50b7232423b0cabd04f6332a1b0ca4706e60ddc8a58a4c801300241b0475b80123eca344c0090d111d5e004917e8ea7002473c473d801249f2076c00901d91cc60048aee8e17002498146ff80121d9a37ac00922051146004845088e3002423842c380120b0a374c009296d1b160048fe88ca700249e6433780120cda08cc00902311926004918e8c8b002484146438012403a31ec009212d18de00493448c5f002490842c980120b2230cc009263d16b600491a28b4f002493145a580123a622cec00920b511d6004847488d3002423445958012404a2c3c009202d161600485ac8af7002432445758fb2339c84c42e984f6178c218909b104e208c3af87a520ea4ce48ce849b0b024e6417493ea8abf275414389be8a9f288c3ec8a168a63242c0fb85591c22412a293d42f0612193c59345238b36168c30943d58c7642ea0b5c0090b86404c2a9816b005e009c1ea45218ec2442228fd41b212629da28ec5c30486020a289cc9720623372287c02b1a59142e84392590bc62ae2239c6510c9a2c22200ca39145e278c5048a4f136e525c866439fa5aa1e8a175c7a517b509f61828bba84eb285c2078a0684cf18cc846425b875a432a10cc16d1449082e004869108e105ae811820a82b745242bd41358dd21bd205ec0bd02b5028614080a08077049c01d400d8bb2003208ac5c30ae9044e82c8bcd0fe103fe02286fe81f7108c13a40f78b6a481a075c13311c5027601b8ab0812b0fac29840838d722422031c5870b0900ee10982ea801b0c4481b4009801a025407580f702ea018c041803b00a60134030800d013a002207bc063010600ec02d800d0a9e0642075c0630012020c01d8053009a01840068177013b46a46ad8de91a2e37cc22b8726812b020c286800c8107025401d800d0012229c0c28757153a14740418e2f0b4e19140bc82ff037618dc6df81a51af2045426284e502d629ac8b2878311e5020e041850f0019020e041809580120d64200803b009e014c4538d3f1539020e04185a7001a05e432282ff0b2a18bc01d86370d3a2244350859d0c3247c491c816b23e635e45358dd081071424006403b81064aec006803b0106377c04a80630b2a372c8dc800906b214746e08e051b0e53241518af5169d020e0318083012b018c01d86991c0d018e00681850e6100ee31b862f00761a846d380630b2a369c2d394d08107370419e8daa8077003401d80830d2e530c6fe8e0529f2002428e824f0302361c6dd8d2e8107381c01dc00d028a0254289817903060614041803b217d025600681450106025485f81790306061401d4095801a13ec0c181851a15020e2ca800d0b4e061412e403b8c6e18f401d406384b6184490b403b8346067c321400d812a099c00680630d2a020c028809d00a637ac00480390086013c01d8d3d0e1243bc40c8d4f00a60144027851d0a3e4aec69288751126) (ReplayFast.packedGroup 6 0x1fd4219866120ae20ac3bc88250ed6209c3d2875f08fe1c5c402907d037e1084137445f95fe40e4603426f90f6296c56b8b0b04de4e621fbc081037a16bc33080fb0dde415c41287af0ed617d460c8fff100a0dcc2ae89fd214605745b69233151e0fdc22f85ef18663424582445f91ee1bfa1fbc59b07ee06dc9c641bda8a212ec2cd8dda81f7020437785af26aa0bcc4839197186a348461e86610da620a4381882320ea20943d78433093a2fcc24d8c21078211fc8b2845f1ffe13fc0df80e5072e053c213879f0e89020604086ef0b5e19841819355161a415c41388230f4a41d432c80fb0b122c143f585812732296a07dc3030b5e1bbc9aa8b0d0cb2198482b882320ea20943d788270ebe175443d887d0b122c046908b05160e1fac1df9165037a20147ff858f0bf2296c13882150a8203ea040c5af14f62ba432c80811a3a2eba040c6590cc2506c41288230f5e41d48b488c3118e198435684bb17522eb4217865708be46745e3849b0102039414590b08f07053400946ef8d9a0c5c18c8a0f134e428c53645af960616bc1848c2c8b5f2c0c4fd85af0dde2eaa2d7c8f5232e428c6138b6b151a16bc18a8c2f0d7a305a38bc431213916be37285af13f51bbe1818b028b5f16bc43c832517560c149aa8c2c8b5f13b460484d91852139461383bd151a30ac62e8df727aa2eac5179219185a16bc3e8461d8b6618722aed0fd08361044605425996ce096216fc6090b0909665358258848b091416f400f81860fec007455183ce12b4293c6f70f4d142e1bb911e895b141437b816b097e12d425694091006274c40185e90ce242ec20085c323c62bd48558dbc895b1bdc0b584b5095a142ca6e82530526448c8b1814d061a46ac3e1906884a70c24129450b86122c9a256c671217612fc256850b0526149c2e19123130605340f0853186124534588452791063fb2285d17123c512b633890bb096a12fc20082930b86260c0f08309160a1c5c59e4401860a0c24578432f940e20ec52343298b8616520b5c16b03ce018c37787a709b2134425a84c1144628dc4f084310d5e28b44e789b5149a19a432b913282d7079c03186ef09a212d425f84d517f6136445e816b13f2286c45e8309220e2c920b5c16b05d70c244de416ba2e205ac1848adc83cb170c309416b90f20c3433585e9065205ac3558a27138a28cc4d6842f0335018e26081e500c6295426081e500c6327c5ae8657096a333c21884bf18a242dc0f382eb0f7e4012175c6f716ba2e948de8ce90cda42ec2698ce3171232d2031c1e50982018c51181e50982018c5c284b5190a135c62c854723ce134c63e406383ca130417589e10982079417581e7097e100418b85f5065e12b450386632236018c2c588a1113a2fac5a7440185d6079425a83d5898228da175c1e5096a12fc26082eb172a135c5be85e116ea2b941ea8401061a4312200d0a909a62e321eac30316c90bae26084bf03ca0bac26b832f8862198c18b9435182650b4331911a85d707940f384b509822d0437b8663157a506c14383170cc6209c41287e30ed6231429881ef0f62331a174c6630bc61e0a15ec309160909d61898b5e84b329e41878a8683cb0964a7582bd097e079412c84d704ea10044b3427583ce079415e85c30dee49dc13a42bd84b212d429384b504b212fc175427589a60af212cc1e70dee079426b84b5097e057412c90c522460c3431982850c76099c67b869d21760b8c2ac88bd09a609d42858b8b10461c041748925085e15fa174d109183109d65cb8c65157e332485e8ca684b3079c0f2815d0dee135c00d84b5098242dc25f90c50b86090c891830d0c660a1431d826719ee1a7485d82e30ab222f4a2e82590012134c1db82751fc615745458b69180e305c4c68c1e84eb0ba4218832f04e90ba65c38aad231232620f2c4b5097e0ba40f2852705d7240c3278305175a2d8440a8a7e83cb0ba40f386f7096a12fc0f285c324ee0f5417589670aba133c200d07b17710f5637b85c324ee28941ea84f9141211b437b85c324ee0eec802832f0f82156430985a3274a0c145fc43d58dee133c3ce855908010cbe8028dbd0f82337c5658551173d0bae21887a105d60eec7f1427584ea2a52174c1e70dee0cbc9cf83d505d11e8626782bc8abb416457642eb91c629b42a38a8885d3170c121939f1fd6099ca2e817f04bd0af65c58fec822b04549cf427596ee312c0cd8b1083cf079c26c84b5098209d415e82e91d162f9a174c2bd04ea079c25f84c105d233ac6268c9b18020c4c17584d319610bae3ed90a885d3157415e82750982079c25f84fb05d61e845498a0f05d2134c61647a1898212fc0f38275057a157417587a121c222423d0ce4b09a62f7a175c5d509a60baa2aec2bd04ea1304a7e4361985a2fcc60942bd84ea12d426081e7097e0af46678c3706c2428c5ca43619996425441387a5157a2f6c26b8c62857b079c13a84c1097e0af46268c9b214610c46758ba10cc60c5c2a38c7515a6178c8548cb1212620943b58b59118a34240f7908519c90af60f390a305790ba65f982e885d7308c6788c7c857b130425f81e704ea12d485b82eb06c210c427d82bd16ea2a4c18b854705d230b45ba9095104a1dac331866f161e34246828c4912de3112174c5d5226e163c17442bd898212fc0f3827505d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c0b080990b0e130c839864505b24a1c3ee81db005e33fc32283d509ea38cc9ae8eaf033626e418489e087ab1ae434386930af6118c22143c994820c244e34381867e3e421bec47d08d245ec3258281092227544f0925113bd0cbe91982430fba07a4051817d065d0b660ef82430fba07a405184bf05b21dd4197d2e307dd0b662ce82d885d7088477e42d98396090c3ee919921410ade77f8fe08133028c2e785a1013212fc1f9409983be48cc0ae90a104861f740f4802f045641cc051923725c20db415b809909e90ade2f4828283bf05840ef420b854a474a0b0c29b02c2448a0efc0a3048647d415b90330fba428411585cf0416448c31d829303be1824a3d420b8146090c8fa82b7206605840b291470061077e15b91b70506041c06d927f03120d949374177861a1e0a031c6632329012e030934c805b16f42b6859f0cb6167437b90bb28f64eec6d180230a5e380a014c59d0dee1234337846d04160f2431a83cf0c6218cc16c8029009600b426884c70c36018ca758a5480c7051489087510ffa08c4121925d0fd24dac162847b029a05840b2837d0062077c0f0910d29ba14c49f7402d891a19bc37b820b0c6a18c401483cf028a0b64236859d005a131c284861b04624484031824324ba1fa49b5847b02ee15a2031c25322e21002025c1c7005100b624686f7041618d4337846d07920f3c16c802909f6131c2698a47146e18c43a8861b0ffa0e041c9864b08ae288c1ad802d00960cba014c48d0dee082c1e7866f0c6a18c43a884d10a2a018c177861b09a615441e482eb098e133c16c864b08da167451180291b8e0e8422b84fb07020ed41b98a47005b0d6c51b9005065e1f04024949f131d00a6325845709f60d641b8836f07520e4c014802d0c5642cc42b8e41146e0cbe1dd8431200a429c3e087bf0f1a1df4229812f090e1edc52385b91b7a27bc1ef83e50192354a175c48d0dee082c1e484d109a614542a88a5485b3082c26983c90b3a0bac503420b898e082c2ce82d909a627f216cc52d0416134c236859d099e280450389f71f6227e2105c52d0dee123426887a100c6134c2b384ad098e0f542ac846d0cde167400d84cf0f561f24197820b04ce0b64289854e85b30c3416c81ef10121f7c83a854e865f1564337832f0c6218cc34886d7061a49c23e4cc971b7a3372197c66f065e288a3d5c875193d144e3e0862d0a261f0c41487aa8f4315e43d085770c02123437b85148f571eac84388748f57327c8438c9687ab15dc3d085790c02134c2b3848d0dee145425683d48f431564236848d0b3a10e4269876c8f3f257c4b1892d2912421a3b6c83d108221146de88488e2f26144a289691b7a2432303c911128e25b46de89868bbf2184438887310ce41ec42f459d814616742b686f7097e435a2cec6f71131157e17a91da89230abc2af8821092244847fd859d0f3a29422cec4e70b3a26fc1848a168b3b16744e38309246229022cec4112035157e9358607055e4f9c2af82af1d5e196c32584e704ee0f3c2ac82330e2e489482394d30bda13742ef859d11be07843b6879d28d65194508479d861227323b6c9cf14820b947c8471793ce27c4a3589f28c0f0abc32c855f9d5e21da0cdc4dd17f617a4273866b061a066c2b381e4833709dc3038717033610c4143855f215e26844e587c10bca07dc3af82710b063fec6f389ce8c0f282c4d589c1143e239c2f2866703ee156446283cf0d3a1db411893130fc64f94315419b8e2e1abc21886071352284c4df865703351c5e4e28ffb061228da303c6af086242bc3df8607139227a44e5460788621abc32b9187147a29141848d11149a449c50145df8c0e13147e745458bbe07dc2a242b59c860ad4718470b891a005a37fc4d11a511bbe6fd870a8b3716949b1458d877617dc11b93a4826f1964372866b0b1a04dc8939003146227fc41d8a3a8b1b0c944084461a6b22f2c22f8c8f27aa287222fd359179624cc22f8c7f232e4d6a22fd35b26b22f2c50e8b29154e178c646892f1262428c5c08663063e4154413882510461dac83a924518360eec49090c9093e07d43138435086e171c11e946c87ef448c7f38fea87833cbca2b42cf89d2134c1e084df059e117c1fb8313276a208c83a846118ce1f64644446188c219642d8851906264ed4411907518d6163462a900522b630322c6c313276a208c41387950f1a0ef47d0858d22b6306c207921a8b1b41d43ec4461860a0c4c9da85b10a32209c6368fa11585117e26984df08410b3e167842186062cea167c2cf07ef0c0c5a442cf86062c641de8313059e2d2c7f18b28859f0b3c5948891160d0f0627584d3077f0c0c5a6433b8fb21f0c3e4833b0d490206690826f01020efc9df8b6e877f09bc2d7866101f61bbc82b8823104a1754040824328a2198435683c1085e0efc682948707ee16342e284c1226e30c21fbcd2118750f0633086ad1836306458084c1086634142e28c1c877f3484583426f8b9a0fdc04081bd09f603ec37786cd09e617542d79137077e0f042c787f50866198482b88250f5e0bcc851826f1ffe118447788f115162da4072827b1fae07d4a36426f8baa16bc89b83b70096165485185d5226e16343fa814d17e6198482b88250ed6168c17f828508be17bc1378a8b16d22c046848c1e84df175489b858117e6) (ReplayFast.packedGroup 6 0xfe40f881f5205a00541c98375068e0e247b741eb811e3c34749812b010e1cb439c920927ba1904096847f05ca115c1578f791ec205246688496832f13f47ba4181811e3c347e8808f1e1a01ec6ff8181032e0abc0e7c14100d60bc20cbc7210e261c8c396808f1e1a3a4c09580e327ba0c0c0a74181811e3c340c0830d1e2906060478f0d1bfe1c8c39c812d1d6e06d47b3412d824a4782047c0b11d6e06640d181a51dce39247b3807b011e1c84389855e811f068c0cc8ee7034a3d9c0478f411c9209b40c092b0816f07f41d58f6e811f01440d18e4903323b9c035808f1ef202dc102853d032e0ebc1d581ea816f023c7bc8051016e115c0588eb703323b9c07281a31c920694023806b005e073ca5181d71e6200dc096820117c63dbc8d081fd80f60ebc7ba8f6d25f20d2488b412d834a3d9c035812d041107ae7b78f751eda0d243eb408f83323b9c0588eb701ca06947b3806b0252023c39d82b302163d84157820322f2528c096d0c104b1023e05b845701623adc22c8f6f025a3df409481991dce03940d281a31c9201ac043872503623dd404792dd1e62075c11182af26e6042c39b81ab8e2613bc24c81aa836339241fc91dd0303023c7ba412d875a39fc2a5838c816f066477380b11d6e03940968f790c421cdc7ba80b70346392439d872500f6023c054840d0301065e03591a0825b06640d181b100d604b402991a0825b068c7ba808f01623adc0cc8ee701ca06947b38e491b6a3dbc712812d072e065c37d873b1d260acc6cc8f6083630ebc1d58e24832f1c940fe417592363922035c1b1016201aa0aacee702fa3dea035ceb702aa3b9c03582e3032e05d40f5837d1d2506860dd8f008303364c38982071c2a4cb472481a1056d0556035818102aa3c320c0c06b0162047c75b82351c9206847b382b30e6e43bc38982b71c2a06047058e92856f3d9c0588eb700f2157a11ac06b01623adc093811f05c608341038e15034a3d9c0f582b31daa1cdc39d8d930a524cb42058f74840f06147bd41fda5f23dd20aac1bb02a906c6035815585c63c02096c1a3245901ae7b0812d1e1a05547ba8235033a08b4798806b00e601bc8088f411ef608340d8812b030e3a4a0d8c0cd006e0124384874f030e4b14749419d833a3df20aacf61025a3c3411a8f7d1c2a05540da81af1d6e3b9c0ce81a7841a4c8c7ba419d874a3dd20aac12d02733c54786412d81623adc1168f3100d601cc03790111e8204b48e78e92825b06044a1411f81623adc07280e105a23b9a058c0b1056e3b9a058c139010e07f408f819d1afe01b47ba815501723a4ca7887e91ec204b405d8e4923ba1c8c39680b082ab0fe4916933108ee414208fc19f010e07f472481550272073406b8f751c2a047c91680bc82ab067c7b380b91d2604e404381cd0176035c70a8077056e3b9c07182f50662053c7b0874505961c9497d8f408173060c7bd4089a262491a043cf7b0982021c786851102f2071c0c281831ef238547498089025e025a058d3dd1c160aa47b091d11e61025e7738e15012e1cb49ee8e0b05523d847b58f31045a48cc7db40978e324af2043c4fb026202c4773817f1c2a03140e087491b26081c0d380b11dce025c75b808723aa46bc26780b88163069c09884fb02aa385404f809b036202c472441b1834e04c427d81551c2a061c749809f01c6025c75b804f017e01ec94b81c1054a0aa43a38f611e621cfc09d822d029e01d417a8f6723b20b1c245816a834f025c75b81a703623c520d3c1a71dce0de47ba81870a0a38544fa8f7886f339240d38ee7017e06ec25f84fb1d260de409581c10e8e43448ee8f75245a4c3c2829474834f025c75b81a71e29025e7ba83ef1ef6061c70a83ef078a3c34066812509f607043a387490e6a364c1f992f3012e3db41eb930f1ede3dec0be85051dce3ab47bc43f39ef601e40be8ee687df0f1478680cd1ef6049427d8db31b5e3a4c07083ef1c2a070481087470e921cd46c990ef253e4b246ec842f055e19a414386570e221e8c0b5847d259e112a1f7cf7b07de14147bc43ef878a3c347bd84fb065e0f560bf8ee6865f11f474980e1019a4da43a386a92042434422b845928ea0cbc7b743c58a123dea1c0c08925790cbe95a91431c92023c99442d182ea3a4a15bc1791ef508760998e15018a07043a590d9121e3dbc3a390d107520d2c10e845722864b6c1fc8740843b04cc70a80c503821d246c987470e6a482c3104207a62239220efcde10e8d076e10d82151e623d04162822283530e8c1cb839d1ef23dbc7b6840508ce450a0cdcf61041a0874110922703ae081c1688f7d0a924a120a5c0cd1ee904c6098812502563d8475b8e9301d24d8a04cc17f1ef5009e16c81df004e090c919815d02c2173c04c85870c8a4a1c850934f0fba075c83980a307ae0cbc0a58255082a064c26183e919fe06a41e483810e663a0c7098f1b1e0a3c84789839d042604b415b414b83be090c919815d0b9e0b6419787dd03d24284051814b03260f1403890be8297173c0ef923302ba009c85082430fba41cc04c864502c2161c16c832f250e076c11584c302f2066c67f86450792052c27a437d854a4f7a0a5c64504ee1ae49ae8e3306fa052c43b8f11079e192c1d685591b8e12444ea89e128d6277a0cdc5cf03be48cc0ae80272142)) (q (ReplayFast.packedGroup 6 0x402020c0531cae013c718812500f238f46c68525011e383402088191c56012c7298349013201541ee8e5a8133014c72b8e53072a013c718803b1c9a1d54022c0451fed012e0298e5700a2390c07985351cc608541cd8fe107ae012a047c0791c7a093c1a0801080f301e40288e43009e473c718406b8e86054a01dc051009e38c415a803b011e02640358e2a8133026404ec1831cc1026619f8e3a812f0cf4008403b8076023e40c82a51c5500ee047804f1c62014472180970ee200ea04bc0531cae396c1cb8051009e0ad44178e3108b2397c7218213024e03cc1d8902d1c76143445b84130846107445888bb1c3e22ba047ce5b00a6395c027805105c60b5c71884591cbe390c109812700761dc441683b11c761434043c1a51b7d01e640c8e2a80e70a0c008406ba38a043a022c4470d36397a01fc2a91bb10056024911c80233dec0088f0d01623adc01f8f7900d611647b781791dce005404780730e4100560088f0d030a38540bc8ee700f202c475b803f1ef201ac22c8f6f08ae0114749811f0252005404384f122861264a3a815126660402047c405036101ce0088f0d030a38540bc8ee7008a3a4c08f803f1ef243bc3898f1f06062552035c0451d26004478680b11d6e021c3ff87371ef605e46c990ef0e2606147738e1500f2382c2af8f611ece3d940ba4045802202e4786403f9ef6004478681851c2a05e477381831d2600fc7b08e0b0e5e1c6c1c0403f80223c347bd818502f202c475b8087002a060c749812320124c2405d8f75012e400c261900127f6115c2338ede8023001c7738f7b094e06847bd808f1d6e01147bc80071dce05f47498149007e38540628131010e0044039806b002e070424781de802306840228f790d363df40478eb7000e3b9c0be8e93007e38540628033002a04c404384f308ae119c3ff8f6f0e7600440ed8f1480d706847bd808f1d6e01147bc80071dce05f47498f75007e385409880730836005c22b806a80e706847bd80451ef21a6c30d8f7d011e3adc0038ee702fa3a4c00a8db31b5e288451a8431233a1efc039845708ce470c7b793fd05560a7c525853f100d01ce30d8f7d0342023c75b8047008a3de40a4803f1c2a031400a8131010e125c91484f1075e0eac02b86871eda292ca12809d1e1e3cc4162924a80d70384086919f0e6d00fe7bd83d5000f001c0d0808f1d6e039402380451ef20524039814b0262021c34d8f7d033a00fc03284570d52043439d87251aa63cc41168e471c9201ec8fe8d7d093201ac395403f80e606840228f790d363df40038f7b002a0ebc7b681871d261124222803f008a3de41d78f6d00720eac7b78f75011e3adc072804705c6052c0988db31b5e02dc39392f907f60cd422d8723262e1dec14892f723d9023e0228f79002a36d404c4073808a3de40438e150152050c8178eb700e63d8405f808f092d02fe0228f7907260ecc7ba8d191ef901ce0228f79015240bc75b80e51c2a04c405f807307260ecc3428f751efa042c991821b042a0abc798924b1e8102fe0228f79010e023c03240a9829a06ec0c44099827a1a1c34986ef02321194161408f81ca04c422b86de800f005400380c5017e385401fd2c11c91001e7bd8007030e0054003902f1d6e039470a808f1eea385400a8841010e118401f80451ef2001c0a181bb082e106c06e81a7144238d403a403f800e01147bc8015010e3dd47bd8461007e3adc07281871c2a023c1eb841b07ba28847b6861b0ada4fea047cd6f13f21c54261873f14460c144aa400783763a4c07192090e52434439a873f0e5e00d40228f791eea023c04c800700f201ec70a8e4901a201340d48d6d1e2a3c04106814903b601d41d98f7c813301147bc80150262021c0a78151093201ac72484f1080a3dbc1d88099025a3adc67e8d9505a647640cd409985ce0c3c7b08f6703b61a6c7be408f808a3de422b846b240a3ada035c0451ef2005404392f901523dbc1fc9346808b3dec0228e9300d63b9c0d0814b037600546da8197252e4a940c482a91eda3cc41f58eb31eea196c19784711d6d01ae04c81a11eea38540228e9309fa3f2478a8f6d1aaa087475b404582aa3dec0c38e151e2a00540dd8f01008a3adc072806b05e6255406f874480d7061c00a8f6b200636e412b404581d2095200ac08f1e1a005472481b71e29005600a8ee7035e023c09c4015810e023c786806b008a3adc077813b002a073c7e8413b824a02fc1578327025a4c5c39b83f9035503be04780451d6e0394786812500d60c3400a818100f602fc22b84df09d613a432086a91afa47f439b8713029e0bcc19581eb01de0ef42f2808f1e1a36d40f8813b0c323c020f8c7910f2e41d435287d906062cca0f5c08f002a4d8c780413b810e3de46c784fd20e101ae00a814d014a023c46a4015802a3adc022c181036a023c0358f671ee209b409d8f4105960bc200ace9301c6023c786812b006a05340c0807b017e0114052810903720c340f587470e921d3486887350e7e43bc0548641025a053c2f28669051e005411d8e0b270107ae74980e3011e3c34095807b017e07040f587230e8602a40a781f10e6e43bc18193dc83e3060411d85e5029a0294047810903720c340718f0d025600d403d80bf008a19040968669051e0c0c0fd872f002a0cfc9c0401588ae) (ReplayFast.packedGroup 6 0x223c18388d2832f0ddc33285dd077a010ca539467223e1f043e1848309021e543f1881d07fa205c8ae84110826085441891d6829f13b433980532292053c45d88b3116222e445b88b51ec60ddc219908f1f3d053e276867300a2013c1588197033a06840a789530822252a0d0c95b082225920cec98b082225ca0a7c14f06ee19a42088137223d0606262836a82eb38fc7a383fb1e9105464b688d1063a219a09cc13900a6013427984ef271a16aca2341398976459a047c01d00461c74047413182a205d437281310cb2456c08980230042007400f81390fca19648b48907133225d4011806109761b044b2894106d23444a45897f0cbe45cc5664139933205544b28895120e2504445831910d904c608986e5026219640c089190272103c8ad88f8830325e42ea815512b6456c47c83bb226e252c2748040827325e448c85d522b623e41dc85cd0b1211844ad835300aa17ec4b841318dca04e432c813122b60602098c1130262055432c896d033a13a44ac81a122b624420d0ceab034106760aa819d09e5055625d8154834316d49f58872833b017402d805f00c213a442a4181826219642c481810baa067427488450776066e0cd8098833b06741dd892d100a25220cec5d50336209c04c94151291066e2da8053009a1e343d283e32882024c13b8f5a8263196444a8131125223b42ea85891226245c3869005077615ac48e4131912a044c098819b033a175c32c858909de068447988f7282e1b520d0c65922d216242e686ad0bae16d41dc81a70636097475482370cf2068404c85fb279e0f9c4bd41a192c60c4c7f2419d8cb2016c02f819d0b6a45a42c481a7050606820d3c3b9012605fc0c283e323ca1e1c1869438834317342eb86b3163e097446688d1046e0cec07b419d84de232426f90a311e623dc88988ae8337196448883b90bae16244a3896d0fb21c343e085fb130d04e637286590272106c44a8911030309bc274883c82eb0544089899712ee05d433986db132206044b4819b10a613b4275892712ae473423f89448337014c02684110836249ca56890c83031394429417582261be20aac4e306d5054608986f10dd604f64a2899f00a6344c4c8865f12ee05444ab8155295e249ca45896909be04f20aac0531a26264485a88270f1a176c32f802300c224341b4906f0b3e25a44c284db28b2249a0a8d0b5104a1ebc2ed8053009a11fc4078927288e0edc1e6913712d104c61b584bb09e9044e0a881310de61bdc089899702aa2594266884c82ab42d4411881f1281044e089815512d2176c32f8175121a41bc4a2417582ea47ac4934175928a10c4a0890b482ab13344294113861205540cb84c9111a044c8f5887e82ab0c242d981750302131c0aa81131119065e184888083030c244444175a16a0c242d988270f2a0ddc6ab815590fe221c6f3916d111904c6376813082a31bdc0a886ed0de605540ba891f132213242678963129e4f5c49d417580a6014433685570aaa17bc2ac8923124e218418c933d20ba4ed20aac05300a224a44c985ef231905460aa86f30dee26444c585b302a224ea0aac5070ce6014c02886f30dee19b42ab85550b26168c2d085590aca1a5c098805b00be0a0c1fc815502ea0604182885d22ae37742ef418186324264413862d0f4a4cf44bf83050a56236c0f0937a82eb265c4c288bf062e21c42d8866304f605ca0aac051009e452416e830d0526426441387a51146055446d83031135055699e830910b105466f38963099a212a0a7c461126a25d20a5cd13132104f625c836a8273456c933413792a611fc4a0413182da251a096c4f5210a13ca093c05300a2179c94840738bea016c02f827b00e5047e0da84708233175ca21410fa7d62682086c18f0c52064a085c4430af504062e782410b09038e333827b1216151482785832185034632b875c817f02dc0718af2816f3dac27280b70176040427d80b31ed602fc0af80d10df23bcc17a84df1f4e06d40db81a51d92396c790813b0655034605d810109f60c0c06840bf881a040418180be82033dac27180bb099a2bcc5e2916d176a04042728c0482032f447f784df17bd02ee1848305020253ac7b584cd15e602ec05b8aeb01de193c129410189ca3daa077c5bb0bc21aac884881b10261e343ca8fdd188e401c84c86cf014e09ac31187ec81c713347b540dfa9d6538206ed4eb16b9034657980b716422d7405f8afb01a22cdc26f8f6a81a31784189909b104e1e5492f8373081a494c6898b54817f02ec8b68b0e817745b48f140b9a3c62c3a05bc4e31ed502c67c092210d3902a62de947a813b10c41dd910e81331f044138cef0935023e33e87510d8901e63068f1880ab1f044138c94809725bc907404589ba005a020c3c900824d5451f4041879201049188a4280830f2402086590b1211848ad8a31112227fa020c9af00820c444f5404188c2010409b83c8808311844238a43008a28fc1e491970cb228c48ad89ff1c9628a433783f700821f0c414909513b60a4c87b830d276901169aa83c8808305340b493a3146100ee0208e3b013a00ec72680531cae0144721804f1c6201740108e2b239e38f40228d8d26a6400c73185410f724f2c44b8309132101160278e3100a2390c8e78e3d1b1a394c0278e310246038401d8e4d00a6395c292804506ba))) (q (q (ReplayFast.packedGroup 6 0x13e276884c8087010c42e807311b5010e021831110e1010e186866b0dc6164c3e84005822604c40b18005009e21e402e805b00be018402190c51bae2152021c04d00a60384a2383cd02a2010c475885d0bc620e42748cf1119d010e1898042809f00140b1804f00b20386494831910c10166a5789110632217a027c13110f10016098887902c6044c0028043809a014c4949447079a52bc7c985590bd6235c30340058262044c7d380531f460e5c026803b018601447a6804f1d8200140b185f5008601643da88191d4600d409180e1084e10a43cd8211041e364c0088f39265a093c70e40e180a63e8c1cb804d0076030c2fa805901c21c8c8ee8eed17823eb425381cf12c503860278ec1024600d40288f4d002a15b47d74059804601846c68f3900b20db47ce405980a23d34107803700a63e8c026803b009e3b04021834900b220647514059872e030c0918cfb00b210a43278763207a0dea002c163026217d4089805d00a60144021801f0046013402780610076001443c9003020e36341b68e87024e3b047d38f4d1f463a8c79c8f9d01860e5c070812303a2083c1a4870f00b21c2421486fd0ec60f641ad83db00fa0dec7f28986824f001443c81a70632218441981a109ae13a409c4005833a249c02680531f2600ec7d380c300a63e8c0288f4d009e3b04438814b117e049c8a4899103e6001434d8faa829701447a6805303ee052a0bac05300a201340ba41a780ba016c02f806110e60c5418888c111d6428c42a419d90e20c5418c899f033a214a0b1c053022604c4026803b027a053c136816326aa21c20c0c04d0076014c027818082c704c40898162830312f4762416382c6053c026803b00a604f4136883310f2053c026803b00a604f413683f90302071c8f2815d034321cc189885c8303013402784ef02be06e40dd886510e621a48aa886282c7053c026803b00a604f413688330cea053c026803b00a604f41368873060a0c5c42e90a310b504f67d383fb1f4504c609e816302624d5449341318226053c0988163030219cc9aa899110e2214c0fb819da81222fa0c0d355133d058e098805d00b6017c030816310aa058c09e8113107e0c140a780531a2620e440190ed1065058e0298d13027a044c0b19409064a06840a78305096e52cc4564163827a04c44948113029e014c6898da10642069a0a7c04d0076014c0288f5107f63d4a09ec113026201340299447079a3e4c2ac856d295e181c276876c82631b340898131224e167409e86cd0b3a06c2098c0531a260c34089804d02623e4ca2385590ada0f349aa8717029e241447b88f30bb6520a0a7c79f20b245c485a893a82631b34098814f26aa04f20a7c1310a5a249c014813100a6344c2968e0912ae24344c8830d0352209c3f181130d9a008c03088170ab2186c0b18599099a12d40a783691c4d058e2f0896922362512098c0531a260c340d488230e0241d4089805d00b6008c02f80610262058c8ae83690b3e257448e87d9126d058e01480531a260c340d488230e02008c03084b506d2167c8ae8fc7129a436c4bd414f84963774196413182261b3435d819d009a00ec029802300c213bc93a8457098a0da477c8fc71f9e1c9c7dd411380ba016c029802300be018408981310d76053c37c8d1302c60c340ce81b1030207040e681a910460da4380859f22ba25745e088fe839b014c026944709d20edc0e6896311ee073e909888c839b0734a3c849a839b189421986d320b216ba0e0c96d0eee24420d8c087033a52bc93a80a300ba007c0838188835342d484c891e833b45b418680531a26017402d8023009a017c03083690b3e06740d4836b094a511c27b843908fa2154420864f107a40f48a0891e8353138c26f81b10352247c4a7893b120a2ff44bd41b1925225644a3891117fa261a0d4d0b5239620a449b88ff123a3a6c4a6419d92f225cc2308eb50c9e42220b1c1130262053c35d86f9033a017402d81cd02c606a20d5c2931af1058e0898131029e1aec37c819d0356017402d81cd09c6058c0d88305218a232a0d8c053009a35d41898319218a21720b1c05d0226016c098814f033a073426f84e309321aec37c81ab0332014c6898051009a013c4c9895912520ddc6ba8f4f1d8639547df8eef04da030c0b141ab80ba016c0e681bb00a6344c01180610352138c26f84b906d2167c0d58979122224a45d88986835706ac22f891312562a0447941ab8c9e06ac4b988f90a4242d20d5d155122a16bc5d8894c8353014c68981a903560c1486288ea8357197c18290c511a23fb446641a9860a431425b419d833a0c2441a419d80a61aec37c8d1323ca057c0ae819d060a12da0cec14d033a069e18288ea833b0c1485a87cf11a1053e0988113029e139427084dd0dd62134020883f10862214420414f8db604c408986eb029e0674029804d108a20fc42084e7081245c4719883c833b21342d988451bce21020a7c6eb0dba04c4089805d00be13ac0a7819d055e0bc20cec11302621b7437584eb029e1a3427686d900b601840ce88b11ebe16b40d0c881060e232a0cec11302621b7437584eb029e1a3436c805b00c2067445a8f5f0b5a223418388d0833b19cc0ce898b129e18743288896833b016c030819d11663d7c2d688890606233a0cec05b00c2065c45b8f5f0b5a) (ReplayFast.packedGroup 6 0x30420f9c30d062643145d941f191160c341898319218a2a0a0f5cce11886222c1868313218a2fd20efc1cd03a2130c22b81db200a1f0c41481df19c2520456341df9ff640143e188290b9a077c5ad948114c9077e80287bf08fe1abc32b90a7089e0d6407e8a6f1e8a2b3434a8697053a03420e6c4fb0096073c0d38ccd0d5a07ac0e68cbf03be328c21786610da620943be8b3f0cae0c0ca198be506b2428c5378abb172644cc56641cd809613ec0e78ccd03d607442618c35034e17340e681f118c213a46518661073e44620f8c6ad0fe507ae1868313218a2f920efc4fb0096073c0e884c309d219bc32c85cd0d66077c4b790a3167e0c0c5f241df8cde333463085e10aba13ec0d38acd216a197c413882900461f8c381847d0356140c0ef842d0c8e10f421d8b3f0336195c17c8d4505122f920efcccd18c217846c7857b08f62e4c1428109067e0aea0edc081189d074627d81c0839f12ec0e041cd846e162c2c7909b274a209a0e0c5cd0781012e02589891469012e0258a210cb248c48ad8a0514a6275c445404b944217343598243246219646ed915b038205340bf8b1f04be08ac50293a30f8620a4529865922b648c444590b5061a2b349ba91630cda012a0e0c65922b648c41218a211fd60bfc186829313be070462786bd161907064458a528373169408341b1839e30945458319039a4ed40e88c23039e309454581cd04f617d441387a5036230749b68d1b1a02307c2ac8d2108c204640e041b1904a1dac0dc8ba916022a2c0e78c2503622da46848c1f03ab19b44b741d186122c020e7c1cf2462308a0e7c9f9039a1aec0e78c1709da301c26c84610822074427281a7098a10cc8478fa483a30c944b341cf89d627e20e6c1cd16020c2461141cda6aa30820e0c081070e301a0dcc303160106c685189f883570dcc98791250a8506a61dd841b0bf5069e03e8bc906062c9a03ec1a700fa286a0d3d0a3143506862618dca80fb090c35c8b7f27aa05740138161190e2c9c8918aa5183248cc319863b0bc60c2464291690b9a130423081a1104e20943ca87a50ed63424640807d18a62f6c92f8c8306e6524a0d0caa521461b445bf419d87460e9c7e04005800a0b62013c005004d066e0028244822b001408a4197800a14720c0c00522f505d6002912c82cf001483f4163800a15ba0aac0051f150546002834c8033001400c414f800a371a0a5c0051d7104ee0028600812b001404a4083800a020a046c005011904e60028dde826f001454d4131800a53ea096c0052365049e00291a0824700143624113800a45ba07dc0050c9103860028296818700148be40ad800a433a04ec00520e5023e0028166810f001489c407d800a444203ac00521e901ce00286a680c30014701405f800a43e202ec00521b9016e00287fc80b300147ec4053800a422a028c005203900c60028030809f001403a404d8c5e110a021c5e90b0900ee8c9812c80473ff4367402182763b3200fc5e304e20cf4825401d8be21912003c5b9013900160898005000e007403988730046044c0028007003a175400f807300b6017c141886910ce00ec42f802108360eec0cd88608077018405190a110ba0c1443884c30b95008e0898005000e0074039802322da217a011c113000a001c00e80730042218427188328043044c0028007003a16d4039804d0076014c028814f0772103c6fb8fc300424f1c2ac854110d619b42aa40218baa1ab43fc87f70fde3f7403e81d5212a4ed485a81ff06261d6411f401f822600140038021003a008c021807310be3f3c207801f10c1010e03984b510c6219c8b8885e804700740398023098221c2011c01d00e6515c438402182260014003801d097e00841eb8073009a00eca2b91eb0146249c45580228043044c0028007003a01cc01088728047014c0268e211c4500868b6805302260014003801d009a00ec03984fb07ae12fc0108113000a001c00e807310cd00867e78fc720f20e5c06184250f324344056401f89ae20ca00ec04f132e1e1402789971332017400f802300c225d400e815520062594083894112fe0db401094b1026e3a9489784c301f50086021801d92ea013c4cb86b31332007c00e802100461f942f0805912ca13bc32c90e7120e25048378ae11116198c23e830d011e22ea02cc4bb28ad013e184889a808713a44264007800a044c0038043009e248a021c12309da04c2003c113000a038402c804300a6013401d813d0ce6001c4c588db109a13ac193812712a5001e0268053010e3c740c0814f0272104409180531f86013401d805b00be06bc2758ef3002e0a0c00390f11f9904e60398868826301cc430412790da1c1445d40e180b2136441c9231060a214a02cc0430ce60384093805909b21354419883f02ea07dc4254059824e010c09890c502720164434906510c104e6339884b024e03840218051230104c609380e1008619cc028898b230221b2093c325109a0c94091c0731065038607088bb00e6216a070c677064606aa021c0e100860c3433581ab0dc643142f88673109620fc41b81f7029d03861868043218a20ca02cc5f126ed010e021830d00b220cc33586e30be22184339886b09d61364272886510d2065c433405980860c441868673096e19ac37185f1119620e426c84e509d6234c4688197119d)) (q (ReplayFast.packedGroup 6 0x41b403e807f09d2496441388230f1a1f8c83a808317fe4fcc1f040838bf2106c23093a3218d01fe7a183411da501f67398edb1da200d4095807d08ae06042748ee3016a032c7708419083603aa03ec0490b6a17545c5925902e6209c10a878d0f4a418c2ff944126dd01d601d800b004e090c0b081bd006e17d42e686b3163e097c90b91b70456041c02780db03260624260814d02ba059403e81e900ea1cc40ea82770baa01fc413882510461e943b5907501060224a2089fc81132e3c65c8ab71a122cea041d19d093e0eec0d8407f8baa1b3c85a866313b901f60058161006e17d43598b1f236e041c90b82430b9a097c115804f01b606240ae814d0326130413b803b004e06f49079163273e0c34398842d03c217549da8827104618b43d29075093a01f44fe919b288232da01dc00b007651bc005803b273e020c005802700fe3acc01b85f50112070435f81610d6618ec14c920f28ba08ac1178b1f0d46026c0c2922900620e0c1308a7480ff00dc2fa80890016070435f803b0106009c1218161037a17349bd898304be18ec14c809b030e00c490b8eaf208e0dc411986a308fa48a41c182611d1201fc5a6408980161734260944b238e05b4a4a403b8016428c1fb814d0526020c0138161037a00dc2e686b30cb234846e58731130605fc0f09029163e09dc11581ed005e110c01d94e5011201f461c8cc30f8e156c6644089944a282470d8a488107002c0de85cd0b8a130404190a30e620a4c1fb898302ca07a403ac07509e5020e04186af0016009c0ea8099011206c45bb8b11189610c432b866722662a5204cc00b004e020c35785c5098211845a68b9d0862195c14382e5173a4e7c562863b062a25bc9d38cd4811300dc005900301060eec20d85f5004e4e7c31d896f011216d4078824302c21734359809927a60f7c0498359163e097c71c91b70506041c06d818905ee29ca04cc6af0f161e3c40093eb155a29e45688431287902262da8a6915ce2d5c9f583150f12038a041c00b006e17142608027037a2d0c61c8cbd0836020c5cb828705ca2e5c61c85b5273e2afc044863b27d625bc3fd8cc9229e1dac33382b88107002c0de90a31471002e9188083001602642609457227a133410c40998106002c01b85f5038212ec5f483031685020e0058083013248c42e681a11a42310204cc083001600dc2fa84fb013248c40e084c306062c4204cc4fb0106002c91880370bea07042618bb68107002c01b8083013248c447288e9150e16d420d93eb0ff241d413d85d9077603dc864849f047208f421a843728d902662e6923117a62fc40b6944a8107002c01b8ffb0de648c41df808314d22ab401b841b24620eec2e68657136e026456885d3027e2b2c0d487c1200904fe2ad813e8133106c04c87c10fb2433455184e9156902662da83bb0f1a16343bf83de8107176413d823b01ed002e01b89890cb23fec379915b01060264189817b039a002c4488460801716d42ea91370836222c00541cd862606c4099c431026505ee32c915b07760ef4040830315fe13a44de400b8d4a438c8e4800b1a0504ce80f86a480171f0c3c78133074e12140df849f27a6002c3d940999ff619648ad86f3006e05ec04c841b084105ee1818b0481330c4c0d38ffb0de600dc210880502f602640e6830314c107362da830327d62c5ca1c87f682f70c0c59a409989d20c0c4e240839ff619648ad86f3131200dc0418bad17c216d420d8a7f27d61fdc7ee948081073fec32c915b0de600dc04181b108c20eec2da841b01321e949f58a7c81073fec32c915b0de600dc0bd81cf039a3fec32c915b0de600dc2ea81d1010612da0e8c3870aca01044f2870d13d9073e0e68ffb0cb2456c379803709d205ea0e6c5cd1ff619648ad86f3006e175404083bb200a44dc3e08bd70b1a06a45ec417b88621754872845509361f0c83a81cd0f8220044148791291642641ff862302f616d468690a504c6171a0e6c45521ca17545d38bbd01321c342fd8bbe810710c428d865f216a41bc41288231186231c574903920ea0a2c146919d15ee126a01bcd21006e020c9aa8c8b2462196466c81cf22b632ec61e81cd21462b041748b98839b32ec61e8cd919162fb473494190cc20b3c65540839a42010401bd355006d01fe5a18b2316222b84599404b82ba090c0414037a462012c0e884c3039a00dc0d88c9d03b61a9443787c3104a43243b58c7b0c4e01fc3b3866f03be2f3c1818b2e83bf32748518aa912de2e0c5978d091599076e1868313218a2f3a03fcc9d127e24f403f84e918ad01fe8648437086a0eec24f86af0bc201542c8878d0f2a01fc62380a7200d01fe03f823b047251b201bc1cd03a2130c27d804b039e00dc0ed900503e9076e01b81df039a0744261804b0f86076c62781f30d49076e3e287790f821e3427d85cd077636f4897835b0b7227bc9d2855908fa46d41ef81e10486024c27e86590cde095c35184e904ee0b8c5e18344806f077c0e681d1098617340ed83bb200a44bc4f787c108fe00dc9d28cb312a208dc5f541df839a074426181eb08ae077c82081da83d7012c0e884c3039a07ac21886af03e2313c65990050cde1efc0fd94c5180507ee851939f174625bc5ad8285159a195c8c341f18096074426181cd09f6073c0f885af03e61a943e181f589d2) (ReplayFast.packedGroup 6 0x3ac2116c609040e1d6a076c22302d21a5c791822300d21bdc17e8227010e1adc0764227834a4022111c00b017d03b60768188843b11040cd41db8016294207cc1db01f1086600593a8801f003c91d88fa84273f7c351420f80162952106c22b241d082616f825c804710342f08022840f1294089420586260c6401d420194c62c6c5ed8b0883ff199428541fd8cfa194a0fdc309138107e61d1835e83eb1814305858483e7030498841f180a613120f5c6eb10ed019e277806710f107a675182a91e71078e0a7938283c311f40ee41df885e202c1bb847f0f25077637b80b1079d076e15282a91e69074e0a287b883a305740c741cd8a0e1be20e0c1412779010e35a8042833b079c28a40b1816219c40e640b1835605140e5812d038e4d5437b869d0c6602c40bc91231ed502c637b81ab028a072c096819d039a0bb42cc861b0382071c0148527016213e20cec1ab028a072c096819c839f0e44a0f41cd8dee06ac0a281cb025a448430d41c18dee06ac0a281cb025a17ac0f241bda6d644820d5c6f7034104ee28c8655050e5292058c0b10dee12cc25584930a1a06aa058c6710dee00b430d85990992132c2ce802902be05a48d7832d016207041b781bd0a2a0ed409d41c18ce200bc0bd82db0c663fc2058c671072202c4017863305b506f6249814e835712cc4b086310c72052c0c5413d827a39420d4c4950926053c37b8d808343014c28a412f86ee18543dd40538a0e01d425f84c1096a079c2a881a109b2134426a8bfb146e281c2f491a70bea014c52385190b7226d450b823b0bca04bc51641a18aa2068426085070a0a01d425a81e71cf6001a0d0c551096a06840d386ad00ea14140f384c1097e141c61b81a9194a479c3308abd2836209c412862d0efa39ec5a08cc10caa2c741ad919b054235aa0d4c1a1096a13042698a368343079c26085070342133c2a881a90f4e38220d4c1a1099e135c2a884c1145a06a421990c90f8620a4a0d81a109ae154426089b48353068426b8551098212fc50341a18d9a079c25a81a1005213e20d0c551098212fc2698361034231f480287c31052520455941a1877650b489b419d8dee17a40f241818c9a20520bdc43f06ad05b631981dc82cb0c5c449413f85e60dfa05dc6bb017504e602c880c826b0e640ce40ff806603fa097c6af208904763578bc682371a2c22840f7856a3932075c1890806064a003cce3000e333a071c5c107d9037e13386330c7604e434f400f872e003a06ec61926c5033606683a301d50326165822724da215a05ac12f006a0e8c0fc405d84560172048c9b10121008e011861f228102661dc85d70b6a1e343ca87a50b220f8c80382630231020e06f80dc80ff0c244e840078106001c0058027180a0c24041807f15f9020e182800b27b101fe0138007810601fc0038431200a0d6c32a87c10f7e18b43be919b0552114a044c00b193d020e003800b0612327a040c00b18a101fe003800b06123142003cb11000e16e4599835b077622944548519200a36f489789ef0f821efc3e1855904360e9c3c6877d103a0f7c8da8efb019204bc384874f00fe171c2fb85d116b602048ae8b5c810304d42df861280ff074c0f1400796662c445a6800708fa11fc59c866f1b7a1c342ac8b5b22e22d7432c86f10d39001e5888b4d1a222c8c21885252102001c3f0807d0ab245c45ad8b5d0b7e17ac378861280fb2d3420d8b1080a727cc6008bfb00fa1364275940909ca13b401d8be700a62f145ef8b6518022ed421590ff096d01f637586e5180101d6282816a80a72f145f38bef17ee34445e8403b80162a141848a58806f10cc6a2400ba46217346e580750136024c01d800b004e05840de80370bea1734260817f030e448c9198feb0c760a4c018830d00a609dc1279217208e3abc078823306e24fc423e922907063d642fa85f30b2a0edc03e81b100fe303c5488ebd1a362dc435e8c3280ff3a248718b0680fb17542da8099249d014e03e800b00ea05fc7f5830d006e13040b0809b246600c489182930c8e18ec31983f7030e061404f80930076175401381bd0b9a41b403f80810b6a020c078896f24b2209c412878d0fc61e943b5808906b204742ac8bff1a0249341ec8f43218e014c89b8ca903560d5a044c5b507ca0f841dd841b0111020e907945d045e48a49f8407f8526088c91980310c8e18ec2fa845700fe3acc907945d0706083411780b501060e146f740838bea17cc2ca83511c82020c53a8099881e303c20d8a911a3631a2041c0831e8629d2041c0cb1c8a3da40418f071d1e3a5c4d24083981e2a4475e8d1b05ca2dc203fc0f112de060427485f320660d440da847a80fb002c03a817f07ee00dc2fa84c10136061c0c2809f0076009c04180f100fa0a0c0408457030213a405a807f1dc2032c7688ee3074613f407540838016058404d92330062448c149863b004e00dc2fa80830132411c75780e304664a2c9f883852451038e2fa921706e20a4c7579047049e414c85c93f124520e0c0718407133a3af2071c33f1dd239d476c82a91d790266005912320da3b44a2e8f088107002c891803704ee41b4907945d045e3c2408d407d806e16d4005807502fe3fac18685f50982026c9199123052618ec31983f7030e061404f80930076175401381bd0b9a03c44b7897d0506)))) (q (q (q (ReplayFast.packedGroup 6 0x2c449ea89bc800702ec0b4912305260a14a54830d013a030c18486cd23561c0c3d4826904be198c3ea88230e02008c58381b11612441432785c9137a2c342bf804b09be10bc001402381760c2489a8b2b08c2172427f802308362704589804b165d097e56f8adb15ae193c12f80ef15c6065c56c42698b6e19348ca86250cc62b6c9fb8ad684bf345488242539e663ca205dc0bb29d609a44f185b3060a0c2412f8aeb09da26ea05dc205060a09a44f185d50612094c05d4269860a0c2405d8269010600ec10285e304a7520c1294269860a0c244dd8305061209a42768aea84d3097c2db8bfb15e9097e18283090176379c1294233a0ea1c04a3e90ae844b45cc8a1914a84370ddc6e641e399da44220f0c2430b9203c4824937a837339bc0c18ece833b44aca39912882d704dc891412f825e13643ce84d90cd605ac2f684d1025e135426580050612270c4de89bf138a3564866416b89a204bc37684d509b2132c0b58017044a09ec008819d039648920b5c4d914961bb426a84d9142a132c51a84d1145626cc0028a0522ea433487989de825f134426c81db09b20c6c0b5832305f20bec26a830109960b8c1de812f055208fc143866905ae14e40c38519133504be2f2812f081e001410a416b8dda136433584d506020bec86086e30552168c11f8c1524ba0be209bc63304ce1a740348cd108f204dc0e4816b031902ee05d8af08223478c0dc40e581b64892066c6a300021a72060cb430612097a03dc55903c100e62f481e2801f52e401c8f29019a01ec11981a3024e0eb47e38e61001e3f3a03dc0cd0252115c0088fcf019e068c0cc81a51cc23be47d682691fe61c7a01cc0cd021219bc22b83cf0d3a18cc315865b1fbe3ca40d18199034a01ec09480471faa3eec7308ef900220e9c01c80c101ca087c88a407b828a04a40849121055e0b847d6811120521cdc39d871300f63f547dd8e611e76086c153407b9de2396403d855e86f31a442cd40cd86f23ca47e98457297603347e74379833e3b3a12ac47f0a2d091e17b825d045a0a2c138824704a90dde6b484fd1b9d02e630487568017002c05c41f1801607c2003c00b000d03ae00580ea8107002c04140b7801602da1bac00b0ec10dc6005851e86df002c870413f801604fa1b6c00b1e2d0dae00586ca86d3002c7b5436180162bca042c00b010902ce00580b28263002c098435f8016516a1aec00b28590d5e00593aa86a7002c9c5434d801642da1a4c00b11f90d1e0058850867b002c427433b80161be219ac00b16c90cc60058b94865f002c5c6432780162af218ec00b14cd0c6e0058a2c862b002c559431180162f12183c00b18bd0c060058a1685fb002c59042fb801626d217cc00b13c10bde0058cd685eb002c5ef42ef80162bea174c00b11c10b9e00588dc85c7002c51b42df80162f9a16ec00b19490b6e0058cc685b3002c5ac42d78016288a169c00b15550b460058b9a8597002c5a542c98016334a163c00b19b50b0e0058a76856f002c5be42b580162e92159c00b17dd0ac600589f28553002c52642a1801630fa14ec00b15850a6e0058aa0852f002c56a4295801632ba148c00b19690a3e0058c04851b002c674428b801632c2144c00b174109c60058c7484df002c569426d801631e2135c00b19d5098e0058c0084c3002c631425f8016333a12ec00b199509560058ce4848b002c572424180162d7211fc00b139d08f60058b368477002c5a0423980162d5211ac00b098908be0058c12845b002c626421d80162a4a10ac00b140d07f60058c36839f002c5ba41cd80162c3a0dcc00b176906460058c48830f002c5234157801631c20aac00b1889054e0058b4e8273002c656413580162fda08fc00b19b903fe0058b8481db002c64d40cb8016325a05fc00b18f902360058b3080ef002c5e8406b8016316201ac0c721d5009602c94a302aa0c041e883d300330a6c01840038b5e2ce45928b150c9e03ba000c00b017e044c0058001039a05a436e8fea80031a340008003087e169c111400380021a6401a84df0006183c30482ef0dee1bac35b86830d1a1a5c01280e10e7a06e4220803100d6190c2c283cd096212a400c805b0322093c2578295039d01ae0008003004a1adc070821d0e79009630786090d6e00941e9819b0b0900d6005800300021bdc375868d0d3200d402080b70526169c92e82fb087e023201ad1f10d6e0afc16481fd0946006200ac07701fd003e22c800e8007002c00086971e464a0405f40018dee1a3434c8697044608b407681690c2e3c8c66880690d6e126409c923305fa047c1139351221617ac2f3904d09be06dc1c781870196180c179853b0002005400181351eba3f2a00acf3f002a054c3898749006a3c2c9928f72806b0d0478140159dca084476e4003802a000c244806a802b00d47408e9080073b941a08ed6800314ec06586031e460bfc91982f30bea00040ab8015042a08bc00191d6845f00d473983411ce1085610f82151db5005607281530e861ce43c0801528ba14942b0821f042a3cfc9748f3c82af0e941d38e6c802b1d143a18d5302ae0054244821f1e59055e01a8e6706823a12000c53b0196180c91982f30bea08bc11a80010007149432e937c800315848eb87e7006a0004001873f02ae399211ac3a7074a3b1a117c21f042a) (ReplayFast.packedGroup 6 0xcfc78c80df22c500d6019816902ba0bcc751800322c6090c9ba8027033a3b0401a8f3903d20c2c01f4035a242051431d824f041a064c05481e725d500ce01980531f5900ce01a801100fa3874063803300f63c5478c80171f56051480480d31f4e03cc72881f30e321c546c990d101260fe409e8097016a07e47518ec101d24cc204bcdd5042e087c1088f391f5e3d34299854b24420b0423a409381e600440638033015609e413280b503f203240dc403580fa01ec78a8f19038a387401980171f56051400881990346067c77680f31ca23d5c76080a7025209e413280350726404203ecf151e3206147d6407b812e3e22034c303007501560db944680870c54148823d065e198c2f18371104a1dac684829502ba179c89193d5022a0ca431d82990aa6405410140178a1a051c00b90bf0d321a6c30d806900860044199824c802f005c2478055028e01a434c8017091e016c00887b904ae06141998fac80ab0bb4093401780aa01ec2d7801700d206ec0d890c5022201f4001903f010101f600182a080f7051c9148093002e020c03d869900d2051c91491a9075e01f4049d0a305e101f603e80030626098c15982f5127201da03ecf9d1f5a3e9c0c283dd1c3901ee34c869b0c36036c056807d0b2601ea03fc36f00760c64147407d8d361a6430d80db015a352c00b84ef00d243141114055a2da46a41d780170146173ca0384ee802f1a6403490c1002e13b43438879247213942d1807d00aa0ebc02d909e80fb000c123407b83ca485a034c69900d2089c06d801080d309dc34d8f65044e01b406b80690d261a1c15f82c5038a01ec35c86e91a4501ee1118ea91f0e4e5c19686b508d2477a005c00b00df0c0c0884063803a083a02fc6f71f2a00441a18f290392072c0968d5080ab0ce491b40498d5a03445a9401d8092076c1ab866b00aa196c00e86ed0e1600440f380f1242e017c28a401d80920d5c00e87a503b60bec2ec804128820854013836880ab01241ab801d0f4a1d7c0ed82fb0bb2061c2d881710bfa17fc1548559278207bc00682b100c61bb402a40638092076c17d801d0ebe0d5c3d285d90b6217f42ac817105524f040f7800d05624ff42f685ff0022469c90b9023005e1bfc02ac04128821044037401d803a0104024812f00a9007602a804903b6018c20880230836007410a406f842a007401140638f9a018c18d8ff905ad018e03182e30f820b5c3ec84e70045018e3e684ff05ae11fc26e831a809308fc02483030561012611f82d70cae012417184310d5e1bac4ca82fb05f226043d382a8804b05a4012404980aa012402084dd17f61bac27089950636061c01182fb05f20b5c5fe8215085608fc60a82a880ab0ac4028c303047d012626582e317f6167416b8187042a36f403d912e8087000c0ed402380060c0200fc65b019a1a842b6833a800702ec013801f01760c24011814d02ba0144121804300061c1c5e08b0c80070c2400180bb2802008e011804900a301f403f40498046000c18489c50176008c7f5830d06122f044de402380fa01bc00f833b000602ec184802321464314891804900220d040d28f2109d21b1a024c6330cde3abc8db80df242e099c0a582350219008e05d90a300fa01bc00f833b00060c248629123061a0a1431d816d0046172407885371bc6078429a812700923abc141900104cd012607880110682498404f8f1b1e023c14790804f00a21a6c0248211019e0e740908e831e4a040a011c0630045007e03e806f000602ec184809d02ba428c91985c3004e43140259123061a18cc14280930b3e25f41ac87b1028205ac5828a5b15ae2bfc585886f20ee015485681f7104a1d7c3b5801e82d7000c184816b167641ec58c416b80060c242dd8bc115ba2c5c6b1903b267d0506184806f00fa000c0608b4d162229a45918ae716ae16ec119840d0cce07dc3b487cb242a140a049c02723ee024c0318b4d16222c8c5a885bb19ea4184623406380c60af456e8a6103022cf2031cbc108e62c2456b85b700c5027604e80ba821f0a045b1407d817601f443c8325013b000c1848027138a26f48b889c080fb02ec9ea806f008202ec0138309139a07ec184807d083626f203ed10510361e942d98309021d01be05d806f025e014c2f486ed0352403405881dd025a0724129406f817601f40ae90a3038e15440c7818d02c24e7c04f9395020e18ec037814102d61bdc1418f8d067e4ec203ec30913a202ec0138003061227044de89c527ae41ec4e184cf137d010e186831724ba26e2011cb3901822d4444f8ae6800702ec04e83090006008c00180bb0612010c59993d51381010e2dd80bb02d2448c31d86330006010c08984a501860c243279135103618b403e8b4d019a15648188b51206615b42e881e304d101f689a881b0f4a193c05d94a90006044c252809d01860c2427086e1065240cc13486c704021b0c89f8a5c8007000c36680bb008b05a41fb4003817605a404e80c30612424427184df14ae000c12f87d510461c040228b07036211fc2d74045a2ba44d45958b1314be2c947ed8b2c808711f405d811302d2129404e80c3061252a412191230526000c011804504d2065c2e183290bce442c0218b5709be2ccc5a68b231672077c3338ae6808b11f40228b3300fa2d34880913484d32d6c9ea89cc8047)) (q (ReplayFast.packedGroup 6 0x20409781fd08661abc09e81cf061e19a40a38155043a1c140c880db03de04ec0e640f78006002c0b2808081ab13ac00e40638c76018c09b406f863201ea005c003039a0874005806f039e0c5c33191bf104a1dac4628d0903de084a005c217054201bc0e783170d9a1754069801d001604440ae821d273e09ec31982850c76019400881cd041e0aec0ed810b245e04243508eeb0296035410a8f8f1c2e268c07b406f803a0734851806e842f085c08883030399085e10b8041039d085e10c801d099a07f418b8663045e085ca18421989ae007210bc2170b5e208c83a9467045d085e269801c842b073c35e81b08427036c0c8400b85e6002a0f0c1e10d4107060a781c083c307d435141df818a033c3359238830f05343de40618392072c03e8061025a02740494177a5e2096c4b5417389be00720b5c4e3003903960728010823310442eb81190afa16042ac948d07f9059626c801c825f139400e412182be007207dc0b50241030e0f081de809f250c027407d839204b40ee406382c24e52028c30d218a0d4a020c24320860072011c4ed003b000c02882b1003a507400e806305c60144158829305ae090c8b1817705fd007617c801d030e0b5c011831b085e01f411f402385ae00740c3836905f2018c18b823f00fa10b421882e3098e01048b584db042a008c2dc94532076426203ec0630cc61ab4869882300c60c5c33191bf05f5007603e8369047e172412186b9003a0be403183170cc6009c0b087f1042a03ec01185e120aa20943b58921025e030c171941905ad04be03182f90cc60c5c00e85e120aa209c3ca83690082497c1b9939f043218ec0b5407d86d20be403183170cc6175482b882710521e943818027042a04bc03e8040825f009c10a80630cc60c5c82b882b0ef208fc14382e50baa0aec1a3833d09f604940978344824b16d4331831720ae20943b588270f4a17541a081250bfe05cc1d2841f02ca4c62108c34b2602084a107c1cf05ca0732104c23b05ca0cc201fd151007d03962fa80e480ab015401f405f80be00fa021c043007d02e605c803e807300e401f40e381c600fa087c10f007d00b6016803e8403082401f406780ce00fa0fac1f5007d07fe687803e83d707ac01f41ab835600fa0eec1dd007d07ee73d803e83f3148c01f41f3a6fa00fa025c04b007d07b6364803e83d30ca401f41e78b3a00fa014c029007d07962fa82ce83c717d41ba4009801200fa0f0cf77007d077e54c803e83b717d4757416782ce00fa0b1c163007d074ea23803e83833cac01f41b9895e00fa0d4c753007d05460a8803e815302a401f41a19c6e00fa0a7c14f007d0286050803e833b31cc01f419998de00fa0cbc8d7007d063e215803e8303350c01f417b8b3200fa098c131007d04b6096803e82e3344c01f416da93200fa0b5d493007d05a6a34803e828f2fec01f41458ac600fa07dc0fb007d05069af803e827b502401f412f8bea0d5a095c63d007d04a631b803e824349dc01f411591b200fa085c5f5236d040e812803e81e742ec01f40f18b3e00fa076c879007d03a66a5803e81b71ec401f401b803600fa06bc56d007d034e2fa833a81a3159c01f40cf8dd600fa066c6f7007d0326308803e818f17ac01f40c58bd200fa05dc5e7007d02d62e1803e8163170401f40ad8b7a00fa055c579007d029e2bb803e813f0a0401f409d84fe00fa04bc613007d024e30d803e80f7000c038d0c5064a0a5c19082c30cc60c34038815d022a448c013829b063a0a1431d8647043a0b9403d829d018600a41938773062901ee1ae829b081a426415d8827105204243ca870324be0dcc689835f08f611f427f4071a18a00fc03885d506420c3403d800305860a7493d8027104e20a410e87a50e0601f620d94410682140a03dc03f00e20c8418680c300060b0c193927b104641d4013821d200a0b4a038c03d00060a5a00cc299003100f69ea803c80db08d4a5d404b8b86012a032c63b02d9016e00180b280a70f440bd403f800600fc0ed805321460a2402d825d09d609ac18b82d90d7a03b202dc1db09be014e0ed80530512428c01f4053807e076c02993d504d5014e01f828b00a60974137831f1d1a009c1164053807e030c01f81db051619a418b86d310521c0c17b8027045a138c13886e701d900fe131830305b100f6366800300c500d62748d8e80670904046823b21be0732017c2d520320fc2015c1430edd004e01f8f19067e3e2401581c1002500ae0198f19067e3e241188dd5005e00ac9438223006a01c466892350ce2014c1b08079091e00f2029c23100da124c0588282806b4a1c1118f27005600bc0198f19067e3e241188dd5006a06840a482f1246a19c4269803d8d26042a01ad28706c201e40198f19067e3e241188dd5029248d4374806480273a8c019803d03d20a94115825103da3e24009805b03a619c429b4013806a00f4001822306060b7c75182ab053e05346e980530eea01dc159801300c6020c86084eb09da12dc17a87ad0621014e0198035007a07a41278193044608d4019803d03d2093c0298192807b00f40bf8fac807b00d4111814d1d46387401f8f19032604ac062920d0e9201ec01e823480f7088c001823b0eea02341658013047e020c86084eb09da08e411e836d03fe02ca01fc1791f5900d601980351f12) (ReplayFast.packedGroup 6 0x9b2025c0230481005e7de8017095501160018044808f00f434f40458046012c02382b3058e0a7418c80570592421c412876b00460b1c02290a305a207dc07f4057800a02ec026c20703d1012e023800900060aca023c2f306c1008e00280d5004500e62dd88bd232900ae33d8d7a800f0074271801d04320014063803d008208d400380b50342125c8d48143031a06bc6f24007808e086400e8041046a002c0048005004600f403f824f03024fec0038f991f0a3cdc1ad82a302a5001e0028047049e060410c824b003a02bc05a8009004601fc020823500164004914803d0656001c01c804b01f200ac08d85a900a9012e445823a807319c411a80c701d2006c04b8497235216143478143079606340708038808f086400e8041046a002c00480050046031c01e80b5015e01fc02393fb00960eac02b81151a5601543458681065616a41e580e10af603d42878354809708d424b91a90286064a023c0f103020ebc02e810c80830014063819d008e03c40c080d706ce0d940cb87d300ba1a0402092ff03ae028c018c0af006205640c44047800a0f0c02082d50059010600283c303a6068c0d680a303fe1f4c0c4403f80de007201ec699004d00e6026857a805b028c0ff4027804e00140a4869b012600b4282803d014600e201ec027000a006c00b80dd031100e611a81bd044500b6002869b012605ec016801b0d261a1c0138149002e038c0058e2702960cdc0c64027805a001400b869b02f6008c013817d02fe14140ff80ea8047008c076402d8d0e00140a483af092e079c01693fa804f001434d8093046205ec0fc801b0d261a1c071800b1c4e03640ba81a9004e088c277402782260022011c023000a033c01c816d004e00140b2812f09e206dc0d78039019e063c91081df00ce19ac35a803d007e0de47c8805b067e3c7201fc00502ca04bc27881af0072077c0518188807b028c34786f5031100e60028165025e13c40ef8027019e031401e80390d1e07c4a5d4039800a04bc0628165019e009c278803d014e06bc01f81eb000a059409784f103be0014067812f0072050c0f8818c807f00140ef80cf02ca04bc34d806c807b0014019c0b5012d009e0028165003a00fc1b04013839601f2004c005008200240b280cd00c201d400e815d273e018c0c64009807a01040028027003a012c862939f0c8e00240198067036a004c6e4804703e20742023c6470c7618cc12181610d72026c00c82cd06a203c40f481e1017251749a54033834a4312004c01d218a0694002801d009601049cf863b0152019406d86470c66009c12186b90066019c00982670d3a3724668945d071600240f940338486043c6fd8151002708d407b4011814e124c0ee4005800a0072006c06906390016044800d000a004400182c7099a0304218834d0482001c32b80830482009c851807b03aa0ad44c0828c800b00440448003000a004c01390a30596002c12284cd047610c4725823d0a8e13a417e4013800a004400680890006004c16582ef047a1334189842f0cc208ec01991eb00b6011c3de40138022000c00984d30565004e00881e4800b00148518223000a428c001801300a30c0c16f40138606000c009808900220014851836109a60bd41888e4b077a002c2508047829a4dfa009c00521460044001801306060aca009c089000a428c00191eb0016392c269830305e9001600980110112000c16884cd0662011c02880051122002a023c3030669004e2ea80130022022400190950cc60c5c1728287104a20ac15d83030eca1de402382ad068a0494005802722da0d8416f91eb26fe10c40c3805a802709ec001808106060c72008c01105e6004c00680828027004404480030626026400993b5104641d405e87d9021102f618182fc802702640088313001a13ec06980890006004c0dd916509d20b7418a850104f611f40724013817a028c2e783c307e20044189800d09f6034c0448003060613a49da88250efa03f40c481af002503f61ac80fd06da113206fc303047902f604c800d09f6034c005823508363f3a04cc4e30006022404c916d001624e426f83068133004418986b1001a13ec0699099104e45b4208800b1bee0262008c00d09f6034c040827b002248bc08580bd02ba428c9cf816103b6041c319863b04ce037c0a58188817b003427d80d3010209ec008810b245e000c044828f00fe02f4099811105bd02f608882df077a02f41884111a2da137c005893905e902f62c784fb0776002c8bb80a3104e1d7c13980bd1c3a13a40d284970ae100360448003007a13b4272800d06220b7c26c82b304aa13ac17a4109860608ea006c1090222000c04484e5001a09ec0f1825509d60c52006c4110bae1394181823b063a1f641de87c10ebe1e543d2800d07fa15f408c854104710446001816506060b2a084c4ed007a016a07fc2cb12420b42044c003011a0424001811100d600f4044802721460b4c00580ff19f22f6a088c4ed0006022404684e309d2069c05f9415104641d4866800b004e0426181807680df01bc10240f782ba05849ca818c810301ec01d400b803a002c001808101ee13ac2d740f7800603dc150800b0102042400e84ed045e13940fe82550361042600e800300160204084803f02210426001800b010213b4001800b0102033c001822f0016))) (q (q (ReplayFast.packedGroup 6 0x13c0008045001208d4005847f1fde00740078261000e00fc8b28fa9037e06bc0da81b71dea3b2c75d8e5c801f013c006c03f1d19002600080690002019c00283c3001e000401a81990162028ca02809f280e005400481d31cfa00c416a4009801a00040208009000a003c01a8199280a00541e180c7009e01140db840502e2153408082050435003600280a50162028ca03800f000200d40cc809f013a02bc06d9027036e06cc006867100560b84039836301c100360028001280a00540078041006a0664004804f008a29ac57688270ebe086c0948a6b04ee08dc13980030019002600480018006005c000805100ed005e0278001003a428c002804d025602ec1b5400182d60484000806f2122088a000c00f0002005c21f8019004e00741fa84e30016001400d8019002e10fc0078001009e05dc017817100662e2c01b401b810e005a00cc005002e18e4318800f00021adc0788021003e0d9c37a91a90372006a00bc01d000a008c00b8019015a013c02284e322c208940058aed10461c0489a80b31fde0192011c005002e00640788359009e01148b5800b261e05c45c5801d09c601ec8df882510461df4380913500c2010a00bc04f008a008c1798319002d008e114802309c64584327827501de002a00cc0050d6e003c01680d1014e1a2401c807d000a0c3435b916b004a495c25281f504920064029816b071d00e6002800f0d6e00b43448285009e03445c5855900aa45ac005803915da209c316903102a6047c024813880ab05ac002804f005a03445c5801d22c2002c0198037807202ca016c04f005a00742719161001600bc01980b3226a204c7ee91b104f900ce0228fef2132209c411878d0e02516489a8138805f013c02280230c9e03bc13a402d800a003c000804f008a45ac0058ff505324fc4914801d09c601ec10185e301b631dc41288230efa1c0489a8058804f33149cd896a8043001406b80f1087e4eec4b5401b887e11048ac808f097202540c5400f8006003a00bc0810039003e00b801d003611f40138045004201a411a800e804300140638033000a007405380ab024e005c00d847d004e01b40224017800a007400d847d004e005c02280b1004201a40b483c301d202ac06b8127007e028c03c802f00a90086002801b08fa19bc079801d00b6009c2748021022e00b416a80570c56029c34e402d800a19bc0588017005a156406880370dae4cec0508130806f005c16d8085006d00b6002817b0059008602d802700c5006e00e805d0036016c0138017008a13a416e806b017e001c28080211f5501ae002804300cb037c17a405d80b6009c02e806380ca018c0468303001201da032c005002e08ec1308209066242643318287104a1dac15c81ef01b60b6c684832680c7005c09983bd05fa276415b405da14600ec084804700a30c0c0464047802e15d405e403b802e0c4416f857500ed006e00b803f000a009c22b80690076002c1e180170cc21b4c41287af003610cc22e837300aa01047d5401b800a08ec00d81290486014201dc027002e016c746823b00a2009c0044021835e06dc0da8ef70042397a013c01d000a05ac022801709be0174038831922ee20943be803b015a03c406b804706b2009c021822522c20dac00580619fde50cc32b82fc80770014022801700ba01c418c816b22ee20943be88270c5a137c01d802722c2002c85180fb00b3001400b804306d644647f78156804f12ac0138fbc807700140af86b7002e156405380d10076018400580b109720f1c0b780590b0a0d3c9ce4061802e40c403580bf0ae6032a023c0050ce2196c06b804703f5017605b804480b700fc00b403b823e04e48358156806b013c00280d10012000c01a8901047100de09980ca806b001406685590d2a035c33f805b0012000c34b806105de04d485a88270fc620242a183730012000c01d918b066a00740f7805d0caa42d4412865f00ea2c7401b842d006a0bd2030c005216a209c06b80ab01920c0c18e8153153e002c05181d880bb0a14874405b8012000c028823a80af0b541a78dc880630014063818101e207b41b2824f015e06e40b381050061013e0018016809705cc0044017800a005c032804b01060024095804d003a015c05d84df00c6016c60a8060802f005c1798082802f0074851805c802b06940c28005038e07140e181a300fe005403480c70786050420482d5247e022c81383a902c605141188210802b0054237843d087600140e181c5025a005c231896b0c7e01fc0588185009e0ed41f4819b04010056274800503860714096807f033e061400a818f02f607fc81580891b91005600281c3038a04b40c280150113123c0e04015838e13a400281c3038a04b422b807f0162067c0d18009030605e40c280451b923d5406181ff0122165c1a8801500fa048c346815a802b165c4d883a1000a03c41eb87dd20520834716873d011239ac00a8f9b1f2e38641758f7e81133e0c74f8ebf04163d2a00ace6b011238a47078ea11d2a3a7411080148113393c0ca407f838e08d2011c34900fe017200fc023003d00d601180348087008c02140838046020a03fc023027d01f6011825880eb008c1a6406f804613da034c02309dd019e01184f280cb008c15a406380460a5a030c02305210176011828e80b7008c14640578046) (ReplayFast.packedGroup 2 0x1c006804701190036181800a800f001c001810900170014001800705be013c005800300b5002e17782e905ce000435287c30076040c25b80770cbe04cc32b919d01ce0472004c01d09d20002003c01d09be0006001800900160004027800705ba02fc01f888a800f00240058001009e001c00681a6800f)) (q (ReplayFast.packedGroup 1 0x40148001000a000c0088007007a14140a7805e800f000400280130355000e0008495000a00040e481aa80030004025804f00160c4c00580030012) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28227 : (runProg 6 (evenMask 217) (s28227,get4 s28227 0) p28227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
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
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h90 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R Z4996 u15 15),Z958,Z958⟩,⟨(R u111 Z2014 111),Z5582,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2884 u64 64),(R Z6686 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4272 u90 90),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1224 86),(R Z5230 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2247,(R Z5763 u106 106),Z2247,Z2247⟩,⟨(R u124 Z3084 124),Z7080,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4493,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1499,(R (R Z5353 u90 90) u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6002,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3331,(R Z7417 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),Z4685,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1799,(R Z5466 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6374,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3645,(R Z7699 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5017 u15 15) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2047,(R Z5668 u106 106),Z2047,Z2047⟩,⟨(R u57 Z2917 57),(R Z6868 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4307 u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1296,(R Z5266 u87 87),Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z5790,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3101 124),Z7143,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨Z1591,(R Z5371 u90 90),Z1591,Z1591⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3384,(R (R Z7478 u64 64) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z739,(R (R (R Z4921 u15 15) u87 87) u90 90),Z739,Z739⟩,⟨(R u4 Z1834 4),Z5504,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z6446 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3696,(R Z7778 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4084 u15 15) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5040 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z6964,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4368,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1369,(R Z5294 u87 87),Z1369,Z1369⟩,⟨(R u78 Z2390 78),Z5826,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3198,(R Z7264 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z586 68),(R Z4576 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5395 u90 90),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩,⟨Z3443,(R Z7577 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4942 u15 15) u90 90) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u53 Z1891 53),Z5537,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2782 117),(R Z6518 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3738,(R Z7821 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4212 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5200 u87 87) u90 90),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R Z2215 u47 47),Z5728,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),(R (R Z7033 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R Z5321 u90 90),Z1393,Z1393⟩,⟨(R u111 Z2441 111),Z5859,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u111 Z3257 111),(R Z7337 u104 104),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u78 Z631 78),Z4629,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1736,Z5423,Z1736,Z1736⟩,⟨(R Z2692 u60 60),Z6298,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3543,(R Z7642 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z864,(R Z4964 u15 15),Z864,Z864⟩,⟨(R Z1946 u46 46),Z5559,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6626 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z968 u87 87),(R Z5001 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z2026 u104 104),Z5654,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2894,(R (R Z6700 u46 46) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z213 65),(R Z4280 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1242 57),(R Z5247 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2268 u60 60),(R Z5768 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3089 124),(R Z7089 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z493,Z4505,Z493,Z493⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5357 u90 90),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u111 Z2484 111),Z6022,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3351,(R Z7430 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4693,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1813,Z5473,Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z6394,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3672,(R Z7704 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5022 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2055,Z5673,Z2055,Z2055⟩,⟨(R u57 Z2929 57),Z6892,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4311 u90 90),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u30 Z1305 30),(R (R Z5273 u87 87) u106 106),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2326,Z5797,Z2326,Z2326⟩,⟨Z3105,Z7191,Z3105,Z3105⟩⟩,⟨⟨(R u4 Z555 4),Z4552,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5375 u90 90) u106 106),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2581,Z6142,Z2581,Z2581⟩,⟨Z3412,(R (R Z7485 u46 46) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4926 u15 15) u87 87),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u68 Z1848 68),(R Z5522 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z6470 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3713,(R Z7787 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4100 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5046 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2156,Z5700,Z2156,Z2156⟩,⟨(R u121 Z2945 121),(R Z6981 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4376,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1374,(R Z5301 u87 87),Z1374,Z1374⟩,⟨(R u111 Z2429 111),Z5831,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3208 u94 94),(R (R Z7282 u64 64) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u68 Z592 68),Z4592,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z5399 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6226,Z2646,Z2646⟩,⟨Z3470,(R Z7599 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4946 u15 15) u90 90),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1907 117),(R Z5543 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6570,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3758,(R Z7832 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4228 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R (R Z5207 u87 87) u90 90),Z1137,Z1137⟩,⟨(R u111 Z2221 111),Z5733,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3015 57),Z7042,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1400 32),(R Z5328 u90 90),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2445 111),Z5868,(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨Z3293,(R Z7347 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u78 Z635 78),Z4644,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1760 u106 106),(R Z5444 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2698,Z6316,Z2698,Z2698⟩,⟨Z3574,(R Z7661 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z4969 u15 15) u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1955,Z5565,Z1955,Z1955⟩,⟨(R u117 Z2834 117),(R Z6638 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5006 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2038,Z5659,Z2038,Z2038⟩,⟨Z2903,(R Z6744 u46 46),Z2903,Z2903⟩⟩,⟨⟨Z225,(R Z4291 u90 90),Z225,Z225⟩,⟨(R u57 Z1250 57),(R Z5251 u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u124 Z2278 124),(R Z5775 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3093 124),Z7116,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z518 u15 15),Z4512,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1555 32),(R Z5362 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2493,Z6042,Z2493,Z2493⟩,⟨Z3357,(R Z7440 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4704,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1817,Z5483,Z1817,Z1817⟩,⟨(R u53 Z2736 53),Z6406,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3682,(R Z7726 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3958,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5029 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2089 57),Z5680,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),(R Z6916 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z328 u87 87),Z4328,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1346,(R Z5281 u87 87),Z1346,Z1346⟩,⟨Z2339,Z5812,Z2339,Z2339⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7215,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4563 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z5380 u90 90) u106 106),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2585,Z6162,Z2585,Z2585⟩,⟨Z3418,(R Z7511 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z748,(R (R Z4932 u15 15) u87 87),Z748,Z748⟩,⟨(R u68 Z1860 68),Z5527,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z6490 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3725,Z7801,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4115 u15 15),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1115 86),(R Z5052 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2160,Z5707,Z2160,Z2160⟩,⟨(R u57 Z2953 57),(R Z7008 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4392,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1384,(R Z5306 u87 87),Z1384,Z1384⟩,⟨(R u111 Z2433 111),Z5842,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3233 u64 64),Z7295,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4607,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),(R Z5407 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6246,Z2660,Z2660⟩,⟨Z3491,(R Z7617 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4951 u15 15) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),(R Z5549 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z6598 u64 64),Z2806,Z2806⟩,⟨Z3763,(R (R Z7842 u64 64) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4248 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R Z5214 u87 87),Z1151,Z1151⟩,⟨(R u111 Z2228 111),Z5741,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7053,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4475 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5332 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 Z2449 111),Z5962,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨(R u124 Z3301 124),(R (R Z7384 u46 46) u104 104),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨(R Z1764 u106 106),Z5449,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2705,Z6330,Z2705,Z2705⟩,⟨Z3585,(R (R Z7674 u46 46) u104 104),Z3585,Z3585⟩⟩,⟨⟨Z922,(R Z4975 u15 15),Z922,Z922⟩,⟨(R Z1973 u104 104),Z5571,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2846 117),(R Z6654 u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),(R (R Z5012 u15 15) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2042,(R Z5664 u106 106),Z2042,Z2042⟩,⟨(R Z2909 u104 104),Z6848,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4297 u90 90),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1279 121),(R Z5261 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,(R Z5782 u106 106),Z2295,Z2295⟩,⟨(R u124 Z3097 124),Z7123,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z540,Z4528,Z540,Z540⟩,⟨(R u32 Z1562 32),(R Z5366 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6098 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3375,(R Z7460 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u111 Z735 111),Z4720,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u4 Z1827 4),Z5490,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6426 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3689,(R Z7772 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5035 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2121 121),Z5686,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),(R Z6942 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z333 u87 87),Z4352,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1363,(R Z5287 u87 87),Z1363,Z1363⟩,⟨(R u78 Z2383 78),Z5818,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7242 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4569 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1612 32),(R Z5389 u90 90),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2608,Z6178,Z2608,Z2608⟩,⟨Z3425,(R Z7538 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z752,(R (R Z4937 u15 15) u90 90),Z752,Z752⟩,⟨(R u53 Z1874 53),(R Z5532 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z6502,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3732,Z7810,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4192 u87 87) u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5194 u87 87) u90 90),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2198,(R Z5715 u106 106),Z2198,Z2198⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7023 u46 46) u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),Z4400,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1389,(R Z5316 u90 90),Z1389,Z1389⟩,⟨(R u111 Z2437 111),Z5849,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨(R u111 Z3243 111),Z7309,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u78 Z626 78),Z4620,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1712,(R Z5413 u90 90),Z1712,Z1712⟩,⟨Z2666,Z6274,Z2666,Z2666⟩,⟨Z3501,Z7635,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z4957 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z5553,Z1925,Z1925⟩,⟨(R u53 Z2810 53),(R Z6606 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4258 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1187 32),(R Z5221 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z7071,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4488,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1495 u94 94),(R Z5336 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u111 Z2453 111),Z5982,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨(R Z3314 u96 96),(R (R Z7394 u46 46) u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z682 78),Z4672,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1787,(R Z5454 u106 106),Z1787,Z1787⟩,⟨(R u124 Z2710 124),(R Z6348 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3619,(R Z7681 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z938,(R (R Z4992 u15 15) u106 106),Z938,Z938⟩,⟨Z1977,Z5576,Z1977,Z1977⟩,⟨Z2878,(R (R Z6670 u64 64) u104 104),Z2878,Z2878⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u87 87),(R Z4997 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u111 Z2018 111),Z5583,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2885 u64 64),(R Z6688 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4273 u90 90) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5231 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2249,(R Z5764 u106 106),Z2249,Z2249⟩,⟨(R u124 Z3085 124),(R Z7081 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4494,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5354 u90 90),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6006 u104 104),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3337,Z7421,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z691 78),Z4686,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1802,(R Z5469 u106 106),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R Z6378 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3647,Z7700,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5019 u15 15) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2050,(R Z5670 u106 106),Z2050,Z2050⟩,⟨(R u57 Z2920 57),(R (R Z6873 u64 64) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4308 u90 90),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u30 Z1299 30),(R Z5267 u87 87),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u111 Z2322 111),Z5792,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3102 124),(R Z7144 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4540,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1592,(R Z5372 u90 90),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6122,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,(R Z7479 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4922 u15 15) u87 87),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u4 Z1836 4),Z5505,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6448 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3707,(R Z7781 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4088 u15 15),Z88,Z88⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5041 u15 15),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2131 u106 106),Z5694,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2942 121),(R Z6970 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4373,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1370,(R Z5296 u87 87),Z1370,Z1370⟩,⟨(R u78 Z2394 78),Z5827,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3205,(R Z7274 u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u68 Z587 68),(R Z4581 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1623 32),(R Z5396 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,(R Z6210 u104 104),Z2634,Z2634⟩,⟨Z3445,(R Z7582 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4943 u15 15) u90 90),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u117 Z1900 117),Z5538,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6526,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3739,(R (R Z7822 u64 64) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4216 u87 87) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,(R (R Z5202 u87 87) u90 90),Z1132,Z1132⟩,⟨(R u111 Z2216 111),Z5730,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3012 57),(R Z7036 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R Z5323 u90 90),Z1394,Z1394⟩,⟨(R u111 Z2442 111),Z5862,(R u111 Z2442 111),(R u111 Z2442 111)⟩,⟨Z3259,Z7338,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z632 78),Z4632,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1739,Z5426,Z1739,Z1739⟩,⟨Z2693,Z6302,Z2693,Z2693⟩,⟨Z3550,(R Z7654 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z885 u22 22),(R Z4965 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1948 u46 46),Z5561,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6628 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z969 u87 87),(R (R Z5002 u15 15) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2031,Z5655,Z2031,Z2031⟩,⟨Z2896,(R Z6710 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z214 65),(R Z4281 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1244 57),(R (R Z5248 u87 87) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2273,(R Z5770 u106 106),Z2273,Z2273⟩,⟨(R u124 Z3090 124),(R Z7091 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4506,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u30 (R (R Z1525 u14 14) u22 22) 30),(R Z5358 u90 90),(R u30 (R (R Z1525 u14 14) u22 22) 30),(R u30 (R (R Z1525 u14 14) u22 22) 30)⟩,⟨(R u111 Z2486 111),(R Z6026 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z700 78),Z4696,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1814,Z5476,Z1814,Z1814⟩,⟨(R u53 Z2729 53),(R Z6398 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3674,(R Z7708 u46 46),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5025 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2056,Z5676,Z2056,Z2056⟩,⟨(R u121 Z2930 121),(R Z6900 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z304,(R Z4312 u90 90),Z304,Z304⟩,⟨(R u30 Z1307 30),(R (R Z5275 u87 87) u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u111 Z2332 111),Z5798,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7197,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4556 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5376 u90 90) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2582,(R Z6146 u104 104),Z2582,Z2582⟩,⟨Z3413,(R Z7488 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z745,(R (R (R Z4927 u15 15) u87 87) u106 106),Z745,Z745⟩,⟨(R u68 Z1853 68),Z5523,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z6478 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3716,(R Z7790 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4104 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5047 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2157 u46 46),Z5701,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,(R Z6988 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z351 4),Z4380,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1375,(R Z5302 u87 87),Z1375,Z1375⟩,⟨(R u111 Z2430 111),Z5833,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3209 u94 94),(R Z7283 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z595,Z4596,Z595,Z595⟩,⟨(R u65 Z1689 65),(R Z5401 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R Z6232 u64 64),Z2649,Z2649⟩,⟨Z3471,Z7600,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4947 u15 15) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u117 Z1909 117),(R Z5544 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z6578 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3759,(R Z7835 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4236 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,(R Z5208 u87 87),Z1143,Z1143⟩,⟨(R u111 Z2222 111),Z5734,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7044,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1418 u60 60),(R Z5329 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u111 Z2446 111),Z5871,(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨(R u124 Z3295 124),(R Z7352 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z637,Z4646,Z637,Z637⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R u124 Z2700 124),Z6318,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3575,Z7665,Z3575,Z3575⟩⟩,⟨⟨(R u86 Z903 86),(R Z4972 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1968,Z5567,Z1968,Z1968⟩,⟨(R u117 Z2835 117),Z6646,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5007 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2039,Z5661,Z2039,Z2039⟩,⟨(R Z2906 u104 104),(R Z6792 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z228,(R Z4292 u90 90),Z228,Z228⟩,⟨(R u121 Z1274 121),(R Z5256 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u124 Z2285 124),(R Z5778 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3094 124),(R Z7117 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z531,(R Z4516 u106 106),Z531,Z531⟩,⟨(R u32 Z1557 32),(R (R Z5363 u90 90) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2496,Z6070,Z2496,Z2496⟩,⟨Z3359,(R Z7443 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4708,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1818,Z5484,Z1818,Z1818⟩,⟨(R u117 Z2737 117),Z6416,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3683,(R Z7728 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4056 u15 15) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5031 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2095 57),Z5682,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z6933,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z329,Z4336,Z329,Z329⟩,⟨Z1347,(R Z5283 u87 87),Z1347,Z1347⟩,⟨Z2346,Z5813,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7220,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4564 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5381 u90 90) u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2601,(R Z6166 u64 64),Z2601,Z2601⟩,⟨Z3420,(R Z7516 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u111 Z749 111),(R (R Z4933 u15 15) u87 87),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u68 Z1864 68),Z5528,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6491 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3726,(R Z7803 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4116 u15 15),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5053 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2161 u46 46),(R Z5709 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),(R Z7015 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4396,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1386,(R Z5308 u87 87),Z1386,Z1386⟩,⟨(R u111 Z2434 111),Z5845,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7301 u104 104),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4608,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),(R Z5408 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6262,Z2661,Z2661⟩,⟨Z3493,(R (R Z7622 u64 64) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u15 15),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1917 117),(R Z5550 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z6599 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3775,(R (R Z7845 u46 46) u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4252 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,(R Z5215 u87 87),Z1153,Z1153⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z7056,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5333 u90 90),Z1447,Z1447⟩,⟨(R u111 Z2450 111),Z5970,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨(R u124 Z3302 124),(R (R Z7387 u64 64) u104 104),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z651,Z4656,Z651,Z651⟩,⟨Z1765,Z5450,Z1765,Z1765⟩,⟨(R u124 Z2706 124),(R Z6334 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3586,(R Z7676 u104 104),Z3586,Z3586⟩⟩,⟨⟨Z924,(R Z4977 u15 15),Z924,Z924⟩,⟨(R Z1974 u104 104),Z5572,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2857 u87 87),(R (R Z6658 u46 46) u104 104),(R Z2857 u87 87),(R Z2857 u87 87)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R (R Z5013 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2044,(R Z5665 u106 106),Z2044,Z2044⟩,⟨(R Z2910 u104 104),(R Z6852 u46 46),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4300 u90 90),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1280 121),(R Z5262 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z5784 u106 106),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u124 Z3098 124),(R Z7124 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z541,Z4529,Z541,Z541⟩,⟨Z1566,(R Z5367 u90 90),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3376,(R Z7467 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z736,Z4729,Z736,Z736⟩,⟨(R u4 Z1828 4),Z5492,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6430,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3690,Z7774,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4073 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5036 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),Z5687,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),(R Z6945 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,Z4356,Z334,Z334⟩,⟨Z1364,(R Z5288 u87 87),Z1364,Z1364⟩,⟨(R u78 Z2384 78),Z5819,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3158,(R Z7247 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z580 68),(R Z4572 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1614 32),(R Z5390 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2610,Z6182,Z2610,Z2610⟩,⟨Z3427,(R (R Z7563 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨Z758,(R (R Z4938 u15 15) u90 90),Z758,Z758⟩,⟨(R u53 Z1879 53),Z5533,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z6506,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3733,(R (R Z7814 u46 46) u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4196 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1125 86),(R (R Z5196 u87 87) u90 90),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2209,(R Z5716 u106 106),Z2209,Z2209⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7026 u64 64) u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4408,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1390,(R (R Z5317 u90 90) u106 106),Z1390,Z1390⟩,⟨(R u111 Z2438 111),Z5852,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u111 Z3245 111),Z7320,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u78 Z627 78),Z4624,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1729,(R Z5414 u90 90),Z1729,Z1729⟩,⟨Z2667,(R Z6278 u46 46),Z2667,Z2667⟩,⟨Z3521,Z7636,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z845 65),(R Z4959 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1936,Z5554,Z1936,Z1936⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4265 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1191 32),(R Z5223 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2239,(R Z5757 u106 106),Z2239,Z2239⟩,⟨(R u121 Z3040 121),(R Z7076 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z436,Z4489,Z436,Z436⟩,⟨(R Z1496 u94 94),(R Z5338 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2454,Z5986,Z2454,Z2454⟩,⟨Z3318,Z7400,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1788,Z5456,Z1788,Z1788⟩,⟨Z2715,Z6350,Z2715,Z2715⟩,⟨Z3620,(R (R Z7684 u46 46) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z941,(R Z4993 u15 15),Z941,Z941⟩,⟨Z1984,Z5577,Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R (R Z6672 u64 64) u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u87 87),(R Z4998 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u111 Z2021 111),Z5586,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2890,(R Z6694 u46 46),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4275 u90 90) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R Z5233 u87 87),Z1235,Z1235⟩,⟨(R Z2266 u60 60),(R Z5766 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3086 124),Z7083,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z467 78),Z4496,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5355 u90 90),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u111 Z2481 111),Z6010,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3339,(R Z7422 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z693 78),Z4688,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1805,(R Z5471 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6382,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3651,(R Z7701 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z5020 u15 15) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2052,(R Z5671 u106 106),Z2052,Z2052⟩,⟨(R u57 Z2921 57),(R Z6877 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z281,(R Z4309 u90 90),Z281,Z281⟩,⟨(R u30 Z1300 30),(R (R Z5269 u87 87) u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u111 Z2323 111),Z5794,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3103 124),(R (R Z7169 u46 46) u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4545,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1595,(R (R Z5373 u90 90) u106 106),Z1595,Z1595⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3386,(R Z7482 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4923 u15 15) u87 87),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u4 Z1837 4),Z5508,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3710,(R (R Z7783 u46 46) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4092 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5042 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2145,Z5696,Z2145,Z2145⟩,⟨(R u121 Z2943 121),Z6971,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1372,(R Z5297 u87 87),Z1372,Z1372⟩,⟨(R Z2395 u106 106),Z5828,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3206 u94 94),(R Z7277 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4584 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5397 u90 90),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2635,Z6214,Z2635,Z2635⟩,⟨Z3446,(R Z7587 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4944 u15 15) u90 90),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1903 117),Z5540,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z6530 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3741,Z7825,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4220 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R (R Z5204 u87 87) u90 90),Z1134,Z1134⟩,⟨Z2219,Z5731,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7037,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4417,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1395 32),(R Z5325 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2443 111),Z5864,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨(R u124 Z3291 124),Z7341,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4636,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1744,Z5429,Z1744,Z1744⟩,⟨(R u124 Z2694 124),Z6306,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3566,(R Z7656 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R Z890 u22 22),(R Z4967 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1949 u46 46),Z5562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6630 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R Z5004 u15 15),Z970,Z970⟩,⟨Z2032,Z5656,Z2032,Z2032⟩,⟨Z2898,(R Z6730 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z218 65),(R Z4284 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1245 57),(R Z5249 u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u124 Z2274 124),(R Z5772 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3091 124),Z7107,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4508,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,(R Z5359 u90 90),Z1553,Z1553⟩,⟨(R u111 Z2487 111),(R Z6028 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3353,(R Z7433 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4701,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z6400 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3675,(R (R Z7719 u46 46) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3910 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5027 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6904,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4316,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1312,(R (R Z5276 u87 87) u106 106),Z1312,Z1312⟩,⟨(R u111 Z2334 111),Z5805,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7198 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4560 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5377 u90 90) u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2583,Z6150,Z2583,Z2583⟩,⟨Z3415,Z7489,Z3415,Z3415⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4929 u15 15) u87 87),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u68 Z1854 68),Z5524,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6486,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3718,(R (R Z7793 u46 46) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4108 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5049 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2158 u46 46),Z5703,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4384 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1377,(R Z5303 u87 87),Z1377,Z1377⟩,⟨(R u111 Z2431 111),Z5834,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3211,(R Z7286 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z6234,Z2658,Z2658⟩,⟨Z3472,(R Z7604 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4948 u15 15) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u117 Z1911 117),(R Z5546 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6580 u104 104),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3761,(R (R Z7836 u64 64) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4240 u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,(R Z5210 u87 87),Z1146,Z1146⟩,⟨Z2224,Z5736,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7048,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4472,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1429 124),(R (R Z5330 u90 90) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u111 Z2447 111),Z5954,(R u111 Z2447 111),(R u111 Z2447 111)⟩,⟨(R u124 Z3296 124),(R Z7369 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z639,Z4648,Z639,Z639⟩,⟨(R Z1762 u106 106),Z5446,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2703 124),Z6322,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3577,(R Z7666 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R Z914 u90 90),(R Z4973 u15 15),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1971 u104 104),Z5568,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2843 117),(R Z6650 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5008 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2040,Z5662,Z2040,Z2040⟩,⟨Z2907,(R Z6828 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4293 u90 90),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1276 121),(R Z5257 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u124 Z2287 124),(R Z5779 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3095 124),Z7119,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z535,Z4520,Z535,Z535⟩,⟨(R u32 Z1558 32),(R Z5364 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2506 u104 104),(R Z6078 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3372,(R Z7455 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z733,Z4713,Z733,Z733⟩,⟨(R u4 Z1822 4),Z5486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6418,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3684,(R (R Z7729 u46 46) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4060 u15 15) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5032 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2100 57),Z5683,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z6934,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z330 u87 87),Z4340,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1349,(R Z5284 u87 87),Z1349,Z1349⟩,⟨(R u78 Z2378 78),Z5816,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7221 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4567 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5382 u90 90),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2602,(R Z6168 u64 64),Z2602,Z2602⟩,⟨Z3422,(R Z7518 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u111 Z750 111),(R (R Z4935 u15 15) u87 87),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R Z1865 u104 104),Z5530,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2756 53),(R Z6492 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3727,(R (R Z7804 u46 46) u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4118 u15 15),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1121 86),(R Z5056 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2162 u46 46),(R Z5710 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7018 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4397,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1387,(R Z5312 u87 87),Z1387,Z1387⟩,⟨(R u111 Z2435 111),Z5846,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7303 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4613,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1703 65),(R Z5410 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,Z6266,Z2663,Z2663⟩,⟨Z3495,Z7625,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),(R Z4955 u15 15),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,Z5551,Z1919,Z1919⟩,⟨(R u53 Z2808 53),(R Z6600 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3776,(R (R Z7851 u46 46) u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4256 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,(R Z5216 u87 87),Z1154,Z1154⟩,⟨(R u111 Z2232 111),Z5748,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3037 121),Z7057,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4480,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1450 30),(R Z5334 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u111 Z2451 111),Z5974,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3304,(R Z7388 u46 46),Z3304,Z3304⟩⟩,⟨⟨(R u78 Z679 78),Z4660,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1770,Z5452,Z1770,Z1770⟩,⟨(R u124 Z2707 124),Z6342,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3601,(R (R Z7677 u64 64) u104 104),Z3601,Z3601⟩⟩,⟨⟨Z928,(R Z4978 u15 15),Z928,Z928⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨Z2859,(R Z6666 u104 104),Z2859,Z2859⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5014 u15 15) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2045,(R Z5666 u106 106),Z2045,Z2045⟩,⟨(R Z2911 u104 104),(R Z6855 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4305 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u30 Z1289 30),(R Z5263 u87 87),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5785 u106 106),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 Z3099 124),(R Z7139 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨Z1568,(R Z5368 u90 90),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6106,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3380,(R Z7473 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z737,Z4730,Z737,Z737⟩,⟨(R u4 Z1831 4),Z5493,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z6434 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3691,(R Z7775 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4076 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5037 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2125 121),Z5689,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),(R Z6958 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4361,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1366,(R Z5290 u87 87),Z1366,Z1366⟩,⟨Z2388,Z5822,Z2388,Z2388⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7259 u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4573 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5391 u90 90),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2613,Z6190,Z2613,Z2613⟩,⟨Z3430,Z7571,Z3430,Z3430⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4940 u15 15) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1885 53),Z5535,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R Z6510 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3735,(R Z7818 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4200 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5197 u87 87) u90 90),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2210 u47 47),Z5721,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7027 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4413,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1391,(R Z5319 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2439 111),Z5855,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u111 Z3247 111),Z7330,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u78 Z628 78),Z4626,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1734,(R Z5417 u90 90),Z1734,Z1734⟩,⟨Z2673,(R Z6290 u64 64),Z2673,Z2673⟩,⟨Z3539,(R Z7637 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z851 65),(R Z4961 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,Z5555,Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z6614 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4267 u90 90),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1205 u22 22),(R (R Z5225 u87 87) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2242,(R Z5759 u106 106),Z2242,Z2242⟩,⟨(R u121 Z3041 121),Z7077,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨(R Z1497 u94 94),(R Z5339 u90 90),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,Z5994,Z2472,Z2472⟩,⟨Z3319,(R Z7405 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z685 78),Z4677,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1793,Z5462,Z1793,Z1793⟩,⟨(R u53 Z2721 53),Z6358,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3641,(R Z7687 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z942,(R Z4994 u15 15),Z942,Z942⟩,⟨(R Z1998 u47 47),Z5579,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2881 u64 64),(R Z6674 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R Z5000 u15 15),Z967,Z967⟩,⟨(R u111 Z2023 111),(R Z5653 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2892,(R (R Z6698 u46 46) u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4276 u90 90) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5234 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u60 60),(R Z5767 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3088 124),Z7087,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4500,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u30 Z1507 30),(R Z5356 u90 90),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u111 Z2483 111),(R Z6014 u46 46),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3341,(R Z7428 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z696 78),Z4692,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1808,(R Z5472 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2727 53),(R Z6386 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3671,Z7703,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5021 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2053,Z5672,Z2053,Z2053⟩,⟨(R u57 Z2926 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4310 u90 90),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1302,(R (R Z5270 u87 87) u106 106),Z1302,Z1302⟩,⟨(R u111 Z2325 111),Z5795,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3104 124),Z7179,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4548,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1598,(R (R Z5374 u90 90) u106 106),Z1598,Z1598⟩,⟨Z2576,Z6138,Z2576,Z2576⟩,⟨Z3390,(R Z7484 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z743,(R (R Z4925 u15 15) u87 87),Z743,Z743⟩,⟨(R u4 Z1838 4),Z5521,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6462,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3712,(R (R Z7786 u64 64) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4096 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5045 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2151,Z5698,Z2151,Z2151⟩,⟨(R u121 Z2944 121),(R Z6976 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4375,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1373,(R Z5299 u87 87),Z1373,Z1373⟩,⟨(R u111 Z2428 111),Z5830,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3207 u94 94),(R Z7278 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4588 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨Z2639,(R Z6218 u46 46),Z2639,Z2639⟩,⟨Z3469,Z7598,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z788 78),(R (R Z4945 u15 15) u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u117 Z1905 117),Z5541,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2785 117),(R Z6532 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3756,(R (R Z7829 u46 46) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4224 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R (R Z5206 u87 87) u90 90),Z1135,Z1135⟩,⟨(R u111 Z2220 111),Z5732,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3014 57),Z7038,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4418,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1399 32),(R Z5326 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2444 111),Z5865,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3292,(R Z7342 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z634 78),Z4641,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1750,Z5430,Z1750,Z1750⟩,⟨(R u124 Z2697 124),Z6314,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3568,(R Z7659 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R u86 Z891 86),(R Z4968 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1950 u46 46),Z5564,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2833 117),Z6634,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z5005 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2033,Z5657,Z2033,Z2033⟩,⟨Z2900,Z6739,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z219 65),(R Z4288 u90 90),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),(R Z5250 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2276 124),(R Z5773 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3092 124),(R Z7112 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z517,Z4509,Z517,Z517⟩,⟨(R u32 Z1554 32),(R Z5361 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2490 111),Z6030,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3355,(R Z7438 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4703,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1816,Z5481,Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6402,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3677,(R (R Z7722 u64 64) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5028 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2086 57),Z5679,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z6910,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z322,Z4324,Z322,Z322⟩,⟨Z1341,(R Z5277 u87 87),Z1341,Z1341⟩,⟨(R u111 Z2336 111),Z5809,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4561 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5378 u90 90) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2584,(R Z6154 u46 46),Z2584,Z2584⟩,⟨Z3417,Z7501,Z3417,Z3417⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4930 u15 15) u87 87),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u68 Z1859 68),Z5525,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6489 u64 64),Z2753,Z2753⟩,⟨Z3719,(R Z7796 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4113 u15 15),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1114 86),(R Z5050 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2159 u46 46),Z5704,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2952 57),(R Z7005 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4388,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1381,(R Z5305 u87 87),Z1381,Z1381⟩,⟨(R u111 Z2432 111),Z5837,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7289 u46 46) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4604,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),(R Z5406 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6238,Z2659,Z2659⟩,⟨Z3489,(R Z7614 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z811,(R (R Z4950 u15 15) u90 90),Z811,Z811⟩,⟨(R u117 Z1913 117),(R Z5547 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6584,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3762,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4245 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1150,(R Z5211 u87 87),Z1150,Z1150⟩,⟨(R u111 Z2226 111),Z5737,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7052 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4473 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1430 124),(R Z5331 u90 90),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2448 111),Z5958,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3298,(R Z7379 u46 46),Z3298,Z3298⟩⟩,⟨⟨Z641,Z4651,Z641,Z641⟩,⟨(R Z1763 u106 106),Z5447,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2704,(R Z6326 u104 104),Z2704,Z2704⟩,⟨Z3579,(R Z7672 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z917,(R Z4974 u15 15),Z917,Z917⟩,⟨(R Z1972 u104 104),Z5570,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2844 117),(R Z6652 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R Z5010 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2041,(R Z5663 u106 106),Z2041,Z2041⟩,⟨(R Z2908 u104 104),(R Z6838 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4296 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5258 u87 87) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2290 u106 106),(R Z5781 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3096 124),(R Z7122 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z538,Z4524,Z538,Z538⟩,⟨(R u32 Z1560 32),(R Z5365 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2507,(R Z6086 u46 46),Z2507,Z2507⟩,⟨Z3373,(R Z7457 u46 46),Z3373,Z3373⟩⟩,⟨⟨Z734,Z4716,Z734,Z734⟩,⟨(R u4 Z1825 4),Z5487,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6422,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3686,(R Z7770 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4064 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5034 u15 15),Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z5685,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),(R Z6940 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z332 u87 87),Z4344,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1358,(R Z5285 u87 87),Z1358,Z1358⟩,⟨Z2382,Z5817,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4568 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z5388 u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6174,Z2607,Z2607⟩,⟨Z3424,(R Z7535 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4936 u15 15) u87 87),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u53 Z2758 53),Z6498,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3729,(R Z7806 u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4120 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5193 u87 87) u90 90),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2189,(R Z5713 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z7021 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4398,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1388,(R Z5315 u90 90),Z1388,Z1388⟩,⟨(R u111 Z2436 111),Z5848,(R u111 Z2436 111),(R u111 Z2436 111)⟩,⟨(R Z3237 u47 47),Z7305,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z624 u14 14),Z4616,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1706,(R Z5411 u90 90),Z1706,Z1706⟩,⟨Z2665,(R Z6270 u104 104),Z2665,Z2665⟩,⟨Z3500,(R (R Z7629 u46 46) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4956 u15 15) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z5552,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6602,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4257 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,(R Z5220 u87 87),Z1182,Z1182⟩,⟨(R u111 Z2233 111),Z5749,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3038 121),Z7068,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5335 u90 90),Z1485,Z1485⟩,⟨(R u111 Z2452 111),Z5978,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨(R u124 Z3307 124),(R Z7391 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4668,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1782,Z5453,Z1782,Z1782⟩,⟨(R u124 Z2709 124),(R Z6346 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3613,Z7680,Z3613,Z3613⟩⟩,⟨⟨Z935,(R Z4991 u15 15),Z935,Z935⟩,⟨(R Z1976 u104 104),Z5575,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2865,(R (R Z6669 u64 64) u104 104),Z2865,Z2865⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5016 u15 15) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2046,(R Z5667 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2914 57),(R Z6859 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4306 u90 90),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u30 Z1294 30),(R Z5264 u87 87),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5788 u106 106),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3100 124),Z7140,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z544,Z4536,Z544,Z544⟩,⟨Z1571,(R Z5369 u90 90),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3382,(R (R Z7475 u46 46) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u111 Z738 111),Z4732,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u4 Z1833 4),Z5498,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6442,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3692,(R Z7776 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4080 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1044 u22 22),(R Z5038 u15 15),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z6962,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4364,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1368,(R Z5291 u87 87),Z1368,Z1368⟩,⟨(R u78 Z2389 78),Z5824,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3196,Z7260,Z3196,Z3196⟩⟩,⟨⟨(R u68 Z583 68),(R Z4575 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5393 u90 90),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2621,Z6202,Z2621,Z2621⟩,⟨Z3441,Z7573,Z3441,Z3441⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4941 u15 15) u90 90),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u53 Z1888 53),Z5536,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),Z6514,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3737,(R (R Z7819 u46 46) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4208 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z5198 u87 87) u90 90) u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2212 u47 47),Z5723,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7030 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨Z1392,(R Z5320 u90 90),Z1392,Z1392⟩,⟨(R u111 Z2440 111),Z5856,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨(R u111 Z3256 111),Z7332,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u78 Z629 78),Z4628,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R Z2691 u60 60),Z6294,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3540,(R Z7639 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z859,(R Z4962 u15 15),Z859,Z859⟩,⟨(R Z1945 u46 46),Z5557,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2819 53),Z6622,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z4268 u90 90),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1221 86),(R Z5227 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2243,(R Z5761 u106 106),Z2243,Z2243⟩,⟨(R u124 Z3083 124),(R Z7078 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4492,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1498 u94 94),(R Z5352 u90 90),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5998,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3323,(R Z7410 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z687 78),Z4680,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1797,(R Z5465 u106 106),Z1797,Z1797⟩,⟨(R u53 Z2722 53),Z6370,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3642,Z7697,Z3642,Z3642⟩⟩,⟨⟨Z943,(R Z4995 u15 15),Z943,Z943⟩,⟨(R Z2001 u47 47),Z5580,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),Z6682,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28227 ok28227)
