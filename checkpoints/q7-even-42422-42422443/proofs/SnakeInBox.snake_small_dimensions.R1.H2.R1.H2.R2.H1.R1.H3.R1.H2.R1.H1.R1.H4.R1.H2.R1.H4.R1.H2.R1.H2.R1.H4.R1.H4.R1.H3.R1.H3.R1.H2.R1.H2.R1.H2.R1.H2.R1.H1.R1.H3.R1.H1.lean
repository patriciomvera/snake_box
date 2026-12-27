import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s34011 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 483371) (lf 131956697071716) (lf 483371) (lf 483371)) (node (lf 13758980291) (lf 140750240202766) (lf 13758980291) (lf 13758980291)) (lf 16980484301)) (node (node (lf 7453250302387237781643) (lf 12483338298) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 1022435872601735188) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 140750240350240) (lf 14698602707) (lf 14698602707)) (lf 8121131109)) (node (node (lf 963853893275631750) (lf 819754096281436212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 972867687720615972) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357961242) (lf 8191327249606954909756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1720444884832141406)) (node (node (lf 6375612439) (lf 9372026955618059157562) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 124807724646468) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394278) (lf 3457327))) (node (node (node (lf 1597603) (lf 3506539) (lf 1597603) (lf 1597603)) (node (lf 11068532865974057386020) (lf 1144052852273938552) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 51132458639373) (lf 6493974572352735019030) (lf 51132458639373) (lf 51132458639373)) (lf 17114718383)) (node (node (lf 2214731791) (lf 1035945571099918422) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447603) (lf 972859989528608790) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974708232082422267924) (lf 8191183127821809025072) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121147479)) (node (node (lf 12416393367) (lf 12080578612) (lf 12416393367) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 846773493613166640) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 68725718556749) (lf 141304291885296)) (node (node (lf 6778331173) (lf 139651667968076) (lf 6778331173) (lf 6778331173)) (node (lf 112713432342723) (lf 1022431477910601798) (lf 112713432342723) (lf 112713432342723)) (lf 1080992019110461640) (lf 3391803))) (node (node (node (lf 1368199) (lf 3408249) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 1022438071088152588) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 990896381693231126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9445818464107210014928)) (node (node (lf 11879587985) (lf 16912523388) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 1022424877887946778) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 7969876242132420296752) (lf 135804653084887) (lf 135804653084887)) (lf 66528440295481)) (node (node (lf 14698373275) (lf 1135007169977679926) (lf 14698373275) (lf 14698373275)) (node (lf 8389107771) (lf 140752723509296) (lf 8389107771) (lf 8389107771)) (lf 827491) (lf 3326217)) (node (node (lf 100617059360931) (lf 983124) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 140754334449752) (lf 127008023044291) (lf 127008023044291)) (lf 1007659) (lf 3260741))) (node (node (node (lf 1384593) (lf 3383707) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 1022435872199081998) (lf 97318457376912) (lf 97318457376912)) (node (lf 12396716465226405969936) (lf 1153040262198132762) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2023669)) (node (node (lf 7748434236364146507923) (lf 1135002771931168814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 1022425977802244128) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882133) (lf 8191327247407931654200) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050675347548)) (node (node (lf 12684894349) (lf 12482936890) (lf 12684894349) (lf 12684894349)) (node (lf 140200551833775) (lf 1044959920468590648) (lf 140200551833775) (lf 140200551833775)) (lf 9003074085041039229124) (lf 3195173)) (node (node (lf 3825606697) (lf 131955757547606) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 6936651389728249266190) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 3473749)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 3154468875) (lf 131956831289446) (lf 3154468875) (lf 3154468875)) (node (lf 1794251) (lf 855768601528057876) (lf 1794251) (lf 1794251)) (lf 7584210991)) (node (node (lf 9887797105876965343236) (lf 13690830855) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 140752723279892) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 6936768495413189017636) (lf 14698569875) (lf 14698569875)) (lf 8389566549)) (node (node (lf 1677910037) (lf 8486340042399976734772) (lf 1677910037) (lf 1677910037)) (node (lf 101717040857256) (lf 140752723410980) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610379350227) (lf 140750643249220) (lf 122610379350227) (lf 122610379350227)) (lf 141304358953151)) (node (node (lf 6375563279) (lf 1026932871938080844) (lf 6375563279) (lf 6375563279)) (node (lf 14161633475) (lf 124809469476958) (lf 14161633475) (lf 14161633475)) (lf 62129454243941) (lf 3375413))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 1022401787203895308) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 6936768487716607623190) (lf 114912724082829) (lf 114912724082829)) (lf 13577312605488510992432)) (node (node (lf 3288473613) (lf 14630838362) (lf 3288473613) (lf 3288473613)) (node (lf 134702859493557) (lf 1044959918186889238) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232775721043) (lf 7231970450385677025328) (lf 52232775721043) (lf 52232775721043)) (lf 8523800631)) (node (node (lf 14563877013) (lf 8855464075059188760628) (lf 14563877013) (lf 14563877013)) (node (lf 103916399583387) (lf 104465416609840) (lf 103916399583387) (lf 103916399583387)) (lf 16980353229) (lf 3195139)) (node (node (lf 125906229469349) (lf 1035940072535146572) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 1044959921408114758) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1080992019110232232) (lf 3522875))) (node (node (node (lf 598033) (lf 3506553) (lf 598033) (lf 598033)) (node (lf 105015105872015) (lf 1022398488803180558) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027382927) (lf 6789194537325686030362) (lf 14027382927) (lf 14027382927)) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 17046683655) (lf 1543675923) (lf 1543675923)) (node (lf 11437233557518980268054) (lf 1044959918455324698) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 135804250415255) (lf 1153042462697816112) (lf 135804250415255) (lf 135804250415255)) (lf 13872496543863466033208)) (node (node (lf 10805797005) (lf 119858981978166) (lf 10805797005) (lf 10805797005)) (node (lf 499765) (lf 846777893270290488) (lf 499765) (lf 499765)) (lf 1892579) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 1080989262411497556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 140752723869788) (lf 4899528773) (lf 4899528773)) (lf 1941731) (lf 3227975))) (node (node (node (lf 1646761) (lf 3506559) (lf 1646761) (lf 1646761)) (node (lf 1080961229026295952) (lf 140752723230734) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948557) (lf 7969786161343779700768) (lf 16174948557) (lf 16174948557)) (lf 2056439)) (node (node (lf 83418980840614172431630340) (lf 125356003328046) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 1022439171941974048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048106303450790821912) (lf 972881985733853244) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 114852565098911132447113276)) (node (node (lf 14832279693) (lf 117660227125306) (lf 14832279693) (lf 14832279693)) (node (lf 139650796044462) (lf 140754334187576) (lf 139650796044462) (lf 139650796044462)) (lf 1892455) (lf 3227943)) (node (node (lf 11879653543) (lf 8486529212276024311894) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 1153009475066789902) (lf 15638012101) (lf 15638012101)) (lf 925805) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 16107110512) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 855780696156143636) (lf 1679437) (lf 1679437)) (lf 16175194343)) (node (node (lf 1171471) (lf 1089620) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1022407285433204758) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 6936768496512700645414) (lf 51132995624981) (lf 51132995624981)) (lf 7852433461)) (node (node (lf 2214797333) (lf 98964100251700) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 1022424878693253158) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 140751985426520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 140204310257855)) (node (node (lf 10805772432) (lf 1135019264605585484) (lf 10805772432) (lf 10805772432)) (node (lf 55530505150531) (lf 17181925566) (lf 55530505150531) (lf 55530505150531)) (lf 66528037642341) (lf 3522869))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (node (lf 11142328842871013457934) (lf 1022413881831981068) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510062301325) (lf 6936804516513626652694) (lf 121510062301325) (lf 121510062301325)) (lf 141303419363537)) (node (node (lf 5436219409) (lf 15436144742) (lf 5436219409) (lf 5436219409)) (node (lf 134702859460757) (lf 1022407285701640218) (lf 134702859460757) (lf 134702859460757)) (node (lf 52232775720983) (lf 8117414165925346115632) (lf 52232775720983) (lf 52232775720983)) (lf 17114783975)) (node (node (lf 1269787) (lf 1080962874669400116) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1022431476434206768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6376087639) (lf 3514795)) (node (node (lf 1026919682161262724) (lf 1080981565829988436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687899719) (lf 1044959922079203408) (lf 56630687899719) (lf 56630687899719)) (lf 1007725) (lf 3440961))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 1022407284896333838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 6936804518712649908250) (lf 14966907023) (lf 14966907023)) (lf 958515)) (node (node (lf 10403094675) (lf 98967723868206) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 1022408385615937568) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976533143) (lf 8117414170323392626744) (lf 122609976533143) (lf 122609976533143)) (lf 1040507)) (node (node (lf 12684845205) (lf 12214796342) (lf 12684845205) (lf 12684845205)) (node (lf 12685107381) (lf 1022425979412856888) (lf 12685107381) (lf 12685107381)) (lf 57731139018789) (lf 3195157)) (node (node (lf 1384489) (lf 126451891093588) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 140753059471464) (lf 5436416069) (lf 5436416069)) (lf 1958091) (lf 3457357))) (node (node (node (lf 1812062219) (lf 12080685108) (lf 1812062219) (lf 1812062219)) (node (lf 3959857203) (lf 1022407285298987028) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 855785095008026656) (lf 132505178579089) (lf 132505178579089)) (lf 2056419)) (node (node (lf 810731505810817156) (lf 139649654702126) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1022413883442593828) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 7969876248729490063420) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345131228)) (node (node (lf 990879889287708812) (lf 125356808634426) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094042145) (lf 1022431477239513148) (lf 4094042145) (lf 4094042145)) (lf 108203214782563847118798886) (lf 3391789)) (node (node (lf 12416524453) (lf 9372081014206750490710) (lf 12416524453) (lf 12416524453)) (node (lf 8560262142083443769540) (lf 8191147080333092323342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8389501005) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 4094042149) (lf 17046683768) (lf 4094042149) (lf 4094042149)) (node (lf 51132458688525) (lf 1153022669609173012) (lf 51132458688525) (lf 51132458688525)) (lf 17114718439)) (node (node (lf 11745222795) (lf 9060679764) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 1022420479572934678) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610133) (lf 1153040263003439142) (lf 64327403610133) (lf 64327403610133)) (lf 138554908639412)) (node (node (lf 5972959257) (lf 119858847760436) (lf 5972959257) (lf 5972959257)) (node (lf 11585104750433446281258) (lf 1022438072832983078) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810525) (lf 1153040265150922822) (lf 1810525) (lf 1810525)) (lf 9408965512754617893054)) (node (node (lf 11476967587) (lf 126457528238156) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1022438074846249028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 108807751456828358694338600) (lf 3473719))) (node (node (node (lf 319495) (lf 3506547) (lf 319495) (lf 319495)) (node (lf 97318524510351) (lf 1022424876948422668) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 855787293360226326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419314385)) (node (node (lf 14026940559) (lf 983045) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 828747000475746330) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 972881984928546864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 12550627475) (lf 12214501430) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 999895880944042032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 140202699612375) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 119854821228628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504451858438) (lf 1022439175700070488) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 909387) (lf 3547567))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 7583703087) (lf 1022420479036063758) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770662473870) (lf 855787293628661786) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 811091)) (node (node (lf 12013723795) (lf 8855355985369596788782) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1022418281220735008) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 140750240546872) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 14832607387) (lf 1026920778652483638) (lf 14832607387) (lf 14832607387)) (node (lf 138551150198964) (lf 972878682836893752) (lf 138551150198964) (lf 138551150198964)) (lf 130307766132933) (lf 3162391)) (node (node (lf 7046766631) (lf 138546787582036) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1153024868095590412) (lf 7047094345) (lf 7047094345)) (lf 2056395) (lf 3342673))) (node (node (node (lf 11476787339) (lf 12214902838) (lf 11476787339) (lf 11476787339)) (node (lf 3959840803) (lf 1022420479438716948) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 855787294031314976) (lf 6107603027) (lf 6107603027)) (lf 1728691)) (node (node (lf 100615582834835) (lf 9372080992216517935150) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 1022424878559035428) (lf 8120639543) (lf 8120639543)) (node (lf 14564262040) (lf 1153030368875036732) (lf 14564262040) (lf 14564262040)) (lf 9335178535360133824700)) (node (node (lf 2214813719) (lf 138550948364346) (lf 2214813719) (lf 2214813719)) (node (lf 175925887369248) (lf 1044959920737026108) (lf 175925887369248) (lf 175925887369248)) (lf 135805324288167) (lf 3522861)) (node (node (lf 15637881001) (lf 14630715482) (lf 15637881001) (lf 15637881001)) (node (lf 5167996939) (lf 855787292823355406) (lf 5167996939) (lf 5167996939)) (lf 16980517101) (lf 3440987))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 352267) (lf 15301804132) (lf 352267) (lf 352267)) (node (lf 14698520779) (lf 1153040261392826382) (lf 14698520779) (lf 14698520779)) (lf 1957999)) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1022438071625023508) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 8191327234213792120864) (lf 14430134467) (lf 14430134467)) (lf 8121131093)) (node (node (lf 963870386017198214) (lf 9371765743541136310324) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974313) (lf 1022438072698765348) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357895706) (lf 1153040264479834172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1720444884832075870)) (node (node (lf 6375612431) (lf 1135009369001230394) (lf 6375612431) (lf 6375612431)) (node (lf 13624713411) (lf 124808529952848) (lf 13624713411) (lf 13624713411)) (lf 9076843046387410583718) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376584917004) (lf 1022395190134030348) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100344827939109294114947140) (lf 6789122477532624715798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958063)) (node (node (lf 3288473615) (lf 14630469637) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 1022435872735952918) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 8560118009296671146032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147447)) (node (node (lf 14563877015) (lf 138550545711156) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 1022420481317765168) (lf 105016045559979) (lf 105016045559979)) (lf 139103053766861) (lf 17249059056)) (node (node (lf 6778429477) (lf 8486529206778466173004) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311491) (lf 1022435875957178438) (lf 125907840311491) (lf 125907840311491)) (lf 1080992019110461608) (lf 3440955))) (node (node (node (lf 1630343) (lf 3424633) (lf 1630343) (lf 1630343)) (node (lf 105015105904807) (lf 1022439170599796748) (lf 105015105904807) (lf 105015105904807)) (node (lf 14966989003) (lf 140750240268310) (lf 14966989003) (lf 14966989003)) (lf 9445818464107210014896)) (node (node (lf 14027071633) (lf 16912539772) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796951) (lf 1022431474957811738) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881943) (lf 8117540266714912718896) (lf 122610110881943) (lf 122610110881943)) (lf 66527500640313)) (node (node (lf 120409073868939) (lf 117659958689846) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 140754334122032) (lf 4094124085) (lf 4094124085)) (lf 843875) (lf 3178765)) (node (node (lf 127005875298467) (lf 16912449620) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 1022439175968505948) (lf 15503909063) (lf 15503909063)) (lf 614443) (lf 3342661))) (node (node (node (lf 1646737) (lf 3408255) (lf 1646737) (lf 1646737)) (node (lf 131953275027624) (lf 1022438071222370318) (lf 131953275027624) (lf 131953275027624)) (node (lf 1513271052884082704) (lf 6789194540624220913696) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 2007267)) (node (node (lf 1220629) (lf 117659421818926) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 1022431475360464928) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865737) (lf 1153040264211398712) (lf 66526426865737) (lf 66526426865737)) (lf 14020088513050675347516)) (node (node (lf 14832377997) (lf 1080966172667183162) (lf 14832377997) (lf 14832377997)) (node (lf 105015844192430) (lf 140749837197368) (lf 105015844192430) (lf 105015844192430)) (lf 9003074085041039229092) (lf 3260709)) (node (node (lf 7046832169) (lf 14362280022) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 6493974567954688507918) (lf 15638012103) (lf 15638012103)) (lf 7584194661) (lf 3490133)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 15436021862) (lf 11745452195) (lf 11745452195)) (node (lf 1663115) (lf 6493974571253223391252) (lf 1663115) (lf 1663115)) (lf 8523735143)) (node (node (lf 13758472331) (lf 13691314252) (lf 13758472331) (lf 13758472331)) (node (lf 12282388627) (lf 140754333892628) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 855787294299750436) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389566517)) (node (node (lf 2214797335) (lf 112162266251316) (lf 2214797335) (lf 2214797335)) (node (lf 101717040857240) (lf 1022413883576811558) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610379350171) (lf 140751448555600) (lf 122610379350171) (lf 122610379350171)) (lf 141304358887647)) (node (node (lf 6375530511) (lf 1035940071327039564) (lf 6375530511) (lf 6375530511)) (node (lf 8338874188302428700867) (lf 127558584090728) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755045) (lf 3391797))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (node (lf 11142049619144025096206) (lf 1022405085738827788) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 121510062301381) (lf 855780696290361366) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510795824)) (node (node (lf 5435957261) (lf 15301640197) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 140752723296278) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587159) (lf 7305757426680649449520) (lf 48934106587159) (lf 48934106587159)) (lf 7986798679)) (node (node (lf 12416458905) (lf 1026919679140855860) (lf 12416458905) (lf 12416458905)) (node (lf 105015911276715) (lf 124807321878576) (lf 105015911276715) (lf 105015911276715)) (lf 138553297944780) (lf 3227907)) (node (node (lf 810740302977712260) (lf 14362001492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1026932878448541828) (lf 140752723689542) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1080992018976014504) (lf 3350935))) (node (node (node (lf 335897) (lf 3539321) (lf 335897) (lf 335897)) (node (lf 8781505959783715651750) (lf 1022399588314824718) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966988943) (lf 6936768489915630878746) (lf 14966988943) (lf 14966988943)) (lf 9445818463007429755056)) (node (node (lf 1812111379) (lf 17046757502) (lf 1812111379) (lf 1812111379)) (node (lf 11437512781245968695334) (lf 140752723329050) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122609976631495) (lf 855787295641927736) (lf 122609976631495) (lf 122609976631495)) (lf 113643491687329514818043960)) (node (node (lf 12684894363) (lf 125356540198966) (lf 12684894363) (lf 12684894363)) (node (lf 8389107765) (lf 104465953480760) (lf 8389107765) (lf 8389107765)) (lf 1859779) (lf 3326221)) (node (node (lf 8486322021408760414342) (lf 125352379449428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 140754334482524) (lf 5436416071) (lf 5436416071)) (lf 1941707) (lf 3260743))) (node (node (node (lf 7379454317793767374980) (lf 3539327) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131953274978448) (lf 1022399588717477908) (lf 131953274978448) (lf 131953274978448)) (node (lf 16174948553) (lf 8191147090228696973344) (lf 16174948553) (lf 16174948553)) (lf 2023651)) (node (node (lf 10182981059645284720644) (lf 131953073193006) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 1044959918857977888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495359512) (lf 990896384243367996) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304224719069)) (node (node (lf 14832607381) (lf 9371909862027747311674) (lf 14832607381) (lf 14832607381)) (node (lf 139650796011694) (lf 124807321976892) (lf 139650796011694) (lf 139650796011694)) (lf 61029942616103) (lf 3309863)) (node (node (lf 12416524455) (lf 1026938370838528086) (lf 12416524455) (lf 12416524455)) (node (lf 14564335817) (lf 6789194530728616263694) (lf 14564335817) (lf 14564335817)) (lf 8389501029) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 138554572243056) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 7969786154746709934100) (lf 44535388921925) (lf 44535388921925)) (lf 17114734831)) (node (node (lf 3154255887) (lf 688135) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 1022408384944848918) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 8560081975002093977638) (lf 51133264076869) (lf 51133264076869)) (lf 16980549861)) (node (node (lf 3825410069) (lf 1135006070466052148) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1022425978204897318) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 140752253861980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099734106334)) (node (node (lf 2617548835) (lf 117661435084876) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1022425980218163268) (lf 46734412161093) (lf 46734412161093)) (lf 66527500738633) (lf 3359031))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (node (lf 11142328842871013425166) (lf 1022418279878557708) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 130306155323533) (lf 855785094336938006) (lf 130306155323533) (lf 130306155323533)) (lf 132507057856721)) (node (node (lf 9731956877) (lf 16107044869) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 1022408385213284378) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 8191201142220318539824) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 3959644179) (lf 102266795671606) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 1022435874480783408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8523604059) (lf 3547567)) (node (node (lf 1368103) (lf 117655797940308) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 140752723771472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 893003) (lf 3473729))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1022408384407977998) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 855785094605373466) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 974947)) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 792721501991600160) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 8191201146618365050936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 14832328853) (lf 138550679928886) (lf 14832328853) (lf 14832328853)) (node (lf 139100906021045) (lf 1022431476971077688) (lf 139100906021045) (lf 139100906021045)) (lf 107598678076773038304280644) (lf 3227925)) (node (node (lf 2751782949) (lf 131949449314388) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1152999579327774732) (lf 5973286981) (lf 5973286981)) (lf 1958059) (lf 3211601))) (node (node (node (lf 9597722763) (lf 12080021511) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 1022408384810631188) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 7969822190140798730272) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056403)) (node (node (lf 1237015) (lf 8855464071760653877294) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1022418281489170468) (lf 3825655861) (lf 3825655861)) (node (lf 14564376728) (lf 8117450201319434911804) (lf 14564376728) (lf 14564376728)) (lf 9445872513900345131196)) (node (node (lf 990895282853200020) (lf 126456320278586) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825606689) (lf 972880880249536572) (lf 3825606689) (lf 3825606689)) (lf 108203214782563297027211302) (lf 3440941)) (node (node (lf 15637749925) (lf 125358956118106) (lf 15637749925) (lf 15637749925)) (node (lf 1663051) (lf 6936804512115580141582) (lf 1663051) (lf 1663051)) (lf 1024109) (lf 3342681)))) (node (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 3288637453) (lf 139654889193596) (lf 3288637453) (lf 3288637453)) (node (lf 51132727140421) (lf 1153024868632461332) (lf 51132727140421) (lf 51132727140421)) (lf 1958119)) (node (node (lf 783705509597364358) (lf 14362386518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 1022424877619511318) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 6936804530807277813808) (lf 51132995510293) (lf 51132995510293)) (lf 2023543)) (node (node (lf 5973155865) (lf 125356405981236) (lf 5973155865) (lf 5973155865)) (node (lf 11585104750433446281242) (lf 1044959919260631078) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398294605) (lf 1153042465382170712) (lf 51133398294605) (lf 51133398294605)) (lf 141304359002353)) (node (node (lf 8338730055520019054755) (lf 131955086458956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 1022439174357893188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 108807751488355205353373736) (lf 3522871))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 105015240155303) (lf 1022425976460066828) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 7969840199041750106134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419314353)) (node (node (lf 10805715085) (lf 1089656) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 1022418280818081818) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 990896383438061616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 14698111123) (lf 1026920777310175286) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 1022439173015715888) (lf 1548349) (lf 1548349)) (lf 17114587355) (lf 3227913)) (node (node (lf 88859811120682653817520134) (lf 15301640276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 1044959922616074328) (lf 14430052551) (lf 14430052551)) (lf 909355) (lf 3178821))) (node (node (node (lf 1253509) (lf 3506557) (lf 1253509) (lf 1253509)) (node (lf 925745) (lf 1022424877082640398) (lf 925745) (lf 925745)) (node (lf 1712209) (lf 1153024869035114522) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 14161207443) (lf 11677630510) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1022420480244023328) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 8117450199120411656248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 10805747853) (lf 1035927977907241014) (lf 10805747853) (lf 10805747853)) (node (lf 105015911309487) (lf 990893079735795768) (lf 105015911309487) (lf 105015911309487)) (lf 134705812644037) (lf 3211543)) (node (node (lf 3288670245) (lf 119861129461846) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 140750240186380) (lf 7047159881) (lf 7047159881)) (lf 2056363) (lf 3375445))) (node (node (node (lf 13624270987) (lf 12214255623) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 1022424877485293588) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 8191201133424225517600) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 118209782161559) (lf 819754093865517108) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 1022425978070679588) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7969930291925018607676) (lf 1794139) (lf 1794139)) (lf 2089087)) (node (node (lf 2214813711) (lf 139650460008506) (lf 2214813711) (lf 2214813711)) (node (lf 175925618933792) (lf 140750105632828) (lf 175925618933792) (lf 175925618933792)) (lf 128108608413863) (lf 3359023)) (node (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521091) (lf 8191201123528620867598) (lf 6107521091) (lf 6107521091)) (lf 16175177933) (lf 3473755))))) (node (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 3154468899) (lf 138553766936676) (lf 3154468899) (lf 3154468899)) (node (lf 13758980235) (lf 6493929535256949604372) (lf 13758980235) (lf 13758980235)) (lf 7584211047)) (node (node (lf 5167489035) (lf 13690830853) (lf 5167489035) (lf 5167489035)) (node (lf 12148170899) (lf 1022439171136667668) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1153040262600785952) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 963870385950048390) (lf 837768492375031860) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1022439172210409508) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584816600607743361050) (lf 1153042463503122492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14093884496544902529118)) (node (node (lf 1812127759) (lf 963882476215369804) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 118760007295064) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 3277107))) (node (node (node (lf 106501) (lf 3285391) (lf 106501) (lf 106501)) (node (lf 11068532865974057385996) (lf 1022398488668962828) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100344827939107644646129676) (lf 6936696430122569564182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1974385)) (node (node (lf 5435957263) (lf 14630821978) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 1022438071759241238) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 1153022671488221232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523800679)) (node (node (lf 10805780629) (lf 139650057355316) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 846773495223779376) (lf 105016045559963) (lf 105016045559963)) (lf 14832853197) (lf 17249042672)) (node (node (lf 88255274414891845003001860) (lf 8855464088253328293964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 1022438074980466758) (lf 918844288368394372) (lf 918844288368394372)) (lf 8855486620552901755048) (lf 3473723))) (node (node (node (lf 204817) (lf 3449251) (lf 204817) (lf 204817)) (node (lf 96218744414351) (lf 1044959917515800588) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027415695) (lf 1153040261929697302) (lf 14027415695) (lf 14027415695)) (lf 8892402629997261095088)) (node (node (lf 14027202705) (lf 17046683653) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 1022435873004388378) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 8191327243009885143088) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466164312)) (node (node (lf 981886983751221386) (lf 963870383869182006) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 846777891659677752) (lf 68723570860085) (lf 68723570860085)) (lf 811075) (lf 3195149)) (node (node (lf 127005875364007) (lf 17046683732) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 1044959922884509788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 109412288176133264657432618) (lf 3162439))) (node (node (node (lf 1384601) (lf 3441023) (lf 1384601) (lf 1384601)) (node (lf 1080961229026295952) (lf 1022439170734014478) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1513271052884049936) (lf 6936768493214165762080) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2007251)) (node (node (lf 10182836929063844724740) (lf 119858445107246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1022435873407041568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865689) (lf 1153042463234687032) (lf 66526426865689) (lf 66526426865689)) (lf 14020088513050675216444)) (node (node (lf 14832607393) (lf 102262635135034) (lf 14832607393) (lf 14832607393)) (node (lf 1144019321196298414) (lf 140752723574840) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 9003056068993060733092) (lf 3162407)) (node (node (lf 7046897705) (lf 138552827412566) (lf 7046897705) (lf 7046897705)) (node (lf 14027399365) (lf 6789122473134578204686) (lf 14027399365) (lf 14027399365)) (lf 8389533805) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 138553901154406) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 6789194534027151147028) (lf 14698504387) (lf 14698504387)) (lf 7449927727)) (node (node (lf 13758505101) (lf 1026932871938015239) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 1022401787874983958) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076883) (lf 1153049058962374692) (lf 51133264076883) (lf 51133264076883)) (lf 7852564565)) (node (node (lf 3825410071) (lf 12080283700) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 1022418281623388198) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 990910678028746840) (lf 122610245066907) (lf 122610245066907)) (lf 141304358887615)) (node (node (lf 1318945) (lf 1080976068271833164) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 17181425763) (lf 1613893) (lf 1613893)) (lf 57731273498665) (lf 3424565))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 11142328842871013457958) (lf 1022407284762116108) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 130306155323589) (lf 7969786155846221561878) (lf 130306155323589) (lf 130306155323589)) (lf 13577312604388730732592)) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 140754333909014) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 7674692308155511570480) (lf 52232775721031) (lf 52232775721031)) (lf 7986798647)) (node (node (lf 14563942553) (lf 8855473082258443518004) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1022424879364341808) (lf 105015911276699) (lf 105015911276699)) (lf 1826911) (lf 3260675)) (node (node (lf 1026913085091496068) (lf 1026938369496236116) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1026932878649892996) (lf 1022435876628267088) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 909421) (lf 3375425))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 8781442908838841073806) (lf 1022401787338113038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966939847) (lf 7969786158045244817434) (lf 14966939847) (lf 14966939847)) (lf 974965)) (node (node (lf 3422724115) (lf 1035953267547095140) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245968695318) (lf 140754333941786) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122609976631447) (lf 7231970454783723536440) (lf 122609976631447) (lf 122609976631447)) (lf 13872496542763149099064)) (node (node (lf 14832378011) (lf 126456051843126) (lf 14832378011) (lf 14832378011)) (node (lf 1024061) (lf 124807321944120) (lf 1024061) (lf 1024061)) (lf 1859747) (lf 3162383)) (node (node (lf 8486322024707362447494) (lf 1135032458745249876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5973286983) (lf 1044959923018727518) (lf 5973286983) (lf 5973286983)) (lf 1941675) (lf 3293511))) (node (node (node (lf 1006739467) (lf 98965106884660) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 1022401787740766228) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1153018272367902752) (lf 16174948497) (lf 16174948497)) (lf 2023635)) (node (node (lf 12147925139) (lf 11677925422) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651826838) (lf 140752723378208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601361141784) (lf 1044939579771912252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 141304224653533)) (node (node (lf 14832607373) (lf 119859250413626) (lf 14832607373) (lf 14832607373)) (node (lf 4094107697) (lf 1022424880169648188) (lf 4094107697) (lf 4094107697)) (lf 57731273252903) (lf 3326247)) (node (node (lf 15637749927) (lf 1080981566367072342) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 6936768483318561112078) (lf 15638077641) (lf 15638077641)) (lf 7315693645) (lf 3178841)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 837765199679471754) (lf 139654083887216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 1153018271562596372) (lf 44535388921869) (lf 44535388921869)) (lf 1974511)) (node (node (lf 9961448974183116652550) (lf 1106004) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286613) (lf 1022413882503069718) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 8560118003799113007142) (lf 51133264076821) (lf 51133264076821)) (lf 16980549813)) (node (node (lf 5972893717) (lf 117659824472116) (lf 5972893717) (lf 5972893717)) (node (lf 33539064487963) (lf 1022431475763118118) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224362949183415074970) (lf 140752388079710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445881521099734106302)) (node (node (lf 3422871587) (lf 119860458373196) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1022431477776384068) (lf 55530505183301) (lf 55530505183301)) (lf 66527500738601) (lf 3408183))) (node (node (node (lf 122887) (lf 3391859) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 1022420478901846028) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 7969822184643240591382) (lf 121509793800333) (lf 121509793800333)) (lf 141303419347153)) (node (node (lf 10805715087) (lf 16107217008) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 792718203456716826) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 8560136023695180660784) (lf 52232641372183) (lf 52232641372183)) (lf 17114783927)) (node (node (lf 3959644171) (lf 8412553067204515938358) (lf 3959644171) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 990888681689284656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523604055) (lf 3383707)) (node (node (lf 56628540203047) (lf 14630469716) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1022438076188426328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 892971) (lf 3506497))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 401455) (lf 1022413881966198798) (lf 401455) (lf 401455)) (node (lf 1071971074081079438) (lf 7969822186842263846938) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 974931)) (node (node (lf 14161191059) (lf 102266258800686) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 1022413883174158368) (lf 105015777091735) (lf 105015777091735)) (node (lf 8191327264458147414166) (lf 1153024871048380472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 12684845197) (lf 139650191573046) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 972878681226281016) (lf 16980091067) (lf 16980091067)) (lf 107598678076773038304280612) (lf 3277077)) (node (node (lf 3288670247) (lf 1135039055815114836) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 6936768482219049484300) (lf 7047028805) (lf 7047028805)) (lf 1859787) (lf 3244369))) (node (node (node (lf 10403029131) (lf 12080701492) (lf 10403029131) (lf 10403029131)) (node (lf 3691405347) (lf 1022413882368851988) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 8191183119025716002848) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 5838921751) (lf 8855473078959908634670) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 1022420480512458788) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311374549144) (lf 8191237177614407335996) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513900345000124)) (node (node (lf 990895282853200012) (lf 131953878499386) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175925887434800) (lf 1022435875286089788) (lf 175925887434800) (lf 175925887434800)) (lf 131407277777063) (lf 3457325)) (node (node (lf 12416589993) (lf 126458467762266) (lf 12416589993) (lf 12416589993)) (node (lf 5167996995) (lf 855785093800067086) (lf 5167996995) (lf 5167996995)) (lf 893005) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 4094042125) (lf 9298194966416557129828) (lf 4094042125) (lf 4094042125)) (node (lf 44535388872717) (lf 140750240251924) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1022425977131155478) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 7969822198936891752496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523817079)) (node (node (lf 10268893333) (lf 126455917625396) (lf 10268893333) (lf 10268893333)) (node (lf 11585104750433446215706) (lf 140752723427366) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718605909) (lf 1153043564893814872) (lf 68725718605909) (lf 68725718605909)) (lf 141304291885296)) (node (node (lf 1351717) (lf 13691191372) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 1044959921273897028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404901) (lf 3178809))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 97318524477583) (lf 1022431474018287628) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 8191201127926667378710) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132506789224625)) (node (node (lf 11879456909) (lf 983047) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1022420479841370138) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110882003) (lf 1044939578966605872) (lf 122610110882003) (lf 122610110882003)) (lf 1144050110474928310)) (node (node (lf 12550627467) (lf 1035927976699134006) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 1044959919931719728) (lf 4094124085) (lf 4094124085)) (lf 17114587351) (lf 3260681)) (node (node (lf 88859811120685952419553286) (lf 15435874388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 140751984681048) (lf 14430036163) (lf 14430036163)) (lf 811083) (lf 3195205))) (node (node (node (lf 1384581) (lf 3539325) (lf 1384581) (lf 1384581)) (node (lf 132503030849705) (lf 1022425976594284558) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271052884082760) (lf 972881983452151834) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 679987)) (node (node (lf 12013756563) (lf 1080959575597416494) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 124807321747488) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1153029269094957112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 12684894357) (lf 112162668904506) (lf 12684894357) (lf 12684894357)) (node (lf 140200551866551) (lf 1022438074040942648) (lf 140200551866551) (lf 140200551866551)) (lf 134705812644005) (lf 3277079)) (node (node (lf 3825541157) (lf 125358687682646) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 6493929531958414721038) (lf 13490512069) (lf 13490512069)) (lf 1663147) (lf 3391829))) (node (node (node (lf 11476885643) (lf 12214919222) (lf 11476885643) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 1022425976996937748) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107586627) (lf 1153024869437767712) (lf 6107586627) (lf 6107586627)) (lf 2007157)) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639529) (lf 1022431475628900388) (lf 8120639529) (lf 8120639529)) (node (lf 52233044189211) (lf 1153035866433257532) (lf 52233044189211) (lf 52233044189211)) (lf 14093884496544902529118)) (node (node (lf 6375612443) (lf 8486529196882861523002) (lf 6375612443) (lf 6375612443)) (node (lf 1597507) (lf 140752723607612) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 3408175)) (node (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1153024868229808142) (lf 6107521035) (lf 6107521035)) (lf 16980484325) (lf 3490139))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 139653278580836) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 6493947549655459119124) (lf 1663171) (lf 1663171)) (lf 8523751535)) (node (node (lf 5167521805) (lf 13691297868) (lf 5167521805) (lf 5167521805)) (node (lf 12550856883) (lf 1044959918052671508) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1153042461624074272) (lf 14698569923) (lf 14698569923)) (lf 8389566565)) (node (node (lf 1253401) (lf 102266661453876) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 1044959919126413348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 1153049060572987452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141304358953183)) (node (node (lf 6375563287) (lf 13690896460) (lf 6375563287) (lf 6375563287)) (node (lf 14161600707) (lf 124809335259228) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 3309875))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 1022399588180606988) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 6789194535126662774806) (lf 121510062301387) (lf 121510062301387)) (lf 62129454063665)) (node (node (lf 2214731789) (lf 14630469639) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 1022439171270885398) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 855787295105056816) (lf 1761367) (lf 1761367)) (lf 8523800663)) (node (node (lf 12416393365) (lf 8486529193584326639668) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648923) (lf 1130506872374657072) (lf 103916399648923) (lf 103916399648923)) (lf 16980353243) (lf 3162371)) (node (node (lf 125906229436579) (lf 1026932873280389196) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 1022439174492110918) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1049465172316979368) (lf 3506491))) (node (node (node (lf 335889) (lf 3473785) (lf 335889) (lf 335889)) (node (lf 105015105904783) (lf 140752723214348) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966988999) (lf 6493974574551758274586) (lf 14966988999) (lf 14966988999)) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 1022438072027676698) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1153040263674527792) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543863466164280)) (node (node (lf 10805797013) (lf 9298122883533751631926) (lf 10805797013) (lf 10805797013)) (node (lf 8389107771) (lf 1022420481854636088) (lf 8389107771) (lf 8389107771)) (lf 1876195) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 1035953265466703956) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 140752253116508) (lf 1646665) (lf 1646665)) (lf 1958125) (lf 3211591))) (node (node (node (lf 1646745) (lf 3473791) (lf 1646745) (lf 1646745)) (node (lf 131953275027600) (lf 1044959917650018318) (lf 131953275027600) (lf 131953275027600)) (node (lf 12396716465226405969936) (lf 855780696961450016) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2007219)) (node (node (lf 10182981044251920580612) (lf 8855419035764380090414) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925158) (lf 1022438072430329888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 882809993186279484) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 14020088513050138345532)) (node (node (lf 12684796045) (lf 1135009369000935482) (lf 12684796045) (lf 12684796045)) (node (lf 139650796044470) (lf 140749837393976) (lf 139650796044470) (lf 139650796044470)) (lf 9003074083391570215076) (lf 3211559)) (node (node (lf 11342766245) (lf 139652339056726) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 6936696425724523053070) (lf 14564270277) (lf 14564270277)) (lf 7584194637) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 11745452171) (lf 139653412798566) (lf 11745452171) (lf 11745452171)) (node (lf 14698504331) (lf 6936768486617095995412) (lf 14698504331) (lf 14698504331)) (lf 8523735087)) (node (node (lf 918813498284261508) (lf 688133) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 1022405086409916438) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 6789194543922755797030) (lf 48933972369429) (lf 48933972369429)) (lf 7852564533)) (node (node (lf 5972893719) (lf 1026919677798547508) (lf 5972893719) (lf 5972893719)) (node (lf 101717040758936) (lf 124807321796646) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956933029675210) (lf 999917877283504216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304358756543)) (node (node (lf 270353) (lf 112158239785036) (lf 270353) (lf 270353)) (node (lf 46734412128323) (lf 17181728958) (lf 46734412128323) (lf 46734412128323)) (lf 66528037642343) (lf 3473717))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 91277957880799342247591950) (lf 1022408384273760268) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 8191147084731138834454) (lf 114912724033677) (lf 114912724033677)) (lf 132507192074449)) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 1022405086678351898) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317923927) (lf 7969840213335401267248) (lf 65427317923927) (lf 65427317923927)) (lf 7986667575)) (node (node (lf 14564139161) (lf 1035926878395613236) (lf 14564139161) (lf 14564139161)) (node (lf 105015911211163) (lf 1022425978875985968) (lf 105015911211163) (lf 105015911211163)) (lf 69825364451415) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 1035945568885194836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 1022438075651555408) (lf 1630279) (lf 1630279)) (lf 893027) (lf 3408193))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 8781505959783715651726) (lf 1022405085873045518) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966939791) (lf 8191147086930162090010) (lf 14966939791) (lf 14966939791)) (lf 958547)) (node (node (lf 10134659219) (lf 1035953267681312868) (lf 10134659219) (lf 10134659219)) (node (lf 11437512781245968597014) (lf 1022407286104293408) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804653068487) (lf 7969840217733447778360) (lf 135804653068487) (lf 135804653068487)) (lf 1024123)) (node (node (lf 10403094669) (lf 131953610063926) (lf 10403094669) (lf 10403094669)) (node (lf 8389107765) (lf 1022424879901212728) (lf 8389107765) (lf 8389107765)) (lf 1876069) (lf 3178773)) (node (node (lf 8486322024707295297670) (lf 1080990361923141716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047028807) (lf 140754334498910) (lf 7047028807) (lf 7047028807)) (lf 1958115) (lf 3342663))) (node (node (node (lf 1812045835) (lf 12080021509) (lf 1812045835) (lf 1812045835)) (node (lf 3691421747) (lf 1022405086275698708) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 6936804522011184791584) (lf 132505178579145) (lf 132505178579145)) (lf 2023603)) (node (node (lf 12147957909) (lf 138550143057966) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 1022408385884373028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376776) (lf 140750240579644) (lf 14564376776) (lf 14564376776)) (lf 141304224522429)) (node (node (lf 846764701211852940) (lf 9298140900131284402234) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107681) (lf 1022425979681292348) (lf 4094107681) (lf 4094107681)) (lf 108203214782563847118798918) (lf 3375405)) (node (node (lf 11879653541) (lf 1144031961552978006) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 855780695753490446) (lf 15638143177) (lf 15638143177)) (lf 893029) (lf 3211609)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 4093992973) (lf 16912449656) (lf 4093992973) (lf 4093992973)) (node (lf 51132458688581) (lf 855785094202720276) (lf 51132458688581) (lf 51132458688581)) (lf 16175194287)) (node (node (lf 11745239183) (lf 8926462036) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 1022418280549646358) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 8117450189224807006246) (lf 48933972254741) (lf 48933972254741)) (lf 16443547829)) (node (node (lf 3825475609) (lf 963869284357554228) (lf 3825475609) (lf 3825475609)) (node (lf 32439015923739) (lf 1022435873809694758) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 8191327254005001420868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445881521099733975230)) (node (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1022435875822960708) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642313) (lf 3424567))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 105015240155307) (lf 124807321583628) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898132676) (lf 8191183113528157863958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419347121)) (node (node (lf 11879456911) (lf 16107233392) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 1022413882771505178) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 1153024870511509552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 6107389979) (lf 112162400469046) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 1022438073504071728) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 14967070935) (lf 3178761)) (node (node (lf 88858040197222780681601030) (lf 1026940568519524436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 999917871176597592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909411) (lf 3522881))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 1022418280012775438) (lf 7583703087) (lf 7583703087)) (node (lf 1071978771065159822) (lf 1153022670011826202) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 974899)) (node (node (lf 10403111059) (lf 112161863598126) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 828750299010629664) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571222) (lf 990896383974932536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827)) (node (node (lf 14832328845) (lf 8486529194683838267446) (lf 14832328845) (lf 14832328845)) (node (lf 16980091061) (lf 1022435875017654328) (lf 16980091061) (lf 16980091061)) (lf 107598678076771388835266596) (lf 3326229)) (node (node (lf 3825541159) (lf 1144046255204073556) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 7231916387398939181068) (lf 5973352521) (lf 5973352521)) (lf 1859755) (lf 3260753))) (node (node (node (lf 10403045515) (lf 12214255621) (lf 10403045515) (lf 10403045515)) (node (lf 3691405331) (lf 1022418280415428628) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 1153022670414479392) (lf 5839167571) (lf 5839167571)) (lf 1859763)) (node (node (lf 84023517546404981246148614) (lf 9298239972726016966702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 124807321780260) (lf 3825655833) (lf 3825655833)) (node (lf 119311374549144) (lf 1153029269363392572) (lf 119311374549144) (lf 119311374549144)) (lf 9445872513899808129212)) (node (node (lf 990895282450497676) (lf 12483231802) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175925887434784) (lf 1022438074309378108) (lf 175925887434784) (lf 175925887434784)) (lf 135805324288199) (lf 3506477)) (node (node (lf 15637815465) (lf 131956025983066) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 8191183109130111352846) (lf 6107537483) (lf 6107537483)) (lf 16175177957) (lf 3391835)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 4093943821) (lf 9298240003512342544486) (lf 4093943821) (lf 4093943821)) (node (lf 51132727140365) (lf 6493947550754970746902) (lf 51132727140365) (lf 51132727140365)) (lf 2089199)) (node (node (lf 1140973581) (lf 1026938371845161046) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 1022431474689376278) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 8117396151526836600880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121147495)) (node (node (lf 10805780631) (lf 131953475846196) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 1022418282294476848) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 68725718605901) (lf 17249059068)) (node (node (lf 3557105701) (lf 138552156323916) (lf 3557105701) (lf 3557105701)) (node (lf 97926681115943860034904068) (lf 140752723673156) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 128108608659657) (lf 3359035))) (node (node (node (lf 1237127) (lf 3375481) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 1022435872064864268) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 1153024868766679062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419117745)) (node (node (lf 14026940557) (lf 1106040) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 124807321698330) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 140750240481328) (lf 122610110881991) (lf 122610110881991)) (lf 66528440295513)) (node (node (lf 14698111115) (lf 100063611879478) (lf 14698111115) (lf 14698111115)) (node (lf 499771) (lf 140749300326448) (lf 499771) (lf 499771)) (lf 139652943790294) (lf 3293449)) (node (node (lf 127005875314855) (lf 16107044948) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 140752723837016) (lf 15503777987) (lf 15503777987)) (lf 811051) (lf 3227973))) (node (node (node (lf 1253521) (lf 3359103) (lf 1253521) (lf 1253521)) (node (lf 132503030849681) (lf 1022431474152505358) (lf 132503030849681) (lf 132503030849681)) (node (lf 1513254010118275088) (lf 140750240301082) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 111830139851395718072385586)) (node (node (lf 14161240211) (lf 95665565368366) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1022424878290599968) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8117540271112959230008) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 14832378005) (lf 8855355991966666555450) (lf 14832378005) (lf 14832378005)) (node (lf 140200551866543) (lf 990893081346408504) (lf 140200551866543) (lf 140200551866543)) (lf 128108474179749) (lf 3326231)) (node (node (lf 7046766629) (lf 126458199326806) (lf 7046766629) (lf 7046766629)) (node (lf 14027399367) (lf 6789077437138304417806) (lf 14027399367) (lf 14027399367)) (lf 9224444023323630321834) (lf 3424597))) (node (node (node (lf 13624369291) (lf 12482723845) (lf 13624369291) (lf 13624369291)) (node (lf 12282405043) (lf 1022431474555158548) (lf 12282405043) (lf 12282405043)) (node (lf 6107586579) (lf 990896382364319776) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 819738705199775878) (lf 8855256909476329340980) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120639513) (lf 1022435873675477028) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961290) (lf 8117540273311982485564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1720444884832141422)) (node (node (lf 2214780943) (lf 9298239979323086733370) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 140754334220348) (lf 4765294659) (lf 4765294659)) (lf 9076870068535266394310) (lf 3440943)) (node (node (lf 385067) (lf 126459138850916) (lf 385067) (lf 385067)) (node (lf 1679563) (lf 990896381156360206) (lf 1679563) (lf 1679563)) (lf 15906676941) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p34011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c7394e6d834639b273bc271053539d64358dd89ce717bc2a0868f069209bc17985551ce30a6c405c80b105e1e3a737c201067e36b2736c68f0a8217bc12a81ff069215541108809108a1dca735c26f05e60b2a734c4750cf5358e6b1865e9b67183435681b51b6608ca733c8610ef539960e98b1a9c9b39340284e63847208fc19c4e618c261c5272fc6110b0139766b087ac9cb720bc4054e598db21b7411f83689caf182c2b7473b907a1cec0284e5588ca38e671c80509ca7202442288569ca308ec0e44759909a1d62720c12b1c8120d642a88350cbd1cf639e80508ea3213c3a84e4f87a613b2726c7450e71392e4da85211329392628f851d130d391e4fd899f0a36270a722c3c508b11e5e42287969c871a3c41bc845106e197a3c5c8550f151d36426874c8e8b213c3a24e41818201aa71fc0c300d538f61c6849c8e7b1cf407388250ea936760288d9d0fe138ee238806a9c731cec41e87d49c6f02e40354d2f9a5e0dd271ac12f00d538ce1008347063938c630b824e9c5f34d434485b30dc138b618e8e250a0d38ae17782e701ae04840804e298db6187c20487190cda143a713c28f051a37226e8c6d90c423742712c7a90f721ffa711c0c1032138861a68d049be737cc38a47e9908a1fa270fc5330e0538763dc87a89c371e6440bc82f102d386612a82309c27384c428485f90be1e7c37fc6d10dfe195c18c4e179ac221426d6c6d51b5935b636a81371a660c6c2e18d6c9c2b0314239806904d5384e430879f1a6538461318cbe9c1f1a9430586fc9b87175433a851489df13bc6e14e0d8b46382e0fa83109c1313441774e0790c21eb2702c34d04aa0de2701c3e900d5380626882ea9bff161c3204dfd8dba349419b8d27051a0a3c6e54dfb8bf21c8a6fccd9d00a1349636e85dd0422084c6924df788f612e26fac57b0b4d1cd639a876e9be719bc198481f903e17126f8c6130e2537be359871290a71b3c35387008e5f1cbc4294ded841a177a6f5c6dd041a0d7c31087190cde0ce26f4c6dd041a0d7c31083310cde1c623fac8610fe9370e36985030a0216e46e14de786ba0c220a1c6dd0426050c19b4de5878613026acc6dd1ab1378e36785f3069a095437383791bc3214c42a87ae89e7101c2ef44ef8d9e217c43187350e5e21443fb85030a0216cc32786e089b7035c082426789de019c279426384ce018413144d589b619b426a4ddf8da21aa437f44078816101c0114ddd8f0637626edc3c30d6e161422c8453049202e404d4dd98da21a9430586fe8ae7150c2b94dd78a92186c1e186b70b09375634489109ba71c6c38a4dd186be1c526e7c3610e2920762a4854d0391206e39a881b0b891ff62e2822d103a21543be47318e621ff26e6c8550fed372e207840d0045372620284010045357e6af87f6871301fc1c480df0045371e12d86289b8b20544324dc38caa1bf26e0c54b0a9a008a381c6d10e051f4641787d09b7f18a46dec85310aa20a26ddc2590bd2369c314877b10c2209a6dcc4790a3613fa6dbc6d10dfd36d62a386930bfa158a3c1cda310bd1cce39987829b6715c43bf8815908a20526d3c1ff1b4d0c2e18585c49b6317143fd882f103d36be12a822c9b5b09cc18c4dab824603fa37ec6d10df936a609783109b4f09641164da58fea368e43088508f0320bc3c04da1838e18740e54d9f819e03c26cec8250e79366e145867b01b60ba26ccc03103ce065c0d742bf85aa0c1a15ac2b50cce0afa6cbc04103d208ec0e34d9585ae0c3a069c0d501a619ea6c9c2810661364607f86bb0201348613f82e889831ae469044bd897a130433d4d8f805e049c0354d8d832e06b40d58d8b8d2e0ae26c4c1970359361e15c82b50d2e07cc2d347a1868e1e82226c44d1b0a0f142238381086d36161ee83df086d360e30d8d8187fe177a6bfc4030bbd133e26784cb0cf535f602183e300d535ee635870f18d935e636e83669aef152436c86b10cf535d60ad8161057935ce1f686390b511d8642787609ae304ac0c840018016000c000805107661cdc3e2c84d0f8935be367879f0f4e1cd439888510ffa1404281864f0b661ba26b6c65d0a0935ae36b85fd0d261bca382c6d10d521c126b4cd650dd2359e42887350f3e20cc18c85bf0cbd35962d785b50cbe0c646b1c837108a1e8a6b0c8610f3d357e39788629a47348c28b4d5d85e60dda6adc281057915862a385609ab30ccc19a86670b9a1be26abc19d04a608826aac6db080614526a9c6d70c02100c37c86650a291ede39987b69aa304dc1904d4f8746008a6a6c6db090214dc204850e9a971b6c24085370812145a6a2c68b0be60d3c37147a18da2351439a88511a821e8439788630e021c0c32685ad0dc5350618d86511a8135264318d4790aa1e826a2c6d10f3e217c18d86570e01350e13883189a830c742da86e29a7f1b443fa87f70e6a1cbc42888630dc216b437e4d3d8da21c04431872f0fee0fdc2fa8d3b0cb213fa69dc6d10c1e07fc37f8d398b8a218c185c85510390c261858065061134de34282fb0d9134d636984790a3a13fa699c6d3026e0c72698c2550c1e0dd437f8d2f8f5a34b6430885e9a5717cc1a686e69a531aa43804d278a2a19e419b4d258a2a348e2438489004534862a4861d038a161268fc6b50e31168e02f806504d516862d080690b45) (ReplayFast.packedGroup 6 0xa0433d4ee9866e08341b54ee79c72118237ec69d0cfe1bf2772c5eb0d0e1b82771c5290df13b8623c8ece9dbf0f0c2294edd8d6218643894edb86ce344276cc5870afd3b5e431872f1a7f17cc1a686e28dfb34fc27f85b30b721b843c186fc9dab1cc443487009d9f1a2428e8d311a7e13fc4318ece9da709242c24ed1907e34b43804ecf8b721bf2766ce5b0aa53b2e3c186e29d931b8c70b831a8f0f1fac3c34eb98d0211ec2708eb89d8f186435883e107de15fa762c1ed038d3b0e1cc87ab00a13b062fe86930de13afe03d84549d7b1f9441f4ebb8e621e1a75cc3971bb53ade03b809a9d6b1cbc4204eb3825e13e2758c6810b161b1a757c1f90b513ab640087f89d570d4419b4ea98e721dac0db4ea7841a0cc2752cea50a051ea63d487f69b9f17b46e74ddb8a36376c4034ea59b4a1ba2698cdcd0e5e34c2751c0f70eb21cb2750c5f30dc1203624e87e31019398e2f886e09caf180429186f09ca317c428f8e2f1b4a1b82722c6010de5390629486010ded38ce29486f09c5f11ec28f83f709fd38b6359853d1a3138ae1d4843a9be707dc2d24ddb893a1f7c3fc4dd38d1a373e1cb85529a33187c3894c99993215b468c4db987020f126d9c7270e59369e27086c4900f0fdc4034da38c36376a6c6c03b1d4535a601d8ea09acb1b547164d518d9e35a26a1c2011d4901ee01e807a802b00547224d419d0638aa698c6cf1c5d348e36d8d229a5700c46c645b18b623592694c6cf1a81349e3688d3090c3150c6d948558db237ca226c0430899213e36e8d26909b1b546a848458db2368a421c6d91b9d20f636e8e6290771b546a148398a86395a419c0411ca120be0fa8e40905b1b5471948258d9e34aa15fc121057d208e3048da690431b646e948118da234a2403c6d31b710c7636a831c8aa715042a940e5804e03922b7c5430add069601481a4873700ac1cd439980560e621cec02b07390226012808881ef00dc07b40e9804e03a204ac035012906e601c81b8837700e40dd41b7807206da075c02701d50e7e015839e837b00e40de40e7804e039a1dac03b07690ede01d83b6876700ec1d943b980760ee2380c6d10e0115c62a185708ee321543b847dd90aa1f72401c855100d1e1643087848fcb218440847d790c21f923c9c8610f25004641280108f8320943e04763904a1d8a3a4c8250e911f2e41287d68f9320943e5472b907a1caa3dfc83d0f7d1da641e87688ea720f43a947b9907a1f223cdc7b90f351e463dc87908ef31ee43bc47eb90061faa3f1c8030fc5207e417881e901320bc4164801908a210a3c6c8450f191f7e42287de8f87211440447ab8f561f0a3f9c7ab0fe51f663d587d88f9f1eac3e7473f90021cfa40cc80110311dae400876a8e53213c39447bd909e1ef2393c84d0e4d1d9642687648cbf20ec32f47879072197a3c2c8330cbd171641185c48e8320842e2427d8f0a09f239fc78704f901463a080508e731cfc02847378e720142396c73700a1004639680108e571cac00847298e5200423d4c7a90f7221ac37e47f78a6604dc18d865d0da20c742e186570b761bf443188550fee141a18cc6d506310c8636a832086371b5418d431f8daa0c7a370c6cf0dc11ba636786e88dcf1b3c37345038da6140a283c6d30a0d13fe36984fe8a031b4c28045058da614122aac5410aa9155e2a085569b5700fc6d54e618db2398272fc5491cbd3a162348e849d0317ec7404df18db237c2714c53b1c5137be36c8dee9b2300fc6c84da1808236826cfc02f1b3d136e01f84da9b271b746c94d8983ce36226b9c1f91ae5071e02081c6839301040e441cb8082072a0e7c041039d0f1602183c48e2f1b6438b47158db21c52389c6d90e251c6636c87189a3f1b6468f41cd808207320d6c0310359144e36d85128a231b6c28843398dba0ce228bc6db0a2d143e36d850e8a2b1b6c28a4d538a46354a37ac6d70de9066e2a6819a8717152c1c545858a921612080c03f0201041601f8104820700fc081409b807a026a047c02d011d03c601780f081ff00fc07f45638a8e158a2b2c5470ac9160e2a485828b0315242c0457f8a9215fa0d5c031035506be01881ae836300c40d843a780660e9a1d2c03307490eae01983aa875300cc1d443ad80660eb2198c6dd06610cce36e8332866b1b7419a43378dba0cda6a2c6cf1a89159e2a385668df31b5c37c46f78dae1bda379c6d70de51bc636b86f092df1b3c4b74dc38db6370a40ec04110393a961a381371ade34ca393c72700213a8e0588ea18796395203dc09b00f201ec2ef4e9f80a203943a88738994b331c3618ca49d3b0f142a583870cf53a6e33d80e11d253a662eb821304223a5e33d8e95890612140114e938bae17540408dc09d23324464d82c5185131f663e8cd506e632da11ac237046a0b9a747c03d008209324b7c6d30daa25ba746c5ef1d17068c1104e898a6627ea743c04309a9391600d840b1c893a1630a83ff08ad3a0e01f804105dd3a0630a84690c8d39d66d687a90f7239d273fc5430c1a1ab473f485f840e217a73fc1b50ae1217e307879f8d9e217a39ac7350f3d381e34385eb0dc71b3c371478f8f1e1dd641787748ef7381c3bd46e58d9e1b926a1c2071a85368e1ae8e6090bf1b8c6d1885e9cfb217473dc7b706e937763678ddd0dc539e60d9824a9ce7)) (q (ReplayFast.packedGroup 6 0x3a6412383688eff15a40fc83e30b4e1af416a82d7075e161c40a83ff1f0a115c2a382f10efe25ac2ef824713e125ae2b486dd0ce6135c6dc89ef12d610dc33f869f068214643638eb50dc927c641c836891f33a5426b483980f2176c16882d700863c8c04d805f01660c4421d86971d3236e23bfc3af102a02444f884d70ce6177c0fe824711f209543bf48158d4a37646e288388eff1834118877f0f022054433856f1bb21a7c51046bd87fe3e1422b854700863c8c184830f0d2e017c09086bd1f2219bc33c84d69f233e4433485df1f27091c03d4f9189ae19cc2ef82471d320d9235ec3090d2e36e435e856705463de438f4f858a8e0ffc387871f0dae1a4c2ef8f8506123e446dc86bd0ace0a8c7bc4f91899e0cac1b34f858dae0b5c7c24f8d8dae0c3c6ca8f8585a2133c7bc4f7d8ad211a42fd83ff1e46185431d81f51f0a018c02f80b7017a0c3c6ca845708760b443878db907021c7c7bd86d71efa0ea27c2c5690bf611a430a8f8d1f093e3e10382309f1b0ffc36c870f0e12115c7bfc23f1efe36e421d8f8b80e6026a6dcc3dd1b713dfe0fa804307fe3c8c1dd806b0242135c33286790cea3dfa7c4c78104613e160fa83ff0bf6185438f86d71f0a0c241878695024e3e1c2a685470cee0d9c1a981ad05793e1e2ef823704c13e1638f81f5008611a42fd83ff1e463e14182806b0a5236127c2c2d105ae1c7c2b481f508d217ec1ff86150622019c7bc83bd1ef614a47bb4f8394e6292453d8a7f007202940158ee69f032a1c14c8b069eff133c7ba84569efb010c2a38563099e177c33d819908ae01e474a4f77877a1b5c1ff84371eea115c7bb84ce9ef71bac34983a9086d3de636b80431d3a36e437584369eef151c1d44f75847e02dc1304f23806600b421d41cd85a608ec0e644ef8a323c8c27785270a4a284c50a89bf13361a242f886e11e5e21443548d2d129e3d5479988ea9db30a1c76c4f73823e040a7b8c61b038616127b7c69506a60a0437985cd066d3db63b887ae9e4714ec277c4ef13ed275e0ef8df8931b187c7b0496388ee3c8a4afc28706ba35bc7b048d9850e0d7419944ef8a3213bc46c852913ae26344af896293af23644eb87ff1c3a236477989749ed717b47a24f6984e20cf418d4f3580be09a276cc35b11eb083419c48f387ee109246cc8f309de13ec29f852911b223d24c6c5030a020fdc23c898c91eb26fc403899a91b31c8c39888690ff6396c1aa85291ad6285440887031c1e1c044a785ad0c06183c34d8f3311b23b6447a4dd3923e068c50049ed8d3a1c024d8c0f50d5e3ce242ac35f10a923ce27786d711e60a1c35a835d06aa3c9c79983330dd6098c0a989b104ce27844df8a1111d6138412a8cb893630a1c19885d70cf63a0c74c84cd00ba00c402d82e9057a0c42479c4ef0a3223cc294853d136213fc1fb899a91e7253c3fc87e90a7a26c44f68f3513c1237674c833091b323cc46e8dd311b13cce143835b143d3c3e0e282ee92ff06cc11948f781ae0402277ca1311ee14644bf84ef12fe23dc28c89d71e1d25fe47b897f0a32285441288511a5a1c0438186550b7213fa4bfc97f050e0d7479981310672174c3928f609e6723dc28c8f0e92ff253c799881110c61cbc28c882491ef13ec28c873111ee1c944bf4f3985e609bc1664a1f841a3ce475348f790d21bec29f8f671c1e20443818a1f129e183c47b4f6790d2216c38187010b5a19343704d29826e34a27b2c0f505993d8635a835d0e2935be2e9833892ff28547b089d71ade210c4bf4d29868234a24bfc7ff1c3a3d94779897e9ecb1ffc70e897511d60d047b1c2071a6535be4a787ff1c3a35bc737897e9adf14644ba83411add3d867938f3314253d7e143867a9eb31ffc3988e1d10d23d624afc479100e257c2804f5d8c361adc1e1857e9eb7068c3478554930309bc41b44ef930213bc4ebc13712e926064c089d7026e3d227acc7030e0216ec32b83209d9f11e434e8ece9eaf0d1441d4f558c1e1c0a47bc3c3098223da7a9c6950de5210e35a862110853d4634f8836909b081c4264f4f8a8e3d3634b867a92bf04dc4af4f4b83460a6a787cf0f0a013c9e1ae82870d6a3c9c38a4f4988f214027a3c62106be1c627a2c3970aad3d0e1a88f4185023ba479e4f339e66285279fc3511b253cf61a88f1a9e770a0474c8d929e673ccc4a74d5d86963572799c5190a7a26c44df89e10be60d3434486af0dd2215c3f48f329e73056419c4f3785f21b2279ac9bf1e673c8c5084f318e661712797c6e10f061c0276cc3c31db135be1398d6e9e5b3a6419b4edf8c363b7a795c5ff1e531a5c2b04f278ba60ce40ac83309e4b01cc01147058c163c74432870492c704dc4b14f2381ea138425c4f2189c212724f6c6af0d4627b278fc11d01fd386e70d82ca9e3b150c35688369e370a041994f198b0e160278bc201068e36b278ac8010d913c4e034806509f13c4607a8df69e1f14f44d8c47b08f226c2786c273063535be6b7831a9e171e4432f41cd83d6073242ac621041a2152784c12d09f2018c0c84f078b86141a782c25506e93c0e095830e9e03017c2394eff85020ae277bcef710a235844164efd8ea21cda77dc5b30dc13be60a08dfc9def1a2469f4ef582823bb2779c33f04020c72778c8010f453bbe23b849c9ddb100c29285149dd7) (ReplayFast.packedGroup 6 0x3efe24b837f07313ef60718297092e0aec4874fbb8c321c623d5c3990f561d2a7dcc0c508e53ede21884729e6b019479a4fb58c3e177a7d9c12d03213ec62d181909f5f019c0c84fad8f561d5a7d5c7ad06ed36fe2f28dbe9f530f3c39d42098bca1a2c1a586e2840b0f64313822d0466081410480a51b6510ce35c861d038a1602214c6950df10bb621484330bbd0b96176866f05c93e9e08a80c9096603da7d2c3ff087909961288264877b02cc1de4fa381ba19ea7d0c0c901cd0ace0f9801d01a60acc7cfc55d035d3e7625384f09f37157c1d44f9788560e927cac75101cd3e4600380889f1b0b140c981ba9f0f0a5c07287550e921d8c04480090349025603680949f0b156c1d446ff9a5a358437f4f838cee19ac1754f7f8daa3dec40f87a510ce1bfa7bdc6530cb63de66db8f779a920c626dfcdbf0dc139560f881ac853709bc179829a9c5703046b84e03832606940dd854f0ad2169a47cc0331c05176e1eb80af1ca90ef6039808e839b073436b86d90e3d073623486150bf60ffc1de8457039a177c03c82470bb63ddc21e477b937a14744fa46bd893a1f7442045db8a32185423485fb07fe0ef422984570bb619140fc83e3039a177c71585a70d7a091c0fe85870ef60da4178871b141628344b983410cfe23e4372483990021b1a35ec24700860ffc791883906560c2435e86970e123a6474e4e2b8c2a11a41ff83bd08ae17ec0e685df048e01e422985db0c8a0f8c1df859d1c563dde059809a9edb0d344bc4ee78d021a743638847107e396c69685531cb316b46db49478d461a844a34dc58f0a20fa6dcc2731aa135e67b6837491f3215c42888011ac21b1c32b83188bb7185423483ff077a115c2fd81cd13050ef60e685fb08d218542ed8645130611a430a83ff08aa11a430a85fb0bb619140fa870f039a0ffc1de8669061e017c6bc8f868cd30b5c1698e5e877b07d438783ff0e3e1b5c2ef82370cd23e141de466980c609821dec3ff0e1e1c7c36b81f5077a23e47c6805f1f0d0ef61ff844d086e0ef41d445db87fe17ec234861503f219a422a83e31b8a11a41ff86150cd211541f1863b039a0f0c1df85770af6176a6c2c127054e0c422edc3ff0c2a1c3c2fd85db06d21b742ef8323065e1c7c6a9853e8bb711a41ff861508aa010c38785fb1e460934107820d0416176c01183670516361433d84890a7d361623485fb07fe3dec38f446383aa06f222ec45d0092118a334c70f039a0ffc2fd861508a236146dc85850cd21ae42ef824706d536e6169824906d5361638781cd08d217ec1ff86151b7107361ff85fb08d218542a485470cea19ac0e681f90b4e0f8c7c88452839b1dec23485fb0c2a189432285470a960ffc72c81cd1f2920be1eb8bb0839b15240e68e591efe3e5c2a6854703ea06b405e854907fe3dfc22b870f0086073479184110e3e3614417806b020e3b9c5778b151636294c01481df07ae00d47cd4ee78cc607d42a483ff1efe115c387871f0cee361405e80430cd619c474e8f77086a3c8c03581070a9a151c0d6841100723de45338b9d17622c1c052802b07a6074c7734f7980720ffc79181f5008602f422b870f0e3e361403583db03b23e0a6c2c3ff07763de46c24f8383ea0ffc22b870f0a921c7c5108043039a19ac33b86710cc610440338107024e04ac74e8f77086a3e0c0138f9b15c62a7c0bf8a5e9f373b9c05280af149d3e6609382bc9f2f07d42a3854d08222eb458b8bbb007207641ec8a61014a11843ea8769035a2bfc01481930e7606ec08382c1061d3e5621d83dd07513dfe33586710a920ffc22880b71efd39660fa83ff1eea11523bdc4690bf60ffc30a85690ef611542298e590a8e19d43358f910c8a07d47ba4f9397462c5c2b68bba9f231c3c0fc85a714420fa426c84370e3e3de6291853e9cb311a41ff86150ef61154229870f0ad217ec4c186451b7336e436b871e9b7307e4387803d1e46177c03c824701360dac1b4806300be02cc16b82d106460cbc2d38311087a1a5c796867b0a1214fa4c1c0b7047e396403d496785aa040a3bfc7391032166a3bdc77f0bf611a41ff85690ef6129c6dc843b086e010c30a8f791306115c03985290e3e1b6438485df0136198c33b823f12ce3a724c1c5fb08d20ffc2b4877b094e36e44c184369efb28642c58a069ef30ffc2fd84690c2a018c03080b3017a115c3228dc59f0a169a3bfc5fb08d20ffc2b4877b094e36e421b86150efe115c4c1c70f0a521c7a4b5c06100be0c424b3c3e30c8923e6375871e8eff17ec23483ff0ad21dec2538db90876175c2ed861501663e4a3bdc0430ad20ffc2fd84690c2a3df4322858703f20f8c2d385471f0a115c3bf86d90e361c242ef8079048e25ac34b877b1b723a7415185668ef7288403c824703fa024402183af07fe3c8c17884d711f2260c108869f013602cc21e85190ef619fc36388471082205c397856f0b5a1b823bdcdc512ce0cfc3bd4dc58d3e1a0c3638847102e15bc30688ee8ef71dec4704a2185aa27c6090830e9307091c0fe86d907fe3c8c17886650cf23a644c149ef8be61a243714983812227bc1a6833f130527be476877b8c1a0954118877b06e925ae188805f01351dfe23486150bf63df432283ff0ad20f8c0fc85a71f0a115c2a380431e461af416b82d10efe1b5c3498f790bbe))) (q (q (ReplayFast.packedGroup 6 0x7c88480c701ce1d5c3f9804f09ce13b4253910b05fa2fb464d8451195612cc61480d7024243d4625510f817244365f6910b82fe05ec61480d71895442624b9107874a32a27a6c27f1e990e061c083dd0749440e0af910319614416055841d0111440e0ad814717aa312c055841f220301bc04450ff8d6614f486c50fd87960eca87dc12d016a064287cc249194d43de7e58100a1eb05e46148967194d43ce25a83b285af033c08042d185ae0b4433d50f183f20c42877c3eb09ed43b60eb81d319360aac6444fa980763ea2156c013002e01aa151c2ad054619ea875c05f00c613e2874c03702121cb43ac8f9d01ed204e41a88130ae53e463ea87d30ea61d147c880e4a1cf10d41d250e580760dfc76150e383f2169a870c61b0b01437e1f58123098613c27cdc3e91f350cc60f383308e7b009c39e50dd804e04541eb873ca1b70dfc2b683b4817700b405d806aa1b3187c38c483b867a20ea86bc6a108ee1a0c364883f0fae12ea86ac67f0dc53d1e29e8f468dff080437f4e4b8d520bcc6978db69c930e141d54e479c92392c7234e499c92391a120c2390482177a869c0cb09363eb2868c4970e9e039a867c0cb052e03926ccc55d1b3143363b581baa197032c864c115092a412682480e6a18f133406d81009b57035c6d550c583a6064c0d250c383f207c42b14ebb9d761412860c02b07a637e285cd0b916d542fe539856d14f942f62598aa8a17742ec5918373168d42ee1b78371163d42e61b78b4ca16f01dc6e04f819f022de2132c03d00a60992149c29315e62d1c14c8a76a16b028452f50b38c4e2b8a858ca6f022a2b92857c58f138d42b609790ab87d613e24d4c589135124ae2a385491253249c495858f1251427e0708dc0a137426c5ce83d11761399684f8e65160d42a631d85a0a14f04640888a80a14b0b640e550a381663e2a094c12909f124c605880a314bd24be498892ea1430a644874295858a23ea149c29514f20a4c5384295852a0a5c57a4f9986123e64187509f83be0764577509d805600a457c509b87b20f545ca5099814e02bc51e5097886a0eaa84ac9af1365424e013802b14f54246155905aa11f402c3144b0b96162cf40ea8b1a9617078c0ec8b0aa0d30f84834508d825e0f8427c508b94fa12cc53549cb80ce01a4188498f939616244e8498b931e262c2c5898892631624498508985f223f2843c5470a9207e42d380670621416e2a3854d20b5421684289ff0b222822842c58b0b1e2802841cd610f11420620e8a4695772d4c5a7841d146529b655d8ab1052e29b283fc55115bd41f63e0875ca0f700ec01b8a9c935f151c2a489af0b1626b283cc66b0cea136422384d6a0ef126c487507597a22efc3618b64a0e71c3c39150718a8e15340f981aea0df2e7c24b8bbea0db2b7c24b8ae4a0d7151c2a583a8a0d315242a584bf0789419e21583e5074d41961628a8ea0b300bc82c5063960e2a1c14b8b60a0c32d841b98b3ca0bf2bcc2a88b4e9f6f02fc7db505d8eca1cb282dc1f1035d2ee656c8acf052e29ba5d3caed16ca0dcc5a04aa7974e2ee42598aa6a0b3034403a8dc0a0af1c6c6f850558d261be2829c13f0276008a72ece6f1cba0de2828c6070d3a36da827c52f12d137d61f18df49b3b3674273504d8f921fc2825c0e920931d5c3f984e69beb07b46fa504787020ea2822c1232087131c1f084f4a08315f40e5503f8812115a81ec75101c940ee0f581ca9b3f04746cf4331832e06aa146c28d04220cc2762c5851d8a15fa81cc56703e615827efc6811fbd40de05e80c508750e862fd846f074210ea6fec1410a4a37f281ac0b51d6d40ce2ee82110426348a78ac81105f23c54432503186ba347a817c3ff08d23b7a816c4030a1d40ae26e812309f140a62fc8f5386a63d4a325c1a31e15192632585c70c91409e6e185dea04b0f0c7ae901b09ba16146d581ed003a071a811c5390e3140860908102a03f1f94428501d89be135a80dc3c30d6e134a80cc50d1bf9360e2a48d829ebf1b747af50179c3a21ac6db50158e361bca7f0c5ef05f6068c7f050138b1218146e350119b6e16ec18c500f8f1a200441b829d091e1b22806c6c720172004415500984b6088273bc2fb1ced401e14383309b8f17a46e343178b7e0c5c41a50058846116c32050038b3a184432050018c2637ba20cc41904493ffe361849c9e170a6c1378f0a9ffb396c3fd4ffb87d20eb27fcc26f0f093fde22d862c9feb0be47378ff39cba0dd27f8c6d90d6a3fbe13f867a9fdb096c1ba4feb84020c627f4c197038d3f9e2ab838d087d3f9633782b69fab3f544334803900620a241cc83910c93f8e2c88fe18aaa3f743634fdf8b22154a7eec80310813b3676688469fb7030c0c84fd99a5a36da7ebc28501da0ae27eac8090c513f4e0798d209fa31a2c1a286e29f9f05042408eec9e771b7479d4fcd9b060f127e5c0db01b219ea3dcc0a501121d1c3dc83b28497187412545598ab21cb2220c497019203a221cc4410b9610e27e4c28d04220cda7d6c3c906fe039c7d683988edb15b40dc83b90f9e1db26c0c3a9074a17fc6c045598eca06dc113809a888b0094055872c885b0fa422285df0ab210b41d344c58aee13141e24fc7814e009401b80c90e793f162e685dd087918be1f684730c6618bc2ef4fc38d2e159a7e0c7cf0ebd) (ReplayFast.packedGroup 6 0x361e15980931852035c6258c0f015e3e74657812307de361a7cec0af0222012c0638f9c9f3f303c0498c2901ae312c08882b30096031c031805f013a361c6578f9d892e366639e803b006a05f46cc8caa9b0f303c088809318522c8c59382b301b2303c013804b003a411427a8cab094e132401d8fcb22261cb47cf8d870f8a15a41dc42b3812630a41e382b319560b7465483d3195e048c157c4c709e1024e1578cab07c60b74654809307a60f446578cad088e362e65984e903023192274c12d01860ab2049c2af19560f8c6078109004e007400f8093098a3e7402f84e9035606b41428d8a89d3006400b8013003a2c8c59384e922320b0474a82a306193e760098d7d1f2b04b4632855d830232cc228910c8127007465780930355110602f80bb01862f5420e8cac8127024c2ae854f181e0abc65582dd1952125c0848037004e012c00c801305220a1422082b90eaa1f046fc839f013a10446be808f02562f540538c6481270abc65582dd19520f8c6078109006e03cc013804b018e00740d78291050a11043a787550eb21d946fc8f951b0e15a42bd8c911d2203dc0de84b1012636627cac013013a35f40958ea398ca02bc3f7c0a1195a16a62248bec855f303c00f82b3055e32bc2d4911e8f9302ac65645a98966042400e837f092e15f42208291035e153c1ce85790f7515f6259874f0af31f141d942af85660abc60783ef05ba32a42bc82c101e6005c009801d013a01ac097812d1d2231940e380a121f115e61bf82c1021200dc07980270096007439687c50af215f40e5830f1d2115f61f785691f3a0eda2bcc2c101e604bc74881cb0ad20ed2159c3c905ba32a2157cc0f02120acc65782dd19520abc1334575815e0284656855f88962fb2157c37f018e129c15744e987de00dc02580c7025e0ab488c809d094e3a8a170c0f71f820eda16ec01f1f350ace00e801f223e3e9c3ad875102120b74220854f052206ba157c0f70eba1f241d9404b8096326c0f28cb503ba32240eb8c9103a200745918b27055e0acc2bc81cb05c2329a16ec49706fe3e9c83e839c855f0abc0258c9b03ba322400e81d103550b6e09680ba855f012c64d81dd1912075c64881d1050a34aa155c5750392185c2d440d589d23e543f7404f8abe169a025c2db05ba30a40e8801f009e32ac8208291050a0aac06a8c0f055e0af47cd804a855f035460782ab20820a440278cab05b60b7461481d1003e1a5c171804b9952012c8908cae81ab0aac820828505b6074400e8b23164e035415790ed0cf632442bc81ca809712cc02584410e9e1f1488a42ab803a0b6c027857d03a232d40ec8c9103961ac4820828505ba19b40ef8c890556038409c8367194d410616d83088afb074465a81d91922072c6d0857e8aef06145f640d38af6072a027c2db05ba30a40e8801d16462c9c8918caf224a034c6078f03061231941488285057a013c65a81d91922072c2be867b01be05e4625404f85ba30a4027804b003e3e6c654849708821d5c3f984e705ba30a400f8b23164e129c258911b196615dc228867b17da037c0c28c4a81a70b6c0e8801d16462c9c09380d3061a43b48208c90a24b0b6c18486650cc22c8c59382a30d2e32240e981df192237d465a512385b60744890c12f061d43c609790f0a22b013c1bf83b285b70b6c64481d32229447621a910117a90b8e1f483a885b70b0416e8c290096031c00f82e30d720b6c35d8c9103b232d488c8caf223632ac25980f70eb61d443de911d05220aac6078441223f3e6c654511d809e074400e81af0a9e157c654837f073a125c607812721e1446e1f183c485c70b8c65a81d9222b32441698ca685c744541715119825e445a88acb23164e0acc60782c1003e0a441518305090a037c7cd8c4b19524454657911787de13d288ac2dd1852012c06384410e9e1d6407b8fa7096232ac87ac1851b3332cc2288bec85c72c8c593828b05ba30a40e8801d035e157433d80df18960b8c09589f182f23192171c1d106210b760e88b23164e27c41718c9b05b20b7464881d903a632d48898c8885c727c488a8b23164e075c0ee81e51922322465a82e3223127c60e88d99193604844f8503d802e004c1f28e3e9b33033c607804b03a2031c00e801f03ae07740f28c91191232d40e5857b19563e6c6548d9900ce048c08f8caf18ca125c81e8fad095a104487a8cb29b33079465a81d1003a075c64881cb0af632ac00f81dd19122c8c59385791f9636647cd8ca906fe0a442b480cf181e013c02580c7222e32bc24b80e90e9e1f141db84a70205445e00f81dd1912079465a8f9b19520fbc88b84f4a23336647e5511783a2129c81e8c9b13e327c4186503d819e303c027804b03a2031c00e8b23164e075c0ee81e51922322465a81cb0af615e42b48cab1f960dfc6cc83b7052240f43e3511593e2326c0eb8c9105be329a4f8c9f1196a44540e88b23164e445c16c86b91922444c0e98c88a22f04840e8830ea1f343e45f649f183a207640f28c9119360b644f8511583a2007488a8cb503b2079464890a51935445614880cf181e013c025804703a2031c5918b27222a3f2c34b85a10b4e18941f683ef07d232b46578ca9092e03a43aa87cb08c9445606780d903a2198415c812105ba0c3a889c0db003a3f2c1518f9ea223072c64850f5822a)) (q (ReplayFast.packedGroup 6 0xab4059910c89e3157465544e984de1e1a264cf9b185102ce0598c6508a232cc0c08c2901ae05ba1dac2a318ca0ed465683eb099230a4091910f055913261518c65076a12fe65684418302442c2af8cb2876b03e40498cb5181e009c02582a318ca02bc1e7803b018e37e43aa80e505220ed4614872d0eca05e40c0910b189632cc5f68ca7027211041b383690582089c1248c910ada06f2220c70f1b5231f21dac2a318ca035c625817d19660b6e2618266854703e40498cb5181e012c00b8013025a0c3465683d9054630a401b82db19560ed405d806b17aa027405a844517da1d3404a8185044e312c653809d025a009c063813921d20b041b143b5818e0f9c654844101562f5406983b488830f64013804b018e3ea439e8747093632c40b1814d17aa312c0379104876b058c7d6849b19610b6e1518c29025a005c00983e100d602d45f682db031632ca16dc3e1025a12fc27842a3825a0a8c8218caa8547035c6258093196a0c34656812d01f2303c013804b002e004c00f82a319520f9c05d806b17aa02740378fa90e8e022420883a4854700ec06b8c4b07b2009c02582a317aa01bc0558e4d22090a8e06b8c4b01a6434c7e040f9812632d4607801d020e01340888109022a044c6328c29195e326c06b80db189603e45ea806f05b632a48218cab06fe0a8c656830d87d613a216dc01f16462c9c1f38f971f960ea427a869701fa0c32151cb23164e107488287470f7e0e6c2a78551191206bc15184c904cd03e660781091852044c64d8115195e0444632804d020e024c65a8017003a02ec1f083e707d632ac6548cad06fe034c07c87c70f7a0e6424d8fc081f30dfc86d83b5192215a485240d388363f02049cc0f002e03e40498111022a319416d8cae812703e40498c89181e005c00980d3195e0fbc16d8c65088201ac059910c8883005c16d8c6507de012c063801d024604bc6148c9b052e03943a787550eca1d8c65384410af60b040e38249221915ee06380e50e9e1d6407b84a704cd11066488e911c05034e07c80d3181e012c0638013003e0aac073874f0eaa1d943e0857b0f7210442208ca907a643047df839f073232ac2a7800f07c635f46fa85a7192215a40dd8ea31b17047c0958e908f7303e460780d3003e0aac2bd8019011d18ce31985aa8afb0524070457b8096031c04e80bf21ba32b2220c0c7003e0aac07387570fe6034c0258017085e32b486e83d7014a02740578bed09ce23e4632811f185212c42598cb308a232aa155c497092a32a465883e921cd03e660780d317aa15f41558441195e04543dc80c701ce1d54025801f0af603e486e90c1195a32a42ad90ec81f30ab465780a70156027c6328cad01f22fb23dcc04b018e0f1c1f687c90e7915ee063811501ce1d54069804b003e027486e90c1195a32a42ad85ab08e20e9a220c0d30096031c00b8013003e0fbc7c28ca9088230a4084857b00d613d404e873d07920f446558cad097e362a2bdc109009604b47ca8c6519560f247e3444187de034c02580c7002e004c091806b013a110439e83c9208a32aa220c0d7189601bc00983ef002e048c035804d0222044c6328c9b09d2110405a9119195a2fb425384c719560dfc3dc42ab981e2c8c59382ab021204540898c29195e326c2bd8fca85572f542be8c0f018e005c00980e720fa027405380ab013e31946568bed07da13a40358caf01f3047c0958f8718520fb43a787590032007400f8b23164e3e9c07c8e9106fe026c1558245085a32a283ecbd50afa031c60780d301263224025801f0e7a0f1c83e841121e20f4c88350f1981e024c6448bd50afa41f420880d3018e012c39e83c7003e32bc88383c7003e2c8c59383c907a232ac65684c509d23f2c632855d18510e5620883c70a9e0e541d38ca8a0fb034c063804b0e7a0f1c07387550ec61d2400b8013003e2c8c59380890012002c037806d18962fb406b80df01ba30a433d907d195e13146558fad079632a465680b900d604bc64d8297034a153c876c5ab08d20e9a83ec0c70096039c86e80f9195a3e1e2248caa8afb034c60780270096007c2be8caf022a125c24a8ca919620fa41d28411085632b405583d70e761f5422f40d3806e034c614457d81263224607801f07de15f4658849b19523e141d483a50a9e10441f780931912303c02580c716462c9c83e8c2902120b74096812f18ca326c0538f86a0fb048c7cfcfcb1f2f132427a457d87de3e5c61480d70246312c27a857d098631940be8cb29f2f04241f78027018e15f463280a71f2e0394148829721e2326a7cbc03707de012c00f87551bf213e47ca8cab07920f2c6548f9719593e6e0c08cb28afb04b427c42db87de0b6a159c497221210d465440f9879a15f2049cc0f012630a407c8c650566047c00f8f9b1952125c65782dd87de13e2159cc0f012630a47cf80d301f2319408f82b30096031c00b801305ba1cf4654809d00d635f41f68cab195a3eb4055904188362f547e0c16319613e7e5918b27022a044c6578c9b222615ee264911881a7007400f803b0072034c6558c9101fa0f8c2bd83c49b0f00ec39e40f9803e447c60780931852035c088818d0566012c0638019002e004c00e8f9f1b0e32b41f6806b024603e4657849701a61cf40538bd502e610c404740d3807600e465580d31921) (q (ReplayFast.packedGroup 6 0x2fb465683d7061a312c0688c0f004e1cec3a3910b01a63192036c06d05590c3604984b1196612cc65584510aed0b1e0098069003e125c24a9109058e32a2049c09318ca004c161c06500c20642156c09f011103e62ff856281bb0dfc87e40d3829a32c40a48bd5083e01b40444093806e03cc00980610096031c00f810b02f2312c06f80dd01a2303c0138441195a02bc00b8df90e5a1d743e280f70302442c6598ca717da3adc124845119223a4465581f901260ee205dc193036d024e2b68cb48027024c06880cf189630a400989f081670f840354017878e0f641e58cb519562c8c59383d107ae32a40598cae8027024c0928013002e0ab2059cf85098a19ea00bc0d11896033c61480b50aed004e0098cad012600741e38017195e0fbc1f083e7196a32ac654837f01da057c0ad910319622f543a3841f0f7e13c41cd40178126033c61480d11896005c655818721e9005e04980cf1852043c1e38013195a031c00e84b3016632a41f48cb5002e1f143ac80f7058215ec1dc40b3819e30a425983c706fe15e400bc7432205004e0498125019e30a400b8013061a030c81e8caf00d632a408783c707da0f7c65a8cab09660dfc05d87bb0166124c0af8cb08177024c0678c29018e00743e28759076e03dc160857a8167024c00e839d0a9e154464480ed035d024e02580c7002e004c6078093196a03e40598caf07b602ec06982c3023e113c65680c3207a01ac65483df092e361c655444f81760b0c08f80b3195e303c22784971952166c01d803519562fb41ee80b50559166e60780c7017602cc65780f9012632d41ed804b01a6009c6fc875501ca0a4400e81ab19120a5c64d82bf194d113e05d82c3023e034c0498cb5016632bc1ed80f9181e012c063801700261cf4073803b006a000c002875519562fb43a487c1016a01ac1ee8ca9220a41041cc42c381a602ec06b8c4b012632d40598caf07b603e46078c65058632b42278f9d1951113e06b8c4b07b6012c0638d9901ae312c1ed80270096006400f8b23164e166c03183dd19563ea46b487d50c4a117c65b817d221610446538cb317da0eac387809b089e1c8431182470bfa177a2cdc4951962035c62583db003e4424159841117aa12fe03780890e961f6422f42c38176035c0b78c0f01a6024c65a80b3195e0f6c07c804b018e1e1c65484970e7a00ec01a85a91955034e05d80b3195e303c00f80d3092e12546548cb10586319405780a7195a2f541f282b28587047c81e81630585034e0698cab013a02ec0498cb5016632bc1ed80f9181e031c00b8013097e01ac090811f1936319436180af014203546568bed095a112c65944bf813a019c25f8cad015e0ed225fc06701a632ac0498cb5016632bc1ed80f9181e031c1f28ca906fe43443e283b3016632bc0698cab013a12b4659844b17da10ae05083b583223192069c0b3195e303c00f80d3060f125c24a8ca919620f741c082b308560b0e3e48bd481a703e460780c701ce027405d8093196a02cc65783db01f2005c00987570fe6034c65483dd00d6048464d86c309d9034e05d80d71896024c65a80b3195e0f6c60780d318ca3e743f740d38eae1fcc3aa87c10f9602ec04e8093196a02cc65783db01f2047c15683df195a02ac5ea8e4f01a60e7c2c8845c8177024c65a80b3195e0f6c07c8c0f0096031c6148037017632a424b873d058612c42598cb3054632aa161c0e70eae1fcc1ed84e6817730a401b8093196a02cc65783db01f2303c013804b060e02ec63282c3076a12fa161c3db0f720c1c01b859b05851ee61838037004e012c06383e5195a02bc3968df90eb21d5407b80e505e60a444e58c9a8b37125465883db004e012c00f9109056610442158bd5195a029c2228fa91bf21f143a387d50fe2022423384eb0016163c1db42c3892a32c41ed8307006e009c02580c7003e32ac1ee8381056610ac5ea8cad014e0b0c2228df919361d643aa80f701ca0b042afc29106110c1e01b80270096031c00f84b1096632cc65583dd0546111c39d873d195a1f5488481c78822117a05dc093196a02cc65783db01f2303c0638017038e32ac1ee830717aa058c05d8cb10256125424ccc9b0d860352183c1c719560f746148037012632d40598caf07b603e460780270096031c00f82c3193604ac156809d016a1cdc39e8bed0e8a157a161ccab07ba0f6c013804b018e007c5928b210d86035424c848f22120ea42a782c3092a32b4163c42b19610b0e01b80ab088a1ce43ac881901ee16642cd82c3058a0b1c3028812838f30a401b8093196a02cc65783db01f2303c02580c7003e071c7d3875b0eb21d4407384951962058c5ea8445195a0f942159108838f071c1838bd48f0f007c1f2857d885e0e92183c01d012632d4160857b016632bc1ed80f9181e031c2be8e911b160c1c14880e50f721d3a2bec2c101260ebc00e8da1039615fc337866d0af9071e00e8093196a0b042bd8c29016632bc07c8c0f0f0e071c6d4809f21f136a601b83db004e012c39687b98f8a0ee23c3c2c1185200dc0498cb5016632bc1ed80f9181e009c02580c71d22362c81e8307195a0a440558e9e8af715a42b691108abf4424036855d88220222278c54f0aa206bc64443b5815e3672151c44708a232b40528bec81670a8c63283b519560f842788c290246) (ReplayFast.packedGroup 6 0x1b1a3ddc6851ced1ee638d8d6a8f0f0454824476d9fe620ea3b1c52705591d7620185250a251d5e1c0857e8e9317cc2fa85ef1386261c4dd87490e3627044e2869d0a520ab419d835706aa24344b082710e511d262f789bb0be6270c2fa89870e8714a476047298b5a16d47bc47218d7216122d4c6191f7613442c2459b89820714704459983ea38d22c1c8350f2a0b2a2bec2d31b2d03e61d280f90751013e1f4804e8af712b42bd904d09cd15ee25683b28af31adc2c14577806e043c39d457583563ca40d645658c4611522a7c1f51e6a0c3a1ccc11b0e75001601587bf0e7600141cc44f1816e3ada217c0bf085d13ae03f807d0bbd13161418022897f18541ff85fb0bbd108e2f883f70a3e108a25dc11f1c7d126636e8eea889f0cfc7fa44418a5210a2216c13d02723702120c5fb07fe3a1412083b9816e01ea1dac5211ddd0e9e12c8628861b18241184307896e061c25d42c78a86181440d42b391e225542608a0e855f1bd434a8920855b17f482a42ab9b261a542e686f885470a1c75341bd890214e428741a58bf607dc31e88f9086d036e1bf90f2812704247d040719b22431c33d404d89a20402025c12105aa03fa00bcdf90fe213aa009c01300d2019403884a7061a024c61480cf181e035c625801300d2007c00b804b058e442424a8cad082232c41598bd5015612fa00bc3cd002e32aa025c071009a024c61480cf181e004c03280610096031c06d8cab007612b4659873d0aea0ed206dc0db002601340498c29019e303c02580c701ce1cf43ab80390fe6324427681eb03da326c3618cb481b7004c034801f00e2129c1e28569009a024c61480cf181e0194030804b018e006406d8cad014a2fb4081809b058206fc073822719221d3c3b281bc81b711245f6809318520a8c65980d70312312a038c04d012630a40678c0f0026031c0388cab002e036c65a81f303f206946448c9b195e0a5c825801301b632d40f68c91007201c465581a5195e005c02680931852033c607802701ae312c034804b003e0c1c15591090e6e2f5420881fb8e8a440206dc0711956005c02680931852033c607802701ae312c00980690096031c00f80db195e07ec65482ad03e2079c64d8c910d8600e406a83072212125439b841119621d1488e42ad83f632a406d8caf00e232ac00b804d012630a40678c0f004e035c625801300d2012c00f8c89055a0c1c8848495082232c421a8bd522021d1c3a9873b219e00e464d81eb19210ab606d8caf00e232ac00b804d012630a40678c0f018e41220fdc1fb012630a406d8caf019e303c24b80711956005c0268013018e07c424c41fb812630a406d8caf019e303c24b8013191207ec0f58c9b056a1b0c14b891083f7161c00981fb055a01c465580931852134465980d71896004c030817d1ae23192156c0db195e024c61480cf181e125c1c6858700e232ac0098069003e0abc156866113661b0c64d81f1191215941cac55113590abe06d8caf012630a40678c0f002607ac0f38c9b19120ad4123c6c3052e245a06dc071034a32aa00bc0931852004c0328069002e32d41ed82af195d005e00f80931852036c06c8017195a012402680cf181e035c625801300c2031c00c81ed03e607e46488c8919360a5c0d28caf058e03a43aa87490ec643141ca910107a62f542178ca8834b024c8228c2880e3024c614801300ca01a400f8b23164e01c41e683c9079e32bc6548cb51f0a3e7a038c0931852033c607801300e232440f58c9b03ce322414b804d01ae312c034804b003e433c3a787550f8a1d8c1d9800f06fe0e9c0d24071809a024c61480cf181e004c03280610096031c00c807117da026c11384411936091c2168c8903e632d42b683b90f8e1f343e287510ed61fb407281bd05ea0b0408184c309d632ba216c07117da004c123844b195a110464d804d012630a40678c0f00d2031c00f829701ca1d3c3aa87c50ec6037486283a79952153c1d442478882326c02680931852033c60780d71896004c22781f31912433c009844f03e632240498c29019e303c2208c9b052e01c45f680610032026c31183af00d2007c5918b270e9e1d543e28763076643141bf854f1952329c1d3824707fe10b4229444f8882326c0388bed0026018400c809b044e06cc02680931852033c607804b018e007465a81fb0ada0ee43e387cd0ea21dac40c81bd01ca0a4417a85990a9e06c2220c07117da006400980610136089c02581f103f2322465a81930ed910ae0be8c4a80e3024c614803b009a033c607802700260194030804b00e2003c1d987c508561cb2038c03b009a024c61480cf181e009c06b8c4b0026012c03883b9076615b41bf8cb5195207cc0fc8c89193611046fc8755219d110600980610032029404f8cad17aa10be217808e80e3024c61480d7189601c401d804d019e303c013801300d2012c063801f0f8e1f14394872d06fe029404f8ca9195a15f45ea404d812630a40678c0f01ae312c009806500c201a40258019009a04540898caf193607ac82181f103f232446558c89196a064c27a84a7098632cc069818917d9034e04d82270ed9024e009806500d2024c25380d3021e0c32069c093002601a4253806501a60c3627a8cae855b43841e240df81be3e8a069c093006e012c25984b1195632cc1518451088e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b242478316a1f31a8c19e827105f61b543d887af201e351c2df8daca01f1a0c8074c9f8a36327a610c51b07ee3082878c609188d3f7612d844e9f130cfc10087c89d77176406f85df041e05126e5c683072e372c7ee8d869a3f18841b08d1e9b630234045809a8f9311e409b851b07ee1f246994d7f8812144a590c5e9164232bc185881b0d861ebc1ba4ca183661602215c42b19660de40c48f890f652ce620a862a966b3f0c65085628b8b0fdc28d8b39166a17126bdc38519430fa41d24c7b9a8e3bca635c60904b2311e1cb88028c9715043254c378bf635fa55cc6d315723aea212c42504360dd24c0c6a3130130ce5a28f0a9857019402f8260817b02f40474c23856a0ae40f78697035930866d88c9e97f731ac623818718412fd60fa826097cf2f9c612818b18f52fc606b804a97cb2fd40bf8c3297c30dbc5f28c3d03062f825f2c18102fe2fea409c81318ea308c0c58be497bf06cc7354813902630dc0c18bde97c7012c87a8eb717c52f765f88bdd009603fc650805f03063adc5f54bdda1e22f7487a8eb697e30dbc6598181030630a45f680ff00be3ada5f1cd7b1842062c5f14bdd97e206040c18bdc8ae306d42b84bef97de05fc61550f580c2017c18750f38b1e18a2874d0e918c52fc66508bf1009605fc61750f199420604613433586be083419a50ed8a22144c33c85dd066d10ae2158cb2a1d331240be8ca09a9f161c34b8d4ea1cf19b428b48f586be23d2872c79505993ff634683971ffa327e23c8c9e9fc7178c7f14c9f87ee1412606cc9f193a125460648038bc616444018d86a1a7146c8694803900618a27fecffd0aad438602580ff01de0ae286ec1f5061d434e34685e30b2211e41cb83f721a6154a86dc281075639241d680210932019c03481ad1b2a0ada86bc3750f6e212a869cffd0a0943463048628a19f11e428d83f7166a412a6a7c5ff0ac2353c2b150c1834e008a59cc51b07ee201c59a8db085470d6c15147338f0217a430481ff103e0c345698183167117160c485c50e6608c2857c17b02fa08c459c8f30956b1b4c55a904aa14b400c82283a4a1070e0c1d24ee99dd20cca608ccbb1822125465c507d8d42138436450558b0e06742b1504f82f22b5a1e0c0430782008a826c1eb0391412e6d88504a093163c40d4f5b8bc6162480988031eb510e622d84388fcb1f944134ebf8ba6175c2ee8ebe84970714125504783ee09aa787c6b91e1d3e6e7cd850e9d1f2d7c5ad878480ff01fc03a843c9c4f031413543278cf20c9c28a42658066083436e85df07060e94713804104ca3a3a822d00300d20fa40d58562a00f401c2e98d1e9d7b138466f45718d3e18142c785711d7a1b1a821c5e90449402e6e3900b0f7d4106420903d8da611e441a50198b66141280bd00b0d89403612880b704d5353e0d38d4ea007159c81c81aa93671a7435389b290a714d44294ff58a661c0240dcdc71036209a7f4c1f907c616aa3ccc2cb045a1e043cc4fe58cc23f927f0c1c50d7210cc173858705e21b1a7efc20d1b253f5612c8f7a9f8f259c081811d05713f063438fbb2016372a7dfc273026e11ec6b18f0c9f7716441d34fa38d5234b46b08db70b7636b27d0ce0710a2358469686870bd63b2418e86570b7636da324c2f90f7e0dd42c382530c913e7e2f586870aa9372e2c887be850b19e41428dcb0a2d396634e867f0f5e1eb43978d2d1cb21b8a1d3c609074d3e76243840d0a1d1efe35187be80bb00c402e802f00b60c3c15a438780420e1c4d64f9b8cea177a7a6cf4d0dc53e5e7bd869d06da3e562c88839907241427c3cfc903593e162fc88210cc21bca7bdc6070bc641442c88fd49ef30cf40d18ea321061eea39ac33d0bc63d1c39a8ea29c97181c1a4825b1c953a361a4825503fe3a327b8cf610ba61fba7a6ce171b59386e0da8e1b1cff162c73f4f47834608048044f3586821b8c4288d610d5236b42dd8eea9e5b14cc09b87030e0216ec2dc86551ac91e0e371878310213ca66a287831ea93c5634785911d393a961fb851f1d493bbe80686289dd73b2c6db4eb19fa2385c7ab4ea384e20d0c7f54e9f8b2242ba74ec2f50d461b1a6d1c6dd1e59237636e88dc922f15246d149118da2245a2ecc5d91221035608a80d49d330f24872426580ae099273bc69d1e29393e3478fe08bb704642ed47058da21c1271fc6dd1d3138d60218e9c93e31aa44f8476d867a1db21dac68907690e9e2f283a68dff0cfc37f4e0989c2435a2e0d04f12d90c5e2e083169c07142480c4ddf8b6e3dea4b1c6af12c51ea629987a89bb711e46ed4dbb8c1236ea695c1e71a5526b630c89ac9b53181c6ef45a98d6616a225dc03f0975368608990ce9b330f5486d4d978a8e3d32277c52d09dd34c628e8d309b231a7c758404f83e6013a220c35708810aae1a982aa9b1704b487742d7823a0b5a6c4c6b31e8d0e8620083a09b0f178c7ef4d698bee400a69cc6b91ee1025604f8094996b07bc0d649678242259a419c1e9106520863098820908b1ad44224cab83ce3fa2648c3dd208d2fde1f3906a964f1ac47dd4b25806236224f8d0171b5926b63588ec4922f150c69c8dd89223037c03f814490330cf412c876c902705fc0c08bf68fe70d2c12c8e7d04111fbe1ae9006898b0a1426247498e9217a44df47c98f4e1cc428247bf85f2) (ReplayFast.packedGroup 6 0x1a0c40689f7129e280423c91838d460be41cb86bd0d9120368bf83fb88f220344a586a304b60be434186c91082212c6e683fa901b1a0c1cb880d222524d636686c90b221a8c49a518199a631440be818918de2fcc05a807aa2ff27cc6e58948a1130bec844459788f2096430490e51052209c4188dcd1cce1edc2cb8c9ea1cb179c3148e3d8b0e3d7213ac7b10ff2327c403852d1a3e09d446a4c7592da25d44b89113100a1fd4403852d1a3e31ac46a4ad795ae31d441a818721c9195634187df10021b3436485870caa38f42b04f378d463cda8bec9751f6b24cc6e589709d67272c7594be592ba146c4b645d98bb2037c0a2807d1f69204e17c88130e1e2f94638508f84b21824847517b8a3645e64f989491b9627da747c26f1d1d45de8ab914b0dc945d62c38c06a2e7215c3ef849ca04f1b6c0a0820d204d45c60a0820d1d5545be400907c9fc717cc69f825503fe3f8c42c516d9ac23a8a7ffcdcf072e3ffa8b5c59d08653d462a18f509aaf17dc3228d570ac50dee2fb845b0c720dec2114d6790ba1edc42b880106ea359c363497f868225fa8b4c6730cea12fa8b3c6bb1c7d45960908e0aa2c70be43df83751acf161c12986448b630d0436782730d5e16c46b386e2a2c30a0c8a9c5d50cf50a16139868922a50a0e14182848d5711dc355515f8b7e196c18c49039cde3a8c481515388ee454a257c4af106d457628e8f489d570a04755515b8b0e373a1d3c19d01c60aea1bdc38d0ac109f642e87b710a21fd41cd8376845b1a242f286e110b21e0442b87df10a21fd442e87b704b2182440483a70c560dec8ae83d908f209f469a85c3046208b405281d908be1f5439d915f0b2d0dee1ec847904fa3d2428285c3046208b405281d922b6060c1bd915f8236044c24f515d807200d4119515b88f214142e1845f04621f5401a873aa2b30e6c1bc4769905a385c69f41bb82f60bf40448f8f04561d1c30687690375455e1a0915720ba16d486a515786821a2417c86a304e636b482e87a321aa20042d8848d0d9145561a086890a3a453e8a786e4a2a71abc6a851518dc621446b08e6ea29f36e4428514d833a08828a5c34120b945262c38432a28304c47794db99ac21fd41a08db8a25301040218584a2330964304913122323e3a879c60521e5361e6c38850a0bb21743db88511ac2215c3cb8fbb85f21a8c1398f0d22520dda795c6890682179437188511ac21fd46dcc51d1ad925fe3518db892fb0d2c360890990ae1b9247fc2fb05f223fa473c2fb20f91e1612a88e68d831a8c360473f8a3a1a242f886e110a221743fa83fb8f6e0fea360c26f201d165e12c860906f615160be817b09fe170c11843fb993e0654403439b993e05f4403427584b20652117c2cd059e09d401c905d037108168a08d3e819b215c1379122801f0bfc17e82fb0d12147423c85e50dc2215c3ef827d082221443fa885910121e043678fbb074e096430480cd0b0e165c2c786c30d8218ac282849d093e0e34065800f12fa3cac48440cd8c1211e428e85c30b7a0fec066400f8d62161c30c8581036618241178035014a081439c8545001e1cfc3c2427d804e00ac251422f8c321ac44bf8580832b05f41bd40cd85f61a242f286e110ae1f7c42c88090f0221443678fbb074e09642cb86c30d8218ac24e849f0f0a0e6c06687bd0f8209f43e9819508be029411751478b1e1a7c3634d6f850e0d746b79030a28b163c1d351438b1e371a8a0c85d0f6e0d347f647f385f61fca89fc17d06ed44f617d8374a27708046994e4d8c1208042f487a51ac21dd43c088090f5a08848218f8f0c5618a41ba837903ba027c03683d9022e3932355c5430d5544e62449137841e082c0114da785e2369a6b1c6d504e639bc3578d629ecb20d43ca8f64a26b09fc15b42c7858e209a3f5c7eb0f4d44ce15c80e3093d44c6103831ca25f14b46b2512d8bde154a895ce6f1de21efa894c17905991f2610387c8883317d43ba8419103d202e2fa833d0d06068c1cb87bb1016155a893d123224b1e8c73751238d061e34400900f053a1b2424a8b5a9e1f371483e4d2b9a560ad2757c4810cf5361e3fa8d611ad923ce28d88f2851700841d190028497383486183111d5e092c090820f04163c3c1458022980f1a0c60344398bd2396c3ba88091b0e0894316838d010610e2890c201067a08843c787baa02f405c6e3511f8f620dd288ec2fb1fe544660bd8378a22b37346a385050b860c7283ec68320f91e6e341879aa2270e5c6c35111867a1eea887c1c505cd3fa610780229f871ae40e282ea9b4f067415d4c6988663fa42604c4d8c021102616cfc305760e34605c0e30945301e3508da6980b05546168495181630140bc8c06985b30b46348179189931260ae81511b3e318c6248179184d1de62f48555101e1f0c3bc882b044216ec3144fe38eea0892738c5e9034616447f185550cae39c20bbc4a30106038c0bb4ff3867e3fcc751510d86421e8c282910b8b7a20da884c5a321b9441e09b91038642327a87cc5870f7d208e30487811012208c87c8dc68d571aac41b508f8bc616448478f14a1fb1e04404822d0c5243e60d98f188f37150c34f903c8f171c3c0c18cb286431b543fc87ff106e38742df8320862f0cf413882fb0d061a8c87c837702f20b343ca879b1a8e1e2c4258dad053a)) (q (ReplayFast.packedGroup 6 0x1054387853d04ce32e23f0c829104e20c46a38e670f6e446220ac3f308b61054209845708a60ef41c08bd68cab18247ee89490d6a080419f86d50b2e27d430c88230f4a1ecc8af8f31223117167c480708b2f150c30290488ad3444c2c88e5b108e301c4ed90ff06c231aa25ec2fb103110ae29e8d1e87f712f4133438584e61a8c09b847922050b3e23c868304e61a8c8834195826e327a038c38512ba0e145f2872512da065463a85fd0d26151c35a8975059e10ac87f896909c20fec17d807106ae241a215c19512ea096c2f386d30e4a0d84215826311aa1bbc0ff86090b8a433a038c5470d6a1b6417882fb1b36241c13f8d2105720adc17380ef0352069c0388d1f164e0722215c725055a17f4349819512ea096c2f383f708f21b4c387836104c623540ff8609156a42bc2158349120e09fc2b484e112d2165c17886c30572206c0af8ad28b2f1a0c13a85970bb320048a389728ad309fc12d83f708f21b4c34183fb05e20ae4071815f093e1ccc3f043fb8caa09d2167c6d90bb106564ba825b12660fec4038c9f05f21a8c34181950a62061c3d889690f2e200430f86b3059e1efc8a381b30b0e16044b943fb85f21a0c3fc88010f7e451c83e858712e63d744b443858e4a0d541fd86b505461fbc46c835d03fa17342e985d70422084c80383850ad1203609682dc8ad3098c4cd825b0a7a099c4c984e1197113be12a86090c550e1629682871d0604e409883550546203434982ad1ebe14640a98ddb004623741c28d41207215840d981c90b0e15a42778ca91b762392654cc9f0ff61fe46e584e11951376e01980310acd372e471882313bd32a63418ddb0caa0e3417882b920052036131880d13ee28042fa851b1ffa13bc1558dd2901b20344f98c6b98d62392406c5e70da6434c474825b0c122ca461043fb8e4a0fec13247dd869239c2132c3550d062654443888b133624dc12d82f9101a265c34985fd055a14643ee84e113261acc5ee8309121609941a4826319352f762a3917e9093430459a47dd8d0620344cb82f90d4611e4364865510821fe43ee849d071a15842c3900b0b72182427f884911ad20362c88e732016242c30488d70af30d7c7ef43fb8d0615e41fd880d129227dc35182f917ba1ec4400907d228e1b1c4ed8e3d13e92f767f689f6901b1c942fe86930a8e0d54341880d129e22dc45a86a305f22f743c6880120fa1b1c4f085870d66158c0ce829b123e0a0424c81a71b4604f474a4bdd8f621fe4782880711d621262968de8901b1c941aa82ad0bfa1a4c40684e117ba0c24844826504c6096c64d42658a8e18841af828d143e400c8228264901b1c941aa82ad0a3217f4349880d06124224667865504ce1fe43598c9f100e04c42968fc9214a400c8228385070240aa406c72506aa0ab428c85fd0d260a044248bdd05e2129c77f826702a6096c47a8263195d0fee2bc917b22f21c941aa86830da611e41fd84e1101a253c50089e10d460be41cb8ca90612374c619891e99531acc45a88b706aa1a541408f3b1b460d7c09c813d04c623ac6e0825521b632a2406c4e10da61a0c8c28309211220344a58e7111f920365a28dcb1236096c360911e87f711e434183fb129e460c50045798e4a0d5440685470d2617f473484df09c2461c2bc88a51152276c1a486b322fe24628c3c547116e22d44f083490d66247c8bfc4990502120c6d18b35027a069c74a45798e4a17f434983550d062f7484491890d4615e44208dcd193e201c098852d1f924294801838507022f8c1a4891497c71acc2694579a28e1b1c2c385630ac20cc41c08349122a15e448e4bdd8e4a0d5415686930a8e2f7417c917e97bb1c941aa828100ba1b6443e894304b61acc46e867b1b461c3c1af8485029a054c1318eff17ba2f8a8bfc72506aa0a0415685fd0d261a8c8bf8eab1e7a23d4109870f04c6461c77f815f04b643a28c3d0f521860c3c781808f01de05ba8bfc28100ba151c3418131027204f40a98c9f1dfe356c3fc90c3034e200418791470d8e01542c380230ac20e1424c8d770d66277a734c72506aa203415685190bfa1a4c3418e6913ee253c1a484790d460be448f86c90caa21043fc87dd193e04c48bf4e698e4a0d5440682ad0a3217f434985470db21a0c8c3894904b60d2435182f912321b2414088410fba187c8c78f3d22fe1c24734518f915222942a3813902a63bfc6ad91092186069c1878407025e177c1978cb8a30f1c941aa82ad0a3217f4349868308f2461c84491890caa1a8c3fc86c9193e210409887dd1f9212741c69002a30f0fdc23c86d30e4a0d5415685190bfa1a4c341828110920bc417c836d1dfe038c0a9815f093e3cf447a87e10e1e098c39988d290930a041fb84790da6179c34186550ff2327c098833711ea07f48bf87e10fc6212436486530d46207c30488d2a2ff0a0419b82130d06127c24e80e3071a3bfc81c90f51e06023c0b7480d8e4a0d548bd880d09c245fc4fb88b7140222d44f085f506920e5c359891f0d2a0a046d18131193e3ff43fd821f0fa223ca8bfd18d22fe4616140805d0d2a461c17c9185129546368c48dcb23170d2448d5189869223f28c3c6830d2a0a0402e9185129622bc4ee86b311ba368c386835f026223a464f85710ff6208c4ff51859b96434c43e894302621acc6d1480da2f6) (q (ReplayFast.packedGroup 6 0x73e4a982f91186230414083510d9a23bc12a81cf140a17dc2b4826713ca138466f8cc315a743d45fa45698d2e0d443598bdc839f0d4414086cd11de07fc4a9899f08f21a0c1cb86bd09be13844f2856902623aac7e485dd042623044618e9512a623bc29e90ff122e2f8c0e78a0d070206d464b46bd8d061af479b4ab588d20ffc21d45c59bee41f407985c48ad317b42a086d3193e30843fd860d1cb615a450643c1826e0f0249acf5d141923fe3708ee50be2265a442c97912661b9475a8f368f3325744b88655072e45ca3b6c541140919564bc8ee512e1176623c8dcd0e5e327c2828efb133d17161788d208b530be42d48f368b5f3cdc41188468b53212c3db83768af30d4c2bc43c18daa1a8c139910d1e19092e1258f0c85170f04762424b9de23cda0d5cfb512b901c639280710c0214a4220824b06221a4c14582ad06760d542d486b50a8e1b644fb891f12ea0bec21588eb0c420d840d58bd68b5323fc18489f7123e253c4ba86d30d4609bc893459fa2461e8a215c2550ed90c4618886010882247c500842b1ef225d2215c91f0692374c1aa87ef0546084447582630362095464443118c021104144c8ff0d0627dc48f8a01129e1b4c23c85410d4609bc3c9888909c220fc4f087bf1b221acc2c38a090c3216040d985828357430c0d580550621092e39286010a5211042d78693055a0d542e282fb0f3210aa0d5cddb2186272c12583110ac6048419881ab05120bba215c7250c0214a422085af0d260ab41aa85c505f60cec44286b50b3e137c270896908561c94156835504b61a4c13188d50b52312460645a98676430c6c2825b0d060dd460887b30f621c3441185d88b3f096c44185c505f60cec4428ddb05161a0c32a8973126a0d8421981c50982167c12582e5075e03cc2d48e0912d124d630c85470db2098c49a8c9d1d8e13e402f812d0246318c613807b02fe2faa49ac6190d6a151c36c90c31d6624d22e2c41106762214341890712322ad41788ad309c2245421585c495a721d435a8ddb0516151c20886d90caa24742e28361086607142608d9b0b3e0b9417385a905123fa47e64ab59232241c208833b110a1ad42a386d9156a137c56985c50c420d845ebcebb026e314a2e2c25b10e621bc2e288d095a7096c19d90c31c1a361456988d106c23042569c25b10e621bc2e24ab584b60cec44286b50db21a0c32a891d0c322ad456988d106c2071426082e5075e03cc2d48e0912292b4e12d837510461eca55ac54721863acc7068935862236146618121025630140b880df81be237627581448f271e4c79b48858612422444288dd12923f744b648dd8f321b4c49986a304de096c891911e910b241c7ee88fc90070cfc18c477186aa0a8a2d7c7250c02110434185af13e60efc48c45af8b5e1c94300844107161dc448d87dd85f61e6612d8ff28ee31c942d7838b0d060efc21cc5910da6180422085290ee2347c21c8847180e14f448a44398b220cfc12d820108711dc62f185910a822344442820704b2182441488030ee20c2c1c683f3087e020c19f904287171804220852907161e644b8835506ba0a8c131825b0692329a3ccc683077f0bec3ee438b920e21d448d887106aa0a8c3f788d906ba164437c88d10bba084410981390cca096430482630046200c1c68cbd07160efc2d045af8e4a180422085af1fba422434188fd12960cf473845af8e4a18042208529099e25b44f9891912920d5484786f911ca199c36644cf8c02110429486830da611e426786bf06aa1be433086670d9a16ba35fc683120e25c44998f1504de150435190408b5f1afc2d788fd129639b446945af8f7e211c41f8809110a16bc44446bfa112161c2c8858f0d7e252c474891b13fe09bc12c86090c3216040d985830b7e1e62267d08911ba0d5437c86610cce1b3426748dd920e25c449989350a821e4e444883e8d9b0d7c75344cfa112133c3668847107e202444285af1112252c3c988d291131a8c7fc45af8a8216bc2cd88e8910b234448d87938bc6166a267c5870b22163c4a5891b13fe1a8c79b8619107e16043c98bde80e3133c038899a90631b5413986a31b8a3cda038c071061a1c92415cead180d206e13f80ef060a0ae240cc6190afd1de636a82730d463cdc5c28dc48ee716443f0859b84b24342277c19d01c60af2186c683132a13bc35a830d0d2617f440c8d1f06c2166c4cc87790ca9166e100825b0bd20cfc21984c10b0e0e042b3819d22424024485877304fe20042cd8c071325206646b8259110a222419f85c59c9a3d8a186c4ef132e0c3446b8d1f0b8a1de6270853d132517164cb85910d060cfc12d87790caa06740d18999121631a434a835722690c362f185910a821b54341820704b21824314882b1052209c3e188011a8e0c2c7338555180e20ec1f9830d033a264c48580910d2a0d5c13f82b70c3e14f422c82f10786451c4cc44ef9fba24da267c4cf09dd15a68ad8f5c89df01c47c489f6899f01c434185c51fba25242b489f3099e13844ed84ef08562392277c25b067e179c30487e10c52161c2c78f5d13e9133e3928fdd1292096c2f386d909de347c1b0865513ea133c26046558c0a163c34f9016899f17f43498547067e0e042b3819d224224641ab827f19d2133c13344ef84c6239412d833f0bce195430f87e109de) (ReplayFast.packedGroup 6 0xa1c818835d0a5a14f46208c49a0fa3c144714c4185e20bec1748919122a03cc27086a11bed30b646a8907169b095489e44278d0634fc0c78c0d185a184c1e0835f041a1a0c69f88571002422483e86130db2109c87f8942884f422418486831a7e21743db885710020d342fd9163169a310421385de98831b3c66b8b4b0a3a2464360894887831a0c69f885d0f6e21446b0885710020d341e0896c985b215c4008d1f0a7a239c76c8f330546309e0aa84cc91cf25a44738906981b1a0c69f88511ac20d3447bc2011a663a8c48c418f831e170c0c78525080606f438d89e509c223dc4bc88c3118217ec30986d90d060cfc602877d181a04c41258952981b1ad435084770bf6184c36c877d1a3e0d84098852d1de617143d145c38b863012605c4e119d1301629284cd0a7636c474248f782823cf4387875c90f305041ae8f3c8b8b20043f484e10b89170e8b886831a7e215c4008525080606f42fd86130db220942e1914b10f223da2e1c6830b8624ca47bc6831a7e21446b0834d0402452c18e887d02621df2412c53b1a3d1df620185251dda370c1d1c48709120dee89b85de831f1c6c0c789fb181a0e8a0c7c683031e146428e834d06f623943a9cfe3010613322e2c5c520f913362fd84691f490dee28e834d0d0634fc4288d6110ba1edc47b81cf12da080428e894906c2347c3418d3f10a235843be418f8d0613341bd88e5104a0d34428885d1ac21edc47b894904fe09541a681ff0be6209442c8775044206747f1808310ba1edc4288d6110ae1f7c2fd84111bc60dd40c782f108d20ffc55a843d071a1d4c4b6835106ba0ccc0a982b48ea744c418c81350cba022425187470ea63682266c1cf099a25b4412914b12920d8468f88511ac208043bec3410632197432b877c970f20043ef8683093e1b2417f80e48efb14b435a88570fd217ec30986830a7a11a44ed8d6709c217161788fd3097113363098825069a215c428885d100235843db84cd0781170e79b84e112d10f062fd868322760f0449944cd904a21446b087f510ae0d3468f86b506c214b469a85c3099a34cc87f8968899b20043f484e10d4217121bdc3a30c261a0c2668d3f10a21fd41bd86831a7e21446dc86831a7e21743db88570fbe21643ba8e5b0be60d3413f84790bf6235412a81ff1fc60dd4110808305e2067455a838d093a128c36180e3225a0aec34b8970899b0e8c23c8683099a1df48aa89328efb34fc42e87b7069a0be44bf8f0511a913363418d3f10ba1edc42b88010fbe21643ba85f3069a11e42fd861306a21334469825503fe3f8c110808306ea067455a82f1071a302c15a44cd8bf61a0c1e0c46922c50e8e38d83a312a60f0468f81cf0a5a25e419f8201026e34cc7128f48878311e438d88ef170e09541e08979067e04dc7b191150f4e1df43d7873106f2140428281830b723e3a1e0c4790bf6184c341903106a214b446c813102ae3d243fc87df0a7a2ad44f2838d1e410e8e38d84790d060e8c0e78979067e0f021d1cc050e3623bc12a844f12f211e42fd871b07463cf487f815713ca2ad4270838d0d790e8e1ff846905021c6c46188c10bf6184c36c870f0e123a142298db1156a0e3464883a307ba1af42a386971b0213842664c0d8e36146428e8c0512a62e1c68f8361039e25e419f82010a5a11e42fd81371aca0fcc234853d087a099c4f284e119d2055462e4b878e3630144a986b50c261b645c3897911de0cfc0ff825508f204dc7b183fb0f4a365c3ba916908d20ffc7e28083011a022c112809b0b6644bc22b4c0588f21b4c38d86830d460be460281cf12f209cc737912b0f46161c3cb8f1d059628340d986b11cbd301638d88ef04aa113c4bc8b879186230430986d911ff08441fd44cd9c7e2792108c6970a8e0d442fd846907fe12fc21b843d0422084c1d1808d004604e40768fd71ae205ca1fdc5fb08d20ffc21b843d19220234045809b08a905de38d86d90d0614ac723817713f6265469f834d10b2215c428885d1cb61dd43ef88011ac21edc47b89490d6a09fc47f896d04020ac44728d1f06c233ac13f89950d060c645c3865d0cae3f844fa8bff13e617dc34b8d9707f6343427089db099a120c69082a516692ffe3418fff1b210ac6100834d0be21a0c12a8fe322623814110831906ea020c098818d033a19741788fff02ea05c44f982b117d717dc61648ff86a20d7467548f785f239bc782896d11ca073e14083510d9905de309871b0d06073c0bb8d3f10a21fd41bd873f1a3e14b44038db912b91cfe3418d3f10ba1edc42887f50e7e36e446a839b1c091cfe8aa895c86f740c41a8852d11b204c48ae41778e36073c23c868302ee0dec4bf85699f1224da1bdc68312ba24cc1a68d3f05f209f20bbc28106a21b3402e81770bee0dec43e834d0ad2099c4a184e119fd0dee14083510d9a1a0c17c837b11ee378469f437b85f21a5c2fb86130d0617c4370885910ae1f44400837b0f7e161c32282530e7d05de34188ff10ba1edc5eb85f102ee252c4748be3869a2f7e17c8f0497af24dc17c88f682ef21443fa88570fbe21643e88479193e0e5c098817711e523de46b82cf869a3c120e7c613133e073c1678f8912f10b3e818835105460d7446c88ef04aa32ec61584f10a7a23dc7118bff188205fc63f41cf933e254c0e782cf12f1)))) (q (q (ReplayFast.packedGroup 6 0x16be4fd860119790c4603e807114261d0c18843a980e21a0c1d485e51c5a16bc28e86e110ae20044c688e68b5f26344b643a993ee25d428e8f2706ba344a007c01f00fa1a0c626800f075225e45098953039e0be447786090ae2283430c86b1201616bc2c384e110320f0c4f243a9801e007c03e807110560ea44a38351039e098c12d834d196d251e4b6851d0d8920ae00f807d00e225d41a88e2d04ce2784270834d1a05003e626801f00fa01c4325896d12f201f44ba884311aa182412c86b505821b6434185e50a3a003c3708dbf10ae161c2c8858f100225c44b9907d1b2e3b7440c84cb12d1192e1a88f708873138447143c193ee239425e8918803f192c1e0807d00e21b6430f8e2d087220ac30085290dee0cec00f482b905627ea21cc07d00e238b41ff861f0c960f0436a86d90d06210c35a8d190a5a251c30085290dee3b04378833b09d6198c3eb8479026e177c35088ff03fa1e8c6b285bd106e09c448f84391235251e34189fb08f2337a3f7c923142612f4477464b878201f4038834108822144631884318d5110634186e521aa14742f289f68783313403e80710d060ea413383c108ee13842208a13177a20c44a9884311de0964274c263198d110627080710882210c631444184c6331c12d915513ed0f064f089db1e5627921d4c07d00e238b20c7c3410d0631fc69f407d8fde1104309818f09d225f41338403078217ec36c86830a4a251c72b86f71d821984331866506aa25c461b8eed120e25a40d1807d02aa11dc270843d087e11bc1d48021042a06c4580864a928f149446088c312f205046928dc3186d1fbe220818f09d20f043f388c1118625e43f5c3511bf91f9e34a8e568883110427485250c26063c4be826707821f9c2708c050612422467147e793ca3b043eb444189d21b54309818f12fa099c1e085fb0d0611044f2847709c21a84602895305f209cc07a82cd0f2a20d45c28b5512ce2a823ebc9151ef227722b5c5871cbd13a63f5856b0782063c2fd8613197a1f5c3f384e90a521bdc760835512e2241c46a8c9d1cd913a623c86d304ce1a0c491897913ca0bec42284e10d4214c4184895316aa13a478847e78fae11e436983c1031e17ec34188430c9619843588e33124625e44f28953141a09bc3f7879b0fcd1f5e1e0818f0bf6184c341844112f2279442284e10d4214c44a982f91e221f5c41f8c9d0d951fae2b583c1031e17ec3098683183211e43f5894719be14a42348e8117be07dc3204cdf826e1b5449189e511de09c419e8f690d4214c410387a3221635924a3c3c1031e17ec36c8843105614a437886610cc620847408237097d20ae84483090daa099c341892313ca251c4a9833d09c22d547df47eb831e0f0460c81370ad617ec309844113ca138435085310fd611a474086410b0e07dc5ef851910563d223f5c5310bf6110442189531e220cfc3f5913a983317ec4fd84411831192e2fd8dd1108625e448389330a521a8c37b8ec10676192c4b84cbd93f625b465dc52906aa1bda60cc9fb0a523b04275c9191ef227ca00fd08906122d8c5b283130d06335465d8479026e315c0ac815109d6339460c81450936125400f8cdd1062338c4a983e71d820ea265dd0890daa24644a4831784e21b0418b87a3063523fe8988f6911a1170e4b38c448783184c0c783c112fa099c36c852511fe170c602830921122d946718c3709c2226c44e8969184f05046924c05908630124bec5391bdd23fe1e08403031e1a0c29281bd0b8623fc4219089191234fa47fcc050781170e2e183c08d8b1b7c341896909c20d3444243c18d9e063c341856b04ce309c36283c1061242245b18ce309c2276c48a89430a3a25f21e0c18f0ad6309c362861311fe0f041a881cf069a32a613386830dca340c42e84e10f6e0c9a47fc6130db2146428e88a9114a25b40e788fe8d8b17ec30986831ec225b44b485311a62138435088410d8a32762348dfe984f15ac0c785fb0c261a0c1a08c63108611a474086410b0e07dc5ef85190dca215c42888011b72301c4ed4bdf899a0234130456b831e38b2213c2fb08ee1a8483e88f710810c9e4a18bdf11c5063e38d8683031e109c46088c312460bec2b58525080606f44f284770d4241f442088f712f205046fe83270eba3494387833891ef351c36a833d04e221868af88348ad7109c38d8c2711de23dc4bc818f12460bec1a481ff04aa15ac4f290d720f915ae38d83750f661e0487f853d1d0a32741ae8091141a254c43082310ad608aa613c71b084e23dc4bc89fb031e248c17d8d8913ca41f441f87d70fdd258e5aa87928fdf0834298896312a61fbc76c8f33184d327629e902e91ef063c38d842713f611e43098683124609c419e89fb0da60bec2fd88f70f463de47f98f51140a094c2348a0d0b3a191264bc2fb1eae41f44714c8990ae452c400907d128531fe82e894898d735846dc89191eae2392634c4790a3a25fa631c3410d06318c372851d22ae2522631c851229636e44a44427831e1c6c2fd86130d0634fc1a6885710a220046b084270a4a100c60281bd204e0d644738e6f1d4631741b088fc98bb099c7518ce909c22452213c18f0c26109c6068c4121121a0c69f885d0f6e215c400834d0bf611a48b1837504aa234a620c6b50d0634fc42e87b710ae20043f4834d185a) (ReplayFast.packedGroup 6 0x13c23486150a96151c2eb864105c63aac21b81570875097e007801d04ba0d4415186dd048a09fc38f86bb007e03ec12f82df06060b546c985d30bae013c176846f1c750b7e07d803f001e007412e82a30dba09fc38f86bb05ce0b7c30a800f048a1c7c23482ed8dba17ec320864705ba07dc1308063206e41ac2ef8e3f0cca1a5c64884d285bf130c268804f08d21854740845520ea07dc7ba425f81f603f401f835105461b742fd86bb05be0b6479e8d93051a3cec09e85d70cca1a5c011804f164a0ad40a9814f087e0e8464884f909a509764b6897912f6090e34e82418a663b8200ec00f0d06007450a89f714261a741a0851d0dca21446968dd91b6e282430783c3098223aa11dc3e709f108e6237847109f23a1c03541bd8bf606f432342358bf6190432381ed037b3dd474241a583d2098200ec3ff0626003c00e83690e3e2e3c5c8804f00ff185403f414599de05640d2407f97222e3c03ec2411d01013e2fd86bb08d218547408641077207dc22a84cb07760f0c6cb85a6803b0cfc30b800f048a17ec189827f0e3e1aec03e801d028a0c1411c807f03790076007871f00fa185c12285fb06260074027830500ff090c27c404f8c2e17ec13f807f046a08ec323864308de0b7403280fb01de04b47e18ba70b4e1a5c12e82b905760554027843e84bb05c41768acd179e061c556423b8c2e17ec35d825d04be08ec175803f01f601ac121c2dd08de190211ac6170d7608d4121864305d603ec16e42458bf600cc0168ab484730b5407e8b8f172223740d241bd89ae13543398675090a120c021837a834b34546778c5f02fa059464041458c2e17ec189800f0e3e01fc07cce81047e3a1203fc6bb171e01fc07c407d8c2e17ec13f84691d023c8c320825d04be05141828d7d0aca08fc11c807c828b1aec11a807d047e08ec700856480fb2e3c5c885de803b185c2fd800f0e3e00745df8bc10bbe344411b8e80803b003c38f84e30c2e17ec2348e811e46190412e825f003a0c140d28d7d007a159200ec31304fe007403e407f8d760ba45c880fd11b900762fd84691d02133403f8155029e051400e8c22833327f440a89f481f32e3c1738b9118be34542ef8189048a300203ec6170bf609fc35d84a708d23a04320843704ba097c11a83e920d6177c5668bcb026e432c4548a8b01de23e2007c4cf00fa0c4407c85c3033206f413390890612003c341871708ee13845ac8b5509d21f9e1aa81411aa51b1636c86211bd913a648387931265133e18880f90b8606641338b0104131b5484483090d0611dc27086a120fa2d544208831106a09c447e41bd84ce4224184872516ce2d8c67184e1122a250c10489e48333170c133831101f24224184807d0d06247c4a789e108ee13845ac896281f30c44362800f080601f42678523037a03e44218ec10c021bdc19d8e570cca1454098819904ce1c5c270825b09d1066613386830daa066423b84e10d4223fc5de87a3100220dc60382710b22246a07cc0f9001e100c03e83110d8a133c29181bd0c0220943f3870f06ba143c473866510961be43db833b18591f9e2918e288e2f25a444d889d0fcd066648a84bd11c503e63f7800f08060c44362807d099e148c0de87170626180436c8e290e1e1c3428785131f3a3e6c3328131027e1be40aa833b087e10f447f821507ca1e8c0cc80f9100245d23f7c825001d1c5e3ee8914899f1a0c3928843099e1c5c3f7814112bd1fbe48389790fe6235238bc7ef0682179486a885910ae214442e8781100235843db8c9722322342267c725108614e424081bd099e145c28c87ef068204c43728e1711fd1b16188807d123e0bec2e189e10d8a210483e46c580fa003c36288b7116a1c5c4ba87e786aa37f238bc07d0b86278435084770622247c34188f68d8b1ad439285708b871f9c00745af8d8a25e2188c07d189a1c9400783110b5e1c5c3f385251c52170c0a0917106a23bb43ae825b04c601747018cb7069a230a2e1c26712d224cc27082f901ea170c671498d82823cf23f3c4030a4a06f238bc311001e01f438b44cf908614e44be81bd099e3b74301851906ba25cc4bc88d50b1e09646df4717916a22dc3f58974899f1acc29c8716871713846814311801e0e2c3f38311080601f429281bd0b5e099c2678b0109c2263412d8cc6931b099c2d191090206388c4c6823f190a300c0bf8c4496033f744a1498d84ce336468882f909c2250a2d7c00f07161ad42b8459b890e3fc22b8c53b1a31133e133825b04c6332466384e1092a2794471833f182a17943f08cb7054e32942cd438b80fa31343924311801e100c03e86830a4a31340de87251426099c4f0847709c216c44a7884304c623ac12a8cc6803f14b476e400f80fa01c400f800f071626342d784790da64224184868306222d8c5808b85099e248c47789530ae21a8c13788890b06283441f81b30c321efc3588f18899f1d0c2674c05924626044a94b8586be3362580c9790e861afa4c6d089061201c434186cf16c6251c2f2898d08f214743708857100241f471689151302250a550c907130224ca4c6c6cf2112252448c82098d4609bc104834b201e215a4a3c6cf2112247c4a7834b0d82215c220482b8c0232ea1c5c07d00e2007c00783a910860c441c5897911de0d7412c8e10871701f42948ec10715)) (q (ReplayFast.packedGroup 6 0x1a0c21385350d3a1a0c380886510c62004397907d05f634fc49144278d3a24544f282fb069639641ba82531d0213321dfc71f04ce279c50d892509c20bec1a58d1119c6340c4b58d7105aa0c946428c4502f231820f3c07d001e1c7c00e83bf0d3a109c1ff853509c211dc1a882a30d3a0a1c13387011a3a219429f87e910020504292884f096e12e483e8c071dda3f242e983af01e60bc42c386650cda15fc17582b703ce0722213c89b113a27943f5824113b50efe007871f04ce232c46389e709c21fac4f3853f13fa14c468e407d801e1c7c00e826700fa01fc07c84e106b20bb468140f9922a09144b4407f8d06279c4bd8427124901f61df800f0e3e0074133868300fa0da468884e113ca25a447183410be6217a03ec01d077e01fc34e868300fa03e43ae8131099614d4266c9e106f62792265c69d0d0603ea07cc01d077e01f403f869d0d0614b407c813101f503e6007869d0e02218c397886510021fa4433880904fe1c7c00e82670d063bb423a866d01f603e416f84e1097241f407982f105d609240c28c0285bf34fc4f240f990021a7413f86830b8a3f844f089df0c0e450a03ec07f0a4a100c36d800f0e3e185c07c850f0cea01f207cc6170bf6100c36d869d001e1c7c341852d01f61c04234813110ca3c8c32088010efa161c603889c80ff003c38f853f04ba0b7c265807f01f20da2265c9f7142604dc29987a0877f003c38f801d04ce279c50d897b09c22f0468883690682003c00e89e7118e232c3418d3f0402215c42888011ac236e4603831d13fa161c0988433141e188c7be85ff0ef9007600e823b8a4a353207dc70110c6351c3978d3f1de625e200ec3bf003a1a7411d852901f60d5415682a30c021be4331800f0dee1c8c265808d05f61a0c2998ff510ca218c4008dcd0d92137c2668f49026235641a481cd19a1133634e82fb0d060d5415682a309963fd443288010d92219c72d8493099a133e1a48d26899b23a40d185ef0aad023629486010dae246c46885410bde34ec1f98469097e133421b808d19223afa265c8e5123227cc17d8170877f03ec00e800f189a249417d89250a520d5415682a3140e23c40b8c3491d1a09546bc40fb803a003c34180fb0c4a1c8c0b883310476241c2948ec1077e25c2217c69d0d063e543a189708663003c3128723048a31342948ec1053f246c12fc25b1ef505c600780fb0c4a1c8c00e8683047624942948ec1077e281a07dc23b02e210bc12f801d085e1a7448382fb0d0623543078db710ca200436484df0d8e161c4b684790da21aec00783690a52132c07d829f1eba25ca14fc69d0d92137c36385870c021aec6c8833112e20a7c17740fb8a5203ec6cf8e0b04aa3042265ccd71696125441b8c1704da367c174425f8d3a091448c88d10c1e097a241c1b31b5d10be007897b124a23c4121c2fb085505c611d8243062205c44ba43318da209b433c8f5109ae21942968e0e82e3241c00e86bb02e10a7e34983310ac505c630b82fb12da1a7430086d70d0614a47fa886510d61e3440087b70d8e161c21989731b2225c42a386930ac2158c1568ebb033a0cec14f837506ee038c129818d02e21914045842e848b1a74368824487d31e8c24143118d3a0fa418844858566197c41b8e1d0907219480844419bb21e6c43143e9826e3fd41ddcc7b10c50c4634e86d11232091617d8271067a091480782b38b7e377a122c33d05f61e8c3d888651ed20ddc0be89ec848708ec007897b13fa003c4928227058209c423c86d50d0604dc7b487a31ea20aca11dcc4d003908b66af8f48803b003c00e822d0486097411d8683048a248c50d82fb0d3a20e42c3858f1269091634185e506221a7430390511dd6218c1a5872f048a2462188c9250fe623c211dc2870e3e0d6c76c82a3143e08ea159ca0f07860aca11dc6251a26054460e825b092a126c65f8d111a12168c11d4243846e090c4fd8a1b0d3a181c3d442458a3a1b82116c00f045a0e8400e82df04ba091418843a19d12286a188c00f0d060c4434e837b8c0e08d2188c68313fa23c428e82590c1236fc2c3858f1eba283a116c01d001e0b7c12e86dd04fe007400786bb048a08b446088c3143623bc30390511faa219c50288090bfe1a5c71f8d8322862832116c00f08221a0c2f2822d069a1a743038eea85bf003c12189fb14361a74303825f867e1ea2121c625048509161a882a2845b27f4478851d0459090e1a0844110a234b46dc905113f90076007801d048508de1a0833d124500761ff8237050e003c12285fb003a1c7c35d825f08d2185474085fb0c8207dc130806300a640dc83582de85db0d341a4892285bf1b742fd85df0c82191c71f81f704c21a642ad903684bf0a1c36e835b1db208e4741842c846f0ffc00785fb0e3e104411b8369171e2e4423486151d0201f46858641077211740fb845518021f4c5ef84d10e8a310c036818517b6055c62f4237801e097400e871f1d020d6419f8b7d16fe12fc11b8cee803b003c00e8243942a27dc1218a128473185c6f6401d87fe007211ac5f3069a3baa0dec96d12f23b3c4bd404f87d241aa00ec00f003a09741a882450e3e097c0278235060a0c0c11c82df0c2a06f216fc2a304fe1aec7418d930ba60bb211ac27f0d760bac1748469001e1c7c30a8234809f0d4415186dd0bf6) (q (ReplayFast.packedGroup 6 0xac613f800f0a56391c39f899505622392108c00f0a56391c108897b0e3e286c1a08d048423003c2958e4704220cc4184908919a208de11b8907069625e2198c2ed06610dee4cf89fb0f9223ba198c00f1c8e14ac68287250c260dec19883a3188225e21d1c2fb08563034477437b801e391c295836119d50cc64918c0d120d0c8e0fa8f02847713844f24211831e06f619f8f6c831f003c2958e471a0a0236392801d82ee003e0de808d0fce06f404685230806180436b801d031e4224184832306760844368869d0476003c4418881120e09bc8918865102236dc29686030c1e3e6c2878f9d22722352007c21104761a74191833b037a00740c790890612003c34182731f46121441f8f37091a0d9c1d1421186460cec1084323837a023429184030c0200740c790890612003c34186f90cca143c29683230da21a7411d8e770e0221941b38b4b19ae123441b827315410c8e0de808d0a46354c098801d031e4224184800f0d062554213897b19a22d241bd848d049502361918349001e063c0de8323084e0cec341808d0e46247c6b58f97123502360de860106460cec29486f9031e003c00e842706621a7436b808d06d6198c1fd408d8c0214a437c86670cc60ab4753808c86630c8c1a4800f031e06f4191842704760cec300890712320cc413984410a52247c48e86f9055a198448d854109a1109e1a48924864706f41918355064606f400e818f21120c240078cd50e46332c36b836b168e0fee10684be874733643778cd686f7003c00e8955031e249413781bd21120c243418b4511121e4c3c4829d092a14a46684323837a00740c790890612003c34182110d3a08ec191824504de25b4188844112e61adc1bd8b63085e13444ba437b84de0dec34e86d10e461bbc26891230b6e21946db437b99aa2d1426887228647241c48c827308f2121211dc18f003a23f41228932842306f400e818f21120c24007892512f6255413886d50d4614a489341bd831e0bb411d8211037a00740c783092112003c38f83a10d06335466c83251dda1204213423b842206f400e818f06124224007871f07423f3c4f34211831e0bb400e818f21120c24007871f19aa06f411d869d16d22d943418cd9064608440de801d031e4224184800f0e3e335466c832304762da45b284bf06f6248c7258a1286f700740c783092112003c38f8b630d0608144a34211897e084211dc01d031e0c24844800f0e3e2d8c5b38683124a255450d89fd0d4609bc1a5851d08f220dc48441bd803a063c1849089001e1c7c1d08683037a08ec1bd43a1894e13841338ce286f7003c00e818f0d0624944bd895514360cf48bb41bd801e1c7c0c7801d0d0606f41bd893312f6241c4bc896d0a3a0d2c2ad437b831e0dec122848312460e8c48c437b803a003c4aa8a1b074627f2108c95306f6253a0c7c18f06a200740c78211001e09de14081411dd10846626800f003a063c13b85c105020d4402e85bf05f215ac34e8683069a230c7748211027a04e45098f971072353c50242118bf6230c23c828106a2017436e8ee9074204c409e81391fea37044318dcd0a02141c28c83f30422185411c83fa8b830d344fd42778b8216fc17c818f06a2003c38f8cd519de0a04148801d1dd2170c09c9109009632dc61f825b006e284c45982768b872df436e8ee9065e12fa2e0c00f0e3e16fc17c856b0d0627ec72c8375040a094c74089f68b7f00744a4801d0ad61a74626824112a515ae0c7800f1196231c3f5800f13fa003c00e8955118a23240c7828105220d44626871f14360d3413bc51d08f21b4c17c86a30d062dec68286e510ae217440088370f6e3cdc3df827706ea0ddc27284e303c602b46fc875501ca3ba40a98c1a8acb1854234864489a311e417c869d0da21a0c81e8583108206cc2b587be890b1b442424483803a13444a4418f803a003c626871f031e129c27082671db5063e6268483003a1a0c0c7823b8aca08ec4b445658d3a08ec4a189e504e60d043948f348ab70be472c86e506ea21441298d2d1d0236a44ba44d18d3a0074341895306823b8428e852d0dca21446968dd920a22534817894e831f003c626871f09061a7400e868306ce09745c6818f09a209cc2abd03d10c63fd2268cc6312a5063e626801d031e27ea241c00f12f6003c00e89550d06313450d834122ed0e8e3418c6886231a7447385c11da1073636a8d4710c106f60e680f90d3a06f41228923123214bc77041cd8e3e099c34189e7124a25ec23b84e10d420bec36a8271177a3c3a0dec5c1037901fe3078db680fb370c1d18514803b073403f84d100fa00741aa82a3062214d400e84d100fe073403e8529001e20ac391835505460c4430086f90cc60ab434e870110ca200483e82fb01190c4634e891511c60b9617d84ce839b01fc268801d01f214d400e807f09a203e42708477001e1a7403e870110ce219443187810fd220046a384b911ce41f460380f3048a0bc42c382e5086624742c7891f039a0c42172c36911a20b94103860f09050736122887510e2180436b861722821df203fc4d100fa0074133800f13ce249427082fb00fe279c41587e70e4614fc4fe85311a1e0734670407f801e01fa268cc4d00f9132e270869d0e023404641886506de45ba0f3c531190501f6007801d00fa079c1df800f0e3e) (ReplayFast.packedGroup 6 0x43fa12ec35100210236007899508f21b4c4d080110d06023448582fb04ba084442a8d6b1ee2235c4cb89370612150484786a304de22241d0899b0b06386c41f89930c2606cc4cc87bf0d663c6212ec90b1c8e14ac4cf834b19d6379c668408d801e2684008808d04223d4c7b885f904c9023600882810d9a003c3418e470a56267c1a68d3f19d621741ae87b717ad0046007801112ba25b4046825d120e0c4418685b70c1e181c30588d507f625d212ec39b06ae09721cdc25d001e00444ae896d011a1a74213839b120e0c4417d84cf11aa10bc6db8dd90b6e0fee4b983fb0d6e24cc13784d0885f0044007895d12da0c2c046439b84ba0234008839b084f1bec39189751ad6096c7bd89708737097434a801112da11e4007895d17ca02342fc830d0c1e182c46a897307f624cc17c842712e20e5c1cd8ee71c7a25a2213c59d0ac23d741c6896909c21af21fdd16b098225c41e1839b12d10c36007895d0d3a36dc185c8631b9a14cc403425d8022023437d825c8483373c4b84011811a0914120830d00220c2c48c401180220d5c1204011811a0904008830d0617146c23c830a878335ac2fc83850de633dc34a83a3872e246a1cdc52f1d710dee2ce87570ac1004612289190d2a00446b586f313e617e412f89f6802300444a482730d3a1a0c100833f225627c424285870c1611dc4fa8f5d13b5004612289190d2a1bec39185f90df2146418686d7048a246413f86fb0e461a74100833f0bea0dec472801108ea197423b831913b6387435d886b0cf637642a489f486f70cfc100860f1a4e095437f82f10ede082e8a682b680230cfc37d800f0c2e004430589f5086613048b58ffb078627cc29f89db072e14d467a40118dfe004440287db107e15242a389f517fe27ca008c6830d3a0cfc242827904f617d41008245123209fc45388a3114a22a46db8f7f10ca0fcc1fc83f50bbe0044107820b0eaa2e1c27089db0d763a5a186c245001e242c1ab800f048a242c34a830d1ad61bcc4cb85f904be266a186c00f132a11e4122890b0d2a1bec39185f90df21464185c1370a663d642804241811a003c72386830d3a06ac1208683001e1a747fa813705631764431424193f60d042f88f3510be3774797894911ca27d426083c30a6a276a0d5c00f0d3a267c1208994811b02340d5897a84eb26841568cd1140e272c1cb83ad19e506ae0d589fc839b13bc25141ab801e3e244d0408d811a003c3418211035607345f2896d12ba1b4c23c830d0562241c17d827506122d8c6728aa102ca1fe41cd8c7684eb241c17d8975001e25742f3896d07ee1b4c421827511aa096c13188010c1207fc2cb8b3f11ce0c2c4b9882921c90c364b6800f17ca184c1ab890705f60c34184837b0bf22574760838512e20e5c66d437b8d060c2423c890705f624cc13786a3001e25741fb815902ca2ae4483893304de1a8c18482fb08f21b4c007895d0d060dec3fc8807073614b456b437b920e24cc13786a30f2e2a8482782cc861b003c2fc8357120e0bec4ae896d17ca0cec34186b51086415c1bd88d50a5a25c440386930ff61fe43ba88010bea07fc12a8e2d044225a40ce84e10d42158c2c386ca839b06ac0468211056207341e083a3061a146c844830907f633921e0c1cd0676003c42183c1085e242c4cd84bd11ad0ac60d583570119073636a86830bf20d5c0e6830921120ac423c84411d821bc433090570a5a120c28d837b100e2d6c2134483801e242c7bc899688830ac41ab81cd21120c241fdc159026e315a158c5f906ae073484486d506761a0c4a489190d4609cc27586931cde1e8c3c688010f760a740ce85630b0e167436589f5091e3c720e6c00f06ae0cec35a884320ae14b40e68479026e10bc15888ff1216235c28c87a51d821dd47468996839b210c2fc83570daa0cec34188e5123209c441d87a309d61e3434987bb033a158c716859d13b61aac4fa41ab811a084400786831ad606ac3308695039a2f944b6895d12e20dec4ba8c750d7d0dee2f6839707ee184c2fc90570a5a201c3fd8e5b0fa20fec6e741cd8d2a19841bd81cc884f1fe44a5898112350e167fd83ad07ca19020e6d089061208446b5800f0d06073466a833d12160e1447e437b842235ac0078683039a109c108884306620dea217c137193e389447f430d801e0c344cd442788f2210c6b586130bf2415c37b852d0a3204dc28082b10ff60cf472d87d11216246c6e783f7072e17b41fdc58720090ac647f8e250a0107360078995123227cc17d833d072e335467b89cb075906ae04682111ad6003c37985f9039a25744ba8c750355073610886f30bf20ac41d183fb067e09cc35184790daa1a0c5bd81cd0cbe1e543d78e1d1f750fee0078568874725247ee89f68563003c42182b106f7210c131833f196d0ac612d87851f12266a108c71b00e1023600786831c8e084419d808d13fa25ec8a78a1a811b0d64158800f1c8e02341bd8e2d0b5d0dee007852b1c8e02345e382b112de1a0c631895313f61a8c1398479106e4492158c6b50676003c7238683011a210c158897912da257446a86e510b2214440487f5100e14b46f88edd12ea45144b942b1811a210c19d800f06f60234421833b001e14ac72386830dca216442b885110ba396c3ba87df1ac21edc158826319920cc612d825511d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x235c8b382550a66099c4c9853f09c2132c7118cc482ef0234038801d0d3a1b44008819912320bec1a484cf11ca05dc799835512920c24725826f168a332c4fb900f0c2e1ec4432837713da376429a818313ea276c5f986b707863b4a0bbc355054605da0ccc071003a1a7437d80110d060a041a9869504ca06646b58f6f1ea627cc0a985f9057227dc1788f948333003c008807106a6007437d869504ca0a044ca85f5114a22a436e87230dda06ac0f38153029a04e409e82b91ab6370487a81f1061e04840978199047223941b58eb717ea09545f78c668333067400e88a51152003c4ca869d0d06066438088671cb63d144f981a7080d066645288a90df614b429a840713b6069c26a89f3075e0f0c0cc858b13e9079e00e801100e20d4c37d8f40835701c40088353003a1bec34a82650dda1c8c0078281132a17d445288a90d3a1b7434182a311ca183c12a81ff1b6e219c4328e5b0f021fa411880910c2a06ac6c9833702a604e409e82b91ab63704168819d0bbe0e247a281a713e506ae45288a90d3a1bec2ee916713b614fc23b84e10a6a12dc1d78458811b1464038801d0d3a1bec3688011001e1a0c04684790a360d541568265132e1a542a0890b05f60d240d184cf1e16235c1518936811b1464038801d0d3a1bec008800f0d0626542fa8355055a09944f9869512320bec1a481a3099e3d14472880f05461e4414d894880e3007437d871f001e14ac723869d002201c40f3808d12460bec26781ab11dd023600e800f1c8e023423c85330df9079e184908919c901c612e800f0a56007437d871f1c8e341417680110502003c723852b003a1bec38f8d05011a01c434e868303ce08447748e8902620ac43804211803a003c723852b0df61c7c71041e78d3a0a8c1a688ef1d1234f2046c071001e14ac00e86fb0e3e391c5e3869d0da200444fd834d011a246417d81e71232133c47281ab86b6344a046c3511a0901c60d5801d802200741aa808d00e227f428d86d3003a0cec008800f0d0614ac38f8a1b178e398c42b88510fea327c0988351124a0bec3608ce512aa25ac76c88f117ea09546644071803a00441aa808d003a0974007852b1c8e0cec008868300e20c248448b5b16be079c23c8275193e201c098852d1bd6084213ac7f90e62301442d8e62842311e48448683042234fc60288ef0f623c12108d08904f9079e34189fb12322524731818f8d82215a038c08d003a0974038801106ba0cec341818f0262327c398885b1a7e248c17d839b21fe0b7a0c7c011050e0c4c4af88f51ade14b4385880718821ffc49188ef0f6e2d32038c011001e391c189868313f6246473183a905f6215c3098801206241f429e89da803b023400e818f03ce27f436984790a3601c44aa83090421085e308837a84231a8c49282fb001e1a0c1a4827518662d1466a819d0346222437586ed140e20fc87c856280e3063c0f3892505f627f400e808d00220a8c14388f10736279c35d88c711960d240b88255140e0dd434987af1b46373403841e7831e0074046801104223dc46b58309211233548448309001e463414486130bf20e1466e83972315063e046818f0d06004400e869513fa099418886ed0bea1c8c007851b07ee1b4c46388cb0dba079c4aa82f906063d040988153027204f464f8eff1ab637043fd87f9033a07c41cd87d110023ff44f387bf140e161c0d38bdd0aea008c35b838d0706283c4798239043a085c1fd88f0884f1adc6d143fb8a8618340da87fc86070a0477485f512aa0be428d88c711961b7400786830262054c09c813d193e3bfc6ad8dc10ff21ffc0ce81f110021edc7fe830f0f7e3c1450380670b0e23c42b090830471079e00e8695031e0994008808d13fa0c44376800f0a36231c46582810606079c1cd89e70d762f746d18a070262054c6ad819d0bda3ff21cdc53120fa3ab440341e793fa231c465801105020bc41b78eff02a6057c19b916704ce279c29f84e103cd0c467b78d6b1ea604c450385f921a62852181c69504ca0a8c478881b118e232c14085f504aa07fc1888221033a0af415b815305e20c0c199833706ea36543d88e3f100241f44f343118ede1dd43fa87b322b1099637a8dfb0df1063e00e8695011a004410885791ee21bd47b78d6b1ea6146409881530bc217e46ad8263033a45e436983f7193e3ff439888e9140209540ff8609167e1d0200ec00f1c8e14ac00e818f0e3e286c492834b1a09063e007852b1c8e00440c7830921120bb4668418f86ba0bb467541778612334200ec00f0a56391c00e871f1c42286a038c131193d007613280110502003c2958e47011a1b3400e8311031e05dc0388ce521ea153c6b88cc906e2321a0bbc011001e391c14086cd0622004414086cd001e14ac723817719ca43d46b88c8706e22fd4664431188f20a0434182f105f2254c46985f10dc2216442b88511cb61dd43ef87f51ffe327c4a581310d2e0cdc15b81fd033a0d34186c255044100760088f71003a01c2132c0110502003c2958e47011a1a0c4fe89fb0d9a17c447286e110ba1edc1328be3129109961ae834d19d50236046800f134200441aa800f04ba242c17d833b132a11e43418e470a56267c372885104ca24dc18486a31d1d0996007825d12160bec19d86831c8e267c3728857100241f44c9801106ba) (ReplayFast.packedGroup 6 0x45f2105c71b04ba157c66a407184620844131820b1fba096c038894304ce138465740718d660d8c038420b929e082c47542318c2608c2108c62104621a0c0078211002209f4133828908ee13846818ce916e61c3c6b18527055a3e744a583ab072e33c2144cb0113c109f62938d4c84631a0c007821100221c6c3dc825d12fa0a4413382090fad084649b8fdd2256113c4cd858704a617e438d8642811b0074008808d01e725ec079892503571a54293826481e7003c4d0801110161d8c503408d8022003c04680f303560cfc46a834904aa241c34a85270dea0ab438d897121e225d20d5c00f0022023407986b500e2084446a82550356099c4b484e11a0632bc38d82628357235412a86b500221b6c240853920ae098c4ba8b230c1206ac623890712e20bec34982d11935084636a86b500e2003c2fa82010422099c1188255048609741318caf196e1384386870f13c218243f08b21082a18aa12ec6130e360f02118c26711c61384681871b04c623ac12d8cae84231ad400884810a72415c131821104aa2c8c0d58243123e18246238527055a246a108c26311d6096c59181ab223a23420d5c6951fe101c6410833100e103ce4ae88d7067e149c15689971ef217bc48586950df217e43b9899a80e320841318ca6803b01c400e81bd01e608440d5871f06ca33ba108c68312f2235449985211cc60be40f3cde1059d06ae0de8683035608442908e6303ce2174844822f8f6e3c12108c9530417095422741e7840e004434185210be2398c42c885d0eea1edc12a822106ea067417883631fca06ee29d90d883571a0c47781ab11a503ce038801d0d0603cc4bd8a1b12aa06ae290914b1cc503ce11381bd00221b6c34181ab10fe25e449986cf0a42398c35182f9110a215c42e84df09c21394271879710021edc4b487bf06ee0dd435984810a72078c05684d701e60b34117865d0cb609b42c58aa11e9e25c20d5c6210daa06ac1849089168a06ec491831712a506ee34185211cc6452c428916d11f906ae0d5868303ce099c105870f0e1206ec4f2895308ee13845b98d6283771a0c2908e63229632240dd885712860bc433284750cf21f7c27091328417099c3418d0309c2250c82e82de83cf004434186b3090214e40dd895304021a8c17c82731b5a1e8c3cb8801059a3cdc079901c8377004436d86830a4217c4731914b10b2215c428885d1cb61f446b087b704023bcc18c813104da145c1f985d50cf61a5c4a58397046210947a241ab80221a0c0d5826719d213844f2894322960b7a0d5c6b3204501c6038801d037a004434181bb0356079c2908e6310ae214442e88011ac21edc61688ff0416099c64b8915045a23442708de302fa3402105c20b11fd079e4bc88ef0486248a0ddc071037a1c7c1b48cee835709fc0de800f0d061ad40d581e70422099c0dd897912d223542fa8e6308ee13840ff825510b2340c3cc8caf0eea1c9438686970c7618fc6ab41bb845a099c008868304ba34fc16f88ef09c209546818b75195e1c9438681ba84bb080442c885710a221744008d610f6e3bcc18c81310cba31243ef87750bea0044178825d0cca09d6204851684bb1a0c15b82b9033a038c110849f04aa10e2116c53b0021084635a81e7035606f400886db090214e46cb822d042223544b886550bea095442b885d046239ea116c72504c63b7465b85a104b6341c500858b1411084635a80110db612046cb800f0d0608b450285f5072e08443e188010462373c6c88587141a20643348381199908463d1821084630bc41cb86830f861f7c7a28dcf033a1b0c15a80e3094908b63418e6310a2358400882119de6082e0988d4a83cf06f40088cef0e4a184c29d8718835706f400885190a4223bc12a81ab1a9a099c4f284e11a062dd465787250e1a1c3c0ddc6370c7e260c81f41ab8a3238a20bbc2670716279a046c825002101c600e81bd00221a0c03885211cc6215c42888011ac202340bb81ab06c23a8c4bd41ab837a0044677871f1a3e14e462e88e682ef24944838d1f06c214e462e408d8d06007400881bd00e2148473188511ac2215c40088591cb6023483e81ab1b9e1b1c32b817706c23fac4bd417799de05dc676871f0e4a2c9c2ce853913b906ae36d8587086605dc1b089e7141e120435d8d971ef905de36d8cef19d61c7c35a8d1f0a7214244ef8d971b222772046c27f0d06007400881bd00e2148473188511ac2215c3ef88590eea396c2f882f1011a0d844bd871f0402341418c865d1ffe281c34b82b902be31f4129820a811b09fc677871f0d6a347c1738d210a720b5c69540719436347c1b0853904ce302c4f2401d837a003c341895d1342267c1008d3f10b2214442e87811ac21edc7378937003a235c7f182552262381418c806f06ea029c13c81ba803b00440078d1f06c214e41338c0b13250046038801106aa05dc00e869d035602340f39089061205dc00e869d001e1a0c4858937069209bc5a2855683cf01c40088355011a05dc00e869d0022003c15181ab03331a7448582e511ad02360bb808d003a1a740f38011050201c41a98199003a1bec7744199802201c41a9801d050205dc046869d03320cdc0f3c1311fea14cc1164199803a05dc34e819903570c2c7fa4199803a003c008807106a61bec34a82a310360a040bb88871116)) (q (ReplayFast.packedGroup 6 0x8ec5c387df026a09de3a7849d071e1c9a10bc68308ee09dc2708011001e3e7411d81310a22144c33284890b96103c144821704ba455c3b68d6284bb097449b42899bb6212213bc8c30b6221f20dec01104ce0cec36d800f0d0609040de847709c2146428482170a8e1a5c13b867b0e221c1c68842778d420cec13682a104be0be45aa8d6284bf35444a94243801e25744bc85210b5d06f6133800f0d06090423b84e104861c3c68d8bbd037a358c12ec52112a5090e00786830ef224dc4a985211a190906100899313ca250c2fa8f4c842f003c3418215042e15041cb8831093a254c3ef88571cc508ee007868304963bcc49b89531c3a148442e8e62846b004429c84810469085e502897f129508564cf897f126d07263eb8968810b004400e808506b2149c02e82670d6a003c1168d1f20ae0724198826309c2331c198826319863e7465c870d0812144c0a88c13093633041c083a507ca114a0e4c96911c6090c48a41a992d224543ee89e0810b09fc00e835700ba099c35a833b00221b6c0078683045a347c11d866508ea19d42438489048213842b884090e4a06a472480850f461ec442b8d3f133e25e44778a0504020c7412a839706f205f468b40858d42138400786830f861f7c3f48801180e41f417882fd05fe07242fa8085072e3d141d384a0810b25c450288e9115622b42908fe3076a3544043808507260e3c13d82791b6507262c386a112ba267c4cb82011a7e162c42889991ac2206418e83af060d06a630f86b51a3e09fc12e8217166a177c15281a9034e072410a82eb00f20404033801484bb171c2fb87250e25090600e833b0022003c341899313ca25a416f88e30bea1484100885910ae217412a85711cb61dd43ef87b706ea088439282f11ffe06745f589dc847700740088235881205de28781590a2d017600e80111a9605646a6401d8022007402e81770a4e0904333826482ef017400e8011028705042938d5921da1c3c37a86650cce08d202ec177003a00440a182ed050245c40a0833306d6004400e814302820bb475585dd0416099c140833322e205dc02e834d1186254c47789e520660be412a84e10e1e0e845698cc68417120429c8516828705dc00e801102861c7c13b8309211233520a1c20b04ce05dc3418143061242245a28b49199e13844a182df031e24520a1c20b003a00440a08fc902ee003c341828100ba073c79e8eab0286177412e823b0cca121c2448fc70046015c01e805300aa230c43e830f032214844098ca88477099c00885150a2e14643878d03195208ea12ec99f1a7e37845eb420b803a00440a081770db6120429c8deb0a2e172c2ee85d10baa3aac1849089230105de0bb801d050e004410582418a4e08d43328264846b050429383370bba14520bbc01d05460a1c008817705da0d3443c81411182230c477871f14360cdc0ff869d0c1e40cc6db852d10ce21943c087e91c3214dc13389e508ee138425c818518c105de00e82a300221a0c105871f02ee1a7407982671a0613844f288e30357183c11a417780220074105871f035605da105c14111b106ae00e801101e705046a5401d8356003c4ae85f501e6007437d80110d06082c29382ad04ca25c434a890711ce068c4238e5b1e89082e13e80108357007437d80f3048a0cfc0d5825d04ce082c1328695041224520dec937132611dc6b141ab803a091407986fb002206ac3918b7d1ad609040de82671a0613844f0825f13b906f636d84810d7606f2120c29f123d06ae100801d05660914079869d0da21a0c12e8267051217d412081ab122a2344437887308ee138430782551a7612146818db70dfe32bc1fc83f504f609e4433876f0fb618fc3958419044a127467d87472209090600e80f30bf20974122869d00221b6c30b81ab122a21c443a820b081214d403e82410e0106ae00e80f30df606ac0084289848a1bec008800f0356242a12ec01104163532120c1310775082e0798527002106f634a8fee81e7007437d8011001e1a0c0de871f01e625744bc85f50a42398c4288d2d048212041058933110a377440884df12e614b480d420b803a06f437d871f01e60904341800f12ba25e42908e6310a234b42fa869d19de4144105825d06d10906133838b12d1082e2908e6310b2396c2fa82351bba183c4b988d5086645ac2c3824081e7007437d871f037a00440078683048a33bc079828906ce06f437d871f19de0da434e808d0bea082a144c6fb0e3e1a74341826707161332105c69d0db6120435d825d0c0e096c7bd82350416365c491425d942637746f28a0881e700740de86fb0e3e33bc0798366846308c45068e7512a508c66ee8f35129903ce00e81bd0df61c7c67783690d06003c34e86fb0e3e02342fa80f304ce340c27089e505be377442c89df1cb60846219916b0b0e373c4ee40f38d06003c34e86fb0e3e02342fa824500221b6c25384810d7603cc105839719ee0e047fd83ad075633e46838063078e0f941f3801b06fa00ec2ca858b011e33f468183b717b213943e28444841728146ee8de513fd03ce6cb916b1246377448e408d933e34fc11a88510c1e182c69688d7133213041e1807190a6264a00ec011003a023407980710022003c19f895d0692241c34a85270dea0ab438d917c80e30044007807112ba24cc17c820b0ec6) (ReplayFast.packedGroup 6 0x21446dc897706be098c12d83f88853286434a86610e4a103a212c6651de9106634a8a16882b14c4717440f8ae227e2202c52105fa394c37443f9869a0d4465b43e982620fa21fac67d1a7d0ed634b83b514050fce17c81e783ce34fa1f4c53b04e90f9e1a091311c2e43521dac00f0d2e26ea0dfc5850afe3b140df85aa85530d6c15182a907690f061f181f30b550efe30d90248777327c6d28070876b199c330910e835719f40d543af931a1c3c1d6c6670cca0d440a083370bba145a1d4c5fb04710e9e6158e22874b27244e9858b139d0e8674f898e873727544ec859113990e4e1f083c4871f102429d850e87171a1c69f438985f61a1436343858e0634c4431437d9daa140a1bdc3e7006600f405b859886ef36442c58ecc86d71a143c688010536415412f40e9822a032c074436987fe11a421b4365879a15ea193c2a10a4e309a190cf9f1ca63b9218fc0c90e790c3e1a0830e862f0fdc40f43118cfe3cdc420830f9a8e1cbc6d685b50dc506f62a381bc84731b7411c430b8d1a3d12181c68d1ed501c6344807085ff17ec55a42fd8d1a373a176c71b1f090a86293835502820cdc33382a1109d0b9601c855885bf0bc47de40d383b2034a168c1110e790b3e2908284856309cc36a84771ec90a862e586f8853f3b9480f8e7e8513081c18c42438d6e090a13ec13104e909ee87a8d7084f3185427942778d2a1bd212fc6851d39097636a82010bd2207a12bc80107d1092e3fb8d491e59091617c82cc81d33bf4074424387861372120c08b080a10f211dc53b0812439c2b842358c321ac465042318c023b8a116c5f503463ff210bcfcb0209085624085370412352a108c201068e01f470b831882870d540a142098d6e0f0c80d8dab09b907260988ec8837b15242d08bd08353067459a41998e3621120c7c3570851051612b8732826b04dc36a884d06421e8c885850682671a541ab86f281f7351c75140f98a4a40b2046cd2d1ac24042042c4d7211a137203ec34713dd01c62908e6280bb1acc33d401d8dfe1dba008c5f90e361bc2007c01d00ba0d5c008852706aa003c0388d4d0da24224184868304ce03e423b84e10412085a038c01d00ba0d5c0079089061200442938355010a0cec4bd8955124a1b5448182730d46167a007c01d00ba0d5c008852706aa003c34e8071026201f407c85350e02219443188011a8e3bcc473407d9a9a0042038c00f0d3a007402e83570022149c1aa833b0db606f407c847709c214d4380886510c621ac3f488011a8e1edc25c88e7048a080418e887110ea05e41bc825b04aa247c46884090c4617e403e400f803a01741ab80110a4e0d54042833b0db6003c4bd88cb1342231c49286d504020bec138880b0856281c47885fd1d821c8c30b916b141e150c34f900f0f460c7c098840900f90176042801d00221c7c02e807106b20c248448141074202346a589e4811b021402e807106121c7c8448b6716c6004400e83590282315c1d0808d2112007419d80110d0639641bb8d3f10a2352c696894302fa2042046d089003a0cec34189551a7e063c492407180ba021438f801d001e1a0c1a88071026205640a883671a2630745c6825d0352124424a883112f101c602e801d06a2021419d800f0d0601c44cf897912a6286c2fa820104621a8c139912b090a161c23b8f5d13c901c6042805d003a0d441b3871f067600443418d3f10a234b403889ed0a5a04d40a28d1280e317cc4bd915112a90176042801d06760044007868300ba01c41ac81411db206640e485211cc617c44288d2d0d060efc34e8eeb10a6183c471407180ba021400e868306a201c40988159011a279450d853501f50236133871f001e1a0c046869d035234fc68d8d1310b2214427083691cb634b44c98dd9042102363b4897a80e3017413380850e3e023403889e51436138429a8d1c80e3023402e800f0d06085469f885910ae214472d8d2d1ac204cc34e8db71bb2183c038885311c60846266821113bd04ce3ef8085003a0d44148833b001e1a0c0994215802204d628c8d7e811b021400e835100ba099c38f86830a5a02344f28a1b08ee138435089ed01f6344443283690fd2200425b84b9180e0ebc0c284c1180628341248c98811b0174042852d003a0d44148833b001e1a0c0468d3f10ae21443ef8d2d1ac227b4099c97b1192268446289e704023bcc18c813308ee1384350813504f209dc5c3408d801e1a0c29089a10d3a02320e4c923143623bc17d869d099d06660cc89a081f71a7407d41a99a7e1484428895d019b35847794085802202140a0822d1bd600741aa8351035206f4133908906120cec34180cd02ca07242708ce118aa05f463941c985be378419340cd837a099c84483090022003c28882150912033408281c8819b1a8c00e833b0d06279416f89150d9e033210ac2671286097475e41bd9a9600420d4c0850022050429d8d6e810b00740088683010a06f41849089042a099c0d4896908ee13845ac821796aa13a20d4c085037a004400e83590a4e08540d441c981ea138461a41a984ce00741ac8209039206a438d8ec0842b09f41ac41bd803a0d5c0428235048600741ab81bd0676099c148800f0d06090423b84e10d42085c28c82150b52358c125817d176d0856341800f042a21ec43b895304be398c13d827910ae))) (q (q (ReplayFast.packedGroup 6 0x329c61584f121fe388c0808bf918f205fc61c419b8bee0a3411c8ea70706199c80140f99422096c07c89210692329c1318e0d0546105466540f99422096c2f486d3039e3cfc476826303fa18246538b29069a285c626899d1842270202fc13d02720efc50c86d3117e22ec1978325065a0d741af895111da07fc12a822d1422098c2f4805f08320d241a68921142e0334626899d07ee0fec50586190d6235dc1c3802301f2066c15b81eb1f31017e0a3805f0692248406682bd057207c4781405f92a210bc02f90f501fe10ca217cd710322326c08f82f31d2234ac490422d877e28641af88ed04aa0d744a8832d064a04e40988625084608b450b8419029a05240a3842f1ae2064408f8c2b08673a4464d8d2b05e62482217c255013a43d406080c3193632c45ea8c0f195a0bcc17b851f1f22117220cc8ed04aa10640258eb709e2017c87a8c7d01fe1c3c264404b884a012c07f8c2b18fa1e2c5f644258856109487a8bf5185205fc5f6442b97c21c3c61f817f17f910965f9817f186108b638d85f90f7220ac81486f7140626744e089210a3208b220cc8ed04aa25446328c2b09e203fc20c442386920d344908a170e3640a220ccbe7184a03d429e89e2882b0bcc4a843bf8a660efa1fcc1ff04aa0fea1dfc3bf142e10141a683f8880b1a244e043f9942e17cc1f443f5942e17cc19d835112421a2c1f4cecb07750d3e501828d124206c41a781a319150efe1df87890ede1bec1aa813107820fcc1568a0307d2248434783491d1a0a6c47682a312a10fa61aa86fb07d10fce1568a03034624841f4c0cd04c90f0615a873110d20eea1dfcd2d07771c0c3808e0f1022183c3538a0b12a223b46f289e2876b285c38f834b19a90ebe29690d8875b14b480082fe873701d401142b58a323d244e0429f8db63aba0d3c20110050626421895081f3069c592858507821602066c18901f20ed415a80cd12c204dc14f431186820c421c5cfbb127103e61c589b5056a0ed407c86650a76102428b8131053d0e2e066896085fb0d840dd429f868e20b470b8e06819b03e417e86970d2a0a7c1c589d507361c9407c81cf0d2a238430483b50bc6033433e864b12821a8c12c82f91ddd0e2e14f80f9039e03341da86950e4a192c4df88db1f8224e214fc29f13690c7669f8de11c090a7e07c81cf0d2a19f414f85191c8e0ad446d834d0ea50ad634a89c2853f1a544e182b501f2184c066829f076a3b9442e87b710a21fd442b880106a219f429e89ab08f610542808987026211a479e88d90e1e24e41a68648856b03e43099031019a073c33e893907e6236a14fc0f9039e03341da86650cc214b4818893911b60a7c29889bd077e26aa154c60d0add09f621b816d087503e60c480f91389069605b823d034906d6007898683570d0418e4189801e033207cc0cd001e033434e81890d2a270c0d588db01f214b41da866522e225841a0827d1f41062607c81038a6626d207cc0cd001e1a544e180f910c61cbc1fa40f993da033620c867d1dae040c20c80cd01f206d44b285331c3e16e40c441b58206033429981b4837f090c1e18edf1a7203f420341b58832033470781031eaa387c40885b912a2062446f82a913a1062628e8d350e623d9a081c9f901f225dc20c80cd0206270403883ad22e2214429688ed1a5a3d52081c425133903360668a1881f303e420c8341019a286412589f881f310641a080cd076a17ac33e866501f228644e08f351bba3e844a88a0b026210cc2c38405133a100c6aa85170a3214b410886571e5d03e606683b5083217ac33e83411432217c47640cd81f227e4081841906820ed470388510cca0fa4066410381f219944fc89770a7610240a0851681f310641da80f9070a3b944288db9138103e64e0810321fe25dc081841901f20ed434b867d06be0d7415a8479020610641c280f90c260ed42f586250d2e19f433286610a5a22e44768951037e4094772899d1416216442b83970776183435681b51cb61f443c088170fbe154c21184a3093a06242b982330b1a04546c642b58bd60e141a686e910a21fd48ae880702620ad4716410385fe10641c28d4302050e1628e89c082070bfc08189c085ff14c44f1410392ee073c07c84190d2e19f40818ea110a21fd48ae880702620ad64ce81bf0e1e3cf2081c0f90cc221147308479076a10642f586970cfa0d44081834d0dd2216442887810fea34d48ae88070b7226744f188ed12a23a0412a80f5185615147118c248207136c4b3810305ae01947c382b485fb19841d78570842b018c7d741bf88d20ffc30a8e8508a636c464882fe81f30e141fc80f913a626e4303821505fa26cc35281bf13a10bf64b283b50d2a27642f58897113219f46db8eeb10c60cec3978ee50a323be210ac3f901f20ed434a89d90bd619f410a8f35127d08561fc80f913a6181c1da869513b217ac33e834110be377477588df13a237944d940f987160854296866501f2106410a83f9076a28444ce807110b2396c17e8589141614d40df89e2842b1a5410a8a1688530d044bb438b870a27e210ac3f91422181c1da870310c61cbc1c541bf8c36102434b86650cc214dc10a83c31dbe406c6f28d3907d606fa1c2ca1107f214cc4e0841907f2181c1c243f9885210644e0851d1422286430f83b50d2a198439287151dca) (ReplayFast.packedGroup 6 0x282c2a486b1026e34cc39a87a51ac224843ba87ad019a089406f808306ea0de4178818d06ae312c62c8fd702de08fc1b08f1f0855088e0098977026e079c50b805f0e6238b437882ff0569084e0f38a1700be1cc400989770e3604dc1d6850708f22702108c1e7142e1a4c1088a110022079c50b871b00be1cc40098977026e0eb415a421183ce285c2d6801312ee0cfc1008605141634cc3d28775201206746da8587002625dc100825b067e34cc3d28775044a020c40481e7142e1b5c316845b042226746c185291f890846009897703d73e244e0419583d627044ce805f0e620652099c13312421a444e041eb83ce285c4e0869103d507ce05b826883df022c21f41e7802625dc1a0805f0e6204dc1c28d6d1c3a217437286e70c9e40620cac013032a25da0ccc5490a8e169a09ac47b026905d6066801312ee08040ba87a51c3a35843ba886b0f5a149c0c48a190e36284419f825b0bd208841ba819d05e20d5c15b8679071d06261dd85351a9a278a0bac52702ea2544066801312ee062419f8ef30262370c7f88c4d06ae063c243899d055a172c4e083ab1406144c1cb870f19cd0626066835704c905d60098e6f12ed03e62f9801312ee0d0407c414580e2394c18140f9802625dc07c895104e608444e040f9943203e43058a0b0c1e23b40a28a1122d6379450189e30d0e14d41f440f99432004c4bb80f900fd051650c801312ee17943038201068e01fe3cf807f0ca23dda03fcdb70c9a1e7a02fc05f0f4e004c0d3897680bf1e9c009897700be0c54779405f80be284407c85e900fd03e6009820112ed01fe42d805f1422194403e8a17002625dc1388921019a09b43da877704b640241ba819d05e20d5c15b407d8bca1b8a02fc05f0f4e004c4bb885b1d46069c49086511a7e285c2fc813280bf1e9c00989771cde2544434885b00be23b403f8a190e36285c03e89c080ff0eec6ec8a0b09820f0c29a89e280bf004c4bb833f10d21e9c42d82890ca2195c69f807f142e1c6c50c404b83e606b2009c05f01f225440c4817503320cd40f3804b05e62484009842304c60512009c0f900be05d40cc833503ce012c178895105e6248406682b719563bfc19b85dd0bae174c2e6833311da09547e486dd0026098c1dc81ef04c206b403180c508ae1154388870f0a7a35a471a401380263c7c748404b8332017c0f383370426175c2e985cd066605d419a88ed04aa062407c86dd0446248411690f517ea026c0a28013009631920a2c0cd00be0cdc2e68333066a23b445f88bb069a108c50b8a11064e3dbc626818f13f21c3c384899d138214643698da307ee11e40a282ff0ff613fa116c6dd00be03e40c4819902ea0cd4476825503ce0cdc2e685d30bae088c4908333045a0d342118a1704c63dbc38790e8845b1b7402f80f9031206640ba833511da09540f383370b9a174c2eb8223124203341998c9b18de3f5c1dc90e10849088e14883490612314464d8c6f077205ec5f941e780be05d40cc833511da09540c480f912a20a3c140892106120d241798c51193631bc615817901fe30c20ccc175031203e44a8805f06760d44490830904de0bcc1aa8a17033223b4106835f0c4231c46a2885710ba1e5c3db837504a6314c0bc8e79059106661a8892106aa285c34580f912a20bcc0f34175833205d41a8892082eb066450c80f912a2017c14882f30612088c38f817518ae05f41fa422386aa066650c80f912a2017c36e88bf11763f247748677051e0a04490830906920bcc7258ccb076a284419585f904f1062607c895100be22fc45d818d031228647a186a912420c241a4826f05e605d41aa8327168a27e47fa89c110c61a4481e417582ea285a0c4c0f912a2062450b835503322484184834905e6332c66a835f0e36098c1988c9a833322ec45f832713f20d5407c895100be033414081cf1ede3cf4476871b0e1e1c2412a82631b46278c7b982ff01ea30ba0c4c18d01f225440ba8921039e23b4202831c82eb35746f08d4481f3017c76c88ed01f206340ba835d11b23cf41aa822c82eb062447640f981f2017c76c88ed04aa07fc45f88bb03320d5419388d913f22864299860f1eaa2704433886308f21dd43c08dcd1c3205ec1e0850707e605d42d980830445066602f8ed911da07fc14388bf1176285c1a68199124203341a88eab22ce23644f18a190e3e183c4298c5b10ce05ec3c08e1883330d342f9805f1db223b412a81ff0d16351442c885d0eea1e043db822106ea0bc414b81991432183c1f481831c310666143835d0d6a35bc29e82e705d206cc16b822b02f6302207cc05f1db223b407c818906ba066479e822d942e2484345831c831328643078255117e22ec0c48a17064e27e42998e1f1382218c4358dcd0f6e201c1bc899d03fb0d240f5cc4d124106263078e05063a1eb43268fd881f3017c76c88ed04aa098c633835d0e4631b202fc05f028227e202fc3bf1432017c07c835106aa248450b868b03d62844392825b197e081413182f3031107ae07c8355142e0d44490868b067617cc09883bf1432017c0f58ea5133a0ca445d88bf027204f46e086dd097d07ae1d786b305fd066e20083a881f3017c45d88bf027204f46e083bf143204c4146802301f20bb450b81eb1fbe066c1a741eb80be0efc50c813101f2108c09c88ed04aa)) (q (ReplayFast.packedGroup 6 0x2b42217d0bf150d10962128ae0885710ac1ed83d9175910ae4178bba8853151c2a59066884b2b442b68aea884710441d543fb87f62f4220fc2a520b510661ea83db172d105657c90c51621103e2a4854d207510165c9855115f5100e57f849714e1100651c8a3f092e28921fdcb1d0ada2eaa1fad06d14dd0fce5e88b9f0aa22c221f4c2b515d50abe1578b32859f175c33b82ce85bb0fbc16e806503310f961f783be8783173c2e486430c8e2e9c0fcc1f904450efe0fb8198877728e410e8b6c87730dc45b643b5843e2db21d7ca39083e2e521d6cad504322b6a1d4ca3516da10745b8438fa0de2a221c2caa902f22b221c1ca2b15aa086c56740b5816a35c21bcca8d149a05fc557436f95622adc10d8a28869f0bec55d434387de066219ac11f1c450cce19c83588663018c0308198865f047c0c8432b966e2c0c10d8a40865315242a584c707890c76577855116210c5621683388617162c0094303843628e217fc3e520d50bde73e8e06859f10b419b42c98cd619dc2a4854d05d220cc7c142b5a0fe2b3a0f7c5d50b9207ba13bc54d0a9609da158c29715fd0abe53a849716590a3e2e4866302c2058c37c428d82c610da142cb091682086c523428396122d9414b8a8884f3151c2a4806300c2169213bd0531b8509d63358677047e08f41734269a1762b6c56c836d15a909762a3854d196908ee57590b315a908e65be8b6506de2bb2119c5d50a8e17242a583e5087a0eaa116c0d7216d08ae30d83c30e41084e109801284470fb40cc4213801e2712108c0c117e907f61f58e3683d717cc86a41cd801e22420e4c3410dcd06ae02a805909e906a63548e6a832b00fc02184dc8313003c0094175819e3c7a059c043016505162408208827f0d24665413b846616ec11540f98ca6207a03fc2010c1e01fa038c60b040217d4488405f87be0f1200fc6510dc5004e4e08071003e27e402f875d026205d450b80131dee25da038c175142e007c4fc853b01f1017e00f89f9027605d450b801312ee26742f8805f124212044f180f91d6201c4476882512a104ee009897702ea285c02f8921068a1a2c138899d0be203e400f89f9081214ec0e4851680e305d450b801312ee26742f8805f12423f4442b879704e2065202fc175142e26742f8801312ee017c098807112a209cc09d84051d9104ee0ba81eb142d01c645d88bf003e27e409d813f1b8204c40668175142e03e47f8850d1382347c03888ed10a235840d5405f819a26740ba8a1701f2007c4fc88bf117606244f1805f067606a44a881450a96166a0d4c175142e004c0d48976828b004c4bb805f067622ec45f801f13f205d450b80f90312278c4ce814512a206a616789c0828b09fc0ba8a1701f2017c19d801f13f203344ce89c100e221743db84090a76144c68f816b035223b45018255028a369c1ba405f803e27e40ba8a1701f214ec00f89f900be19b413a405f917622fc00f89f9050626740668175142e017c3f181e708ea121c4e086890a4206a45018145072e07320d4c99d02ea285c09989c100e221446b088590eea03342f880f9002625dc10083471e2e254468f88ed0e4a09542fb81a90441079e36d91530a2d062606686db090214e43599161041505d6099801f13f206240ba8920831306240f3899d003e27e42938133002625dc75183430f4a38743ba880910d607f450c871b142208447a38a028423004c4bb8201003e27e420186010a4e096c8048225033a020c6da843d0b0e3fda0c4c01f13f2149c099801312ee3a8c2f48a111c3a1c6c43581891431079e2fa8411003e27e42938133002625dc1008ea306861e9470e8e5b0eea21ac0f38a030d2617f40fe8a190e362844804819d071e36d46bd856683fb007c0c489f883cf068c1084133803e27e4009897703ce285c2938ec1140617bc099899d03fa3a8c0d187a51cb6084618589c083fb007c4fc81e7142e149c4908357055d04ce0f38a17003e27e42938ec1140617bc00989770c02390462684031cae04cc49086651d46068c6aa87a502aa396c7f341e783ce278c71680f883d7004c21441e781f2007c4fc81e713821a2428c801312ee08ec29d840f02b2054c76e86610cde1a6c35a8a0b12a2150c14282b1068a0bc415c89208357004c4bb82070355079e07c801f13f20e3c336840e832b03d435782f30599037e1ab8276803f037c00f85331431037e02f87311382201c4ce801f1432079c50b81fd0026092c4bb401f802625dc0f38a17003e18040f5899c803f004c4bb8201032a079c50b833f003e16cc2dc85bd07ee037c71689c113c611e46b18951108623b4699822304aa1e9406686930eea24847458a0281bf004c4bb833f0402079c50b88bd11721c6c508821312a2037c5058d330f4a1dd440490091b8e404c108421384b60cfc1008e6f1cba1e946b0877510121eb480482251b8e18ac1ba80a703be0f6422f82f71c71037e35881e7142e1c6c508861f002625dc19f82011a661e9440488231b8e4524476401f81be004c4bb833f0402079c50b81371a661e94116801f04260974508401f802625dc2a186591416007c6b2422d90121dd40098977067e080438d8a110bd209748048dc70a8208460ce85871b6a280a06fc01312ee0cfc10081e7142e1b5c27d85ad0c06084450182131422096c304860511da) (q (ReplayFast.packedGroup 6 0x30a108c1e9047a20720d2c6c30025030e0138017172a02f404b8b4f022637e43e58465006a296c01c8b1104b6069459640bd878e0f5c1e5848f172d005e04b8b4f0226038c01386770cc602f400b8ac10196084414882bb01ca09743aa8b2d051a296c01a80a31bf20dcc56f80c3032204b408f824c851b025c07186770cc6084415d825d165a2d3c2a3854d01720dcc56f819100ca06b2108c097169e084456f845d065e0a3452d432f973e12145c0428d84222b7c00b817b1581084604b8b4f018608440fb8b1103960cbc164421184a62be45968303165a025c5a781610421094e2a3854d036108461b68b6c83730a5c0d88af8802f06e451c821115f2005c1da42118a8e15340d880970cee038c33182b9002f005c14641b9802e052456f4017812e2d3c2a4854d06e62e7c5c08b2d0c7e20cc5888017044e098a05ec5470a9207440f281e1173a2cb431e83ed0b49025e5cf8211165a0e9c56f80ad022206e412980bd004e151c2a48d73173a078c04b8a9b083237e43f883bb172e0ee45cc8495137a26ec2c584ec87732cb40ac83b8877702f404b8a9b024242aa04bc3a715be04440dc80bd012e1d44064809301ca0a4482d8af905322db40ac8b99092a42b45cb43a784222cb40dc814b02920eea146c14b15bd094611f8eb68423094405e41b9842228e405e81b9165a09460fa80c504d618fc5cf421195820944108425380720e9c2078b1084a30944596825308ee032c04b875101ca0a4414c905b15f1094e05e802d022a04245cb8a9b07d612ec0f88af902c208645b64251817a00b406580970ea207d412880e5022a04245cb8a9b07d612ea128c54d0a8e32d457c829908ed084656f8ac104a22b7c56080bd089605f45cd40bd817a2cb41088adf06e206e45b68a390baa172413e8155077a2b04128c17b14b5084605e8b2d0baa17240dc8a3902920a3c0b18b99086e370c72341b98a8e153410d8e5515f102f605e8a3903722b7c12e825315f106e61468a5b170211040bd8a9b17e22b0205ec28d14b602f40aa8ac102c205ec56f40bd8a9a151c65a8af9051a07d40dc80970ea2038c2e785d70cee198c5b682bd053202f403a8ac101960394088810915be2a6c10882bf04a102f62ea85c9017a10dc0ab816315822b7c1c9c0cb08d10c8e1d7830182b22e62146c1f51eea2e0213cc5470a9a06b2129c3b51472025c1148745029605945608b99075e4402114cb95014a02ac0578a5b14720a3456f4097812e06e620782d31701025e58880971536042413c8027007208a439b81b904a628e405480a7165a0c8c56f4253805a2c4404b8a9b021209e4013803904521cdc07186750cee2e042208b2d015a028c56f8a5b007a01cc0a4909e84532a6c1e3822903f20c045ce424d878e19ac33b86710a92198c5cb83cd20f2115a114c5470a92114a04bc09707262cb204bc5cf0bae094c231824d012e04842448b1103aa00e401385470a92123456f811104511236090819089130274056819115bd118e231809d0152028c51c8f8b14b5118e58881d5170206e45888039004e151c2a4846304531cdc1e3822888c7175c08a8b971b560d8c755830888a7438c84d4393824243740dcc39303710ec61f1845287270b545c0427983aa0764596848d173908a620c90e3173906e61608b1100721d9c3ad80270cd619dc33885490cc62a6c1778109019203dc2538441165a07541c98b9b091206e4031809d04f238d439b8a5b172608a41d88462837306e40c88a5b02fe2b7a244c109019203dc253866b0cee19c42a4866300ce04bc71a8b971f4e2e4a13cc66b0cee19c42a4866300c6027405c8e3504f21cda0dcc19115be02b439b844b172a11440dc4393894e15242a584b1096a2e5c1c98b92888307d42208f7514b511060bf8e2b15bd105601c81d90e6d0e9e01c803716220b6454d41f7818207dc162832f153507de0fb848d173a1b0c2208b9683ef06cc12e8e2315f20bc433b8663024a047c53d82bb1f060a5c4804017802e041c08b8e2315bd005e1d3801703ee075c12e803915f242740c98ea8802f005c16082c502ea2a6a0fbc5470a920f1c5cf81f709222a6c5ce909b06030f3c5c9844708922e6c0c58a5a84f32e540dcc3cb1725005e2448adf04ba0c041628a9b14f62be414b81930226424c0eb81b300720e9c17c8b9f09221cdc39687610eca10540dc8279173a15b42c48b93002e0f7c1f08b950bb62e5a00bc5490a960f1419484a7002e2e5a248c5470a920f1c20c81f7173910661e38419079e123e1948b928913097418082c509110c0653d81132126075c0d9803915f2064c14b81b70ece1d943b0879d082a0c041d3848d0e5a164c5ce448d8a8e15248548b9e88f30f1c1df909a874f11e41d38b2c89130cd454d43a7874e296c0528b9509122b7c04e8b9f0c7e3ec21d3c48915be2e0411f83a6891302840578b81173e296c5ca8485847e18fc1314483847e3e2a23cc0ad01520db456f8a3908ef05845b6428d8baa172414683bc83ef07dc31d85a488d30444072445d86e62cb222bce351725113e05080ad14a90346068817902f6292a222c6291b7a01f213cc63b04f1072e2a4854d03d2072a220c12d1c4510ce2198ad881a32a3c0c28a4e80ef00bc2a6854b00ee0344011427984f2411a21cc5490a9a07b40e54433a0ca) (ReplayFast.packedGroup 6 0x151c2a6854b20d60eac03484110112001c07281ad05610bfe03a801680ef0224036806f14c201dc56242e3945a424451940d3802e151c2a582e3002e0bfc06942a7815a029c51841c7838e0eaa120c03b00722c4a0b9c3f700e1034e069801281ff03fc5d240d381a60bc42a3854903121d244de89bb0d020dda069c17301a604ce83a8132846704640c6c11716ad05ce180801681d302bc85a40e38baa173c22a40d38122005c01985470b92153401e827700ea41ac031806901a6038c12081ad046608b404d818d02e6173c2eb86770b9203a441e833906aa0d7c322871c81d303a433b86630576151c2a4823b14da062415382e5937a162c4dd42a7937204dc4b2423b8026003c48640e988562eec5e28b6115922ea45d88a87160e418c01d80af004e12540ee80e8846700f400b80330b92038c1208dc1018e19dc331854d0a8e41ac03481ad057608cc03a842b0cea03840aa8db1052608ec0678bbb178a2a1c08790c8847702442e785c90c8a08fc85c40d3802e41ac03180910b9e17542a385c90a9601dc1d5843d0482059c0698d9f070a42e404d823f0c8a030a089c70f06cd043e5dd90bd175103c631f872481a719dc2a3854d0cc60adc83580690359033e2a4892b06460c2c2c8892c8123024407880168123024400b85470a96293c17182ff15d60cbc56781df005200f40198ae307b2044c5fb8ae501a62b5411d80b1021e15dc54780cf1b8201cc1c1410f81621f542a3854b0846119a069cbf715ca2bac06981a515b1034e089803d0a9615340198ae3021e02ac51580730046033c5478bf715ca0cbc567821115a2064c05b8aeb07b207d46c783dd15c212cc069410f865e2b3c1088ad1032602dc0898bf715ca01dc5758ae307b2077c014803d006615342a582a7145601cc01180cf151e043c17282c1058a2b6409390dc854f2b4401c8aaf15d62b8c1ec8acf03be00a42a3854b00de0a9c39b87450aba0eaa153cbf715ca046c0878ad9151e367c153821f15b5044e5758ae307b229bc1818a2b01560dcc1cd8113022a2b641bd8ae487370cbc567821115a200e457581df0052151c2a587370e8a0e6c557842322010e6e05b839984a22b721b9c303065e0e0a181ca6f060604541b9430395c60c0c0588ad5214608fc56e43038a96151c1d58aeb065e2b3c0ef802915c60f641818df90fe21cec3ea8411086a2fdc5738a6f07b2151c2a48ae5092a119c74f84ec8607151c01d830286e72fdc572432f95d60cbc56c8bf7034a2b92197c5470a9a3952191c549125e24aa18fc5cf0a8e17242a485a1077e191a181cc9115c1024600b82ff002e0244180c5cf0baa01d422a42d982120c7a126c5470a920932129c3cd0731093631e8df282a30b6420740ff976a12cc55240f1842a41aa071c5470a960eaa03ac5471921016e553805b095a12c454e405b974612d4551402f807e035c0714017802e29ec017816b02d22db402d8a38805f005c53d8151019e047407f8075045200bc5cc827701e1054607f8075045217542e48663153609341298b9902a21be47239079086d054603a824d1732005c53d80ff0452094c04b8adf02a205e456042298cd619d401f804309b101d607f807509862a6c11480ff00ea130c54d824d1732005c53d85d50cea051c16bc515012f17542e48663012d03c601785c91b8203c40f7818f1c8d0a363bd8a0c84eb14f438f40c38186004a07fc01714f60b5c54d824d01fe370c0a3822881ff005c53d82d7153609345cc85d50b92198c07f8adf012f056c0ae809681ff005c53d82d701fe2a6a126c017049a29ea129c01714f600bc13b824d82be08a607f8ade812f10fc04b41f7807a3c920dcc63f1f71068e1f5812881ff005c53d817902fe2b0403b8a5a8187151c2a49084817b18e42d04075973601d45cc80bd158213f42ea86750a1e151c2e4854d0186063c0d880ff15f1030e2ea85c900ea030c21f8b990cea143c72340ff93e6068c48c40c3973601d45cc80bd158213f42ea86750a1e005c53d85d70cee1724331816716da0cdc37c896d068227ea05ec01714f602f40a78a38817b005c53d85d50cea01d42878b990b92198c041843f02a2025e37c8e4680ef00f403b405f8a92152c02f40759736005c53d8075002e29ec0a9817d158101d60af8ade80b7087c10e805a802f005c04b8b4f03c2077402dcb2d04ba2be200bc017012e2d3c089805b1536032405e80e5045201d205ec097169e151c2a68291037101d60648037172a025c5a78113004e15242a5874f0eaa1d646fc83c721360f2c5c983c5094e03dc16082c508722c4202dc017172a025c5a78113004e00fc05e80c30eaa07dc02d8a5b006a1cdc3a2807515f20a5c6d080e51582031c0718a3900da087c1d7830116d9038e2a6854b005a0e6a03ac017172a07dc01380bd012e2d3c089805b14b600d439b874501861d5401f80e30cee15342a586630062094c14882b901ca031c0658023158201d451c832300d9016e0618755007e025c5a781130a8e153402d8af9006208b456080cb01ca0a440d8405b81861d5402d8b2d007e025c5a78da1158208b4016830280b700fc04b8b4f0226097457c82971b42039456080c7045a016c278827501fd07de04b8b4f013a02c405280ab015e2cb452d8a3915be07dc0398b11047a026a061c0170452))))) (q (q (q (ReplayFast.packedGroup 6 0x2a1c845855113d503a65ab82c5162d039600085470a9203dc20180e91f2603945dd40f78cee198c15d85470a9224ec49e88fb0122418a074c001092e003c845894481a701a402780a9013e02ac018809d000219dc3318ae3153e297c5988bad04222c546b88b5305920b140c8812514fe097415d849715fa0a5c47d406981a6013c055803100d22b8a072c55112ad034e04e8fb301a501a6096806881ab00041c68551063a417c1628a9081a7013c054809f0062293c56a844b089200c403b8211084a2bac5708a8f00020e3433586750a8e152457484dd096a02f64f4825d0569026e2108493130901b683c805e809f00c45158001071a175433a804f02be051c16b8a40809f013c51d806d1486026c02f80bc8137013c51d806d1486026c51340bd88a228f40528a22813700c45158001071a17542e48663013628a40a6814b087e290437c8d4d1c8d026e0c28451144501b60278a3b144e00c45158049013a19ac33a852d00da3ecc26b406d944a0324000838d0cd619dc33885490a96198c88d8e35148a0f842008a3f0962026a027ca27009e2894064806d017a034c0c58a2281a712d4000837f006228ac0228049013a40d41d987cf146e1d7c12480f7145e0b146b88a32817b061c514406d809e00c4515806d144602f451e80b11462084451780d3144a289c000838d0cee198c095812d04ba28cc1648401145a0aec14b829481a700c40348a2a817b290c036844b1445026e4d780d480db013c51380311456027405280a3147a28c4036819100ee291451286770cc604ac096907904ba28cc15d8a3f048e28b2036c0a5147a00c451584a70966362c51f4069813a0642027c0311456027409281908063029c050804f2132288c0188a27089606045214031814e013c034909900ee29140508a23042228bc2248a3b0ada00c401e822d00d900c600085470a9200c44668551145901b6053804f1452013c05380a114464264225817d1485013e057804f00d203a404e84831705013e050804f00da01a42a68547196a294401685cf0baa116404d90df005a013c2a680690a8e32d40508a5100da026c01f8a5d000201dc53385510092027433b866314c202f40698a5303d205440358a57023a0b7c52440d380020dfc2a88d990f8e1d843de90c5073a0a4424b8d9f149102f623580a1009e01a403b80c314cd026e0508a5d000201a403b8a670aa219ac33a85471496026c1f58a6109b212cc4ee409b8142292c000837f00d201dc5338551009202742a385490136298483c84b3076627a444f87c70ada1ef4529839d039607a424b82c900d6049c524409b8142292c000855100d2011c04e85470a9201cc5298d990ada1f34467876b0b323e3452b40738082072c2cc82c880db000403480770142013c533854d0a8e32d4528855100be0f7c223806d1f6e18fc534406d94ca00042a38a631a9a01b40178329149a298427e8493136d01b653281811495013e22485c900d201b40aa866302ae1be4000803d20b219d42ea844b0a1e00bc01680731b82031c10880770a9a151c65a80a10cd6152426e804f017a026c5358a8514e229cc53e85510ada12d44f440bd954a06045e1409b808a012400085470936039c3a787550f8a1f0404d89b7139a147c1cf409b80020e342028d990639013e5548181009d0246000838d080a15b418e406d80d201cc225806d013a05f455f823f013501b6034809d00d901de1f6824c80db026c11f8b8880d302b422782a7015e2cc4034818108962cea034ca95005e112c55b817d167501460e881e303be01b2027ca6708962f32013c5470a9202f200bc5470a9a07440ed81af1605001e52e906914c9000600b8bf7002e013c000802703b2001c04880510002009c0ef800703a201a2036c5470a9a06b45784069881e0b4c13c8af680a301a45858a9302f22acc0bf8a5300a22c3a034c1511616054458781d10bae19dc2a4854d10660afc5f882d51cca0a9419b8ab306c605ec11f8a52804f00040e880070a8e15340d6802680a302dc12840279cca103c1698b8a8003005c0698429085602442a3854b00022eb45dd80af004e425c83583ab147e054c031806908222b14880874b0fb2119c312862704d62cca013c00105fe2e8c048801701a610a45d680af177610ac2a3854b214e2a040138fa90faa071a019c1fb0e6d000600b85470a96108c0698017085210ac00382ff00ea024408c82f1002e10a401985470a9641ac1d58059086a426403b873700a21d143ec845f174228f48808ac3011201b40008a5f096608b454f4077804e00a401282e3144901d6120815120f5001e00b80d30a8e152c03a800700ee425c52240cb81961cf203bc01701a601d400385470a960eac21a8a3f034a28ca03ac5470a9a074403a81e503be06b4579407596c207840ee8b3d04ba2c1a003c01701a610a4215800717762ec45b08091014e009400b85470a9641ac1d58c9100c601a42088ba90076094c3ea906108ce18941354007802e034c214800716a602440538025046610ac03a8b511f521f542a3854b20d60eac03180690822119c12d862504d62c7a003c091014e009411980170a8e152c00381a515020eac648841117463ea43a38076800f0244119801701a610a42158075034a2e8c0f28091014e009400b803b1f521d1c01287370ea2) (ReplayFast.packedGroup 6 0x40a001c3d10005007e1a382010be6007c18c4233826e1fd46b08f071a6508b623d85310a0104861ed81191b39026e1518ed9050e0d8435a82e705de026c07ec12101f908ae2e486f0842f02dc035420f853202ba0f6c6a70a6a1c0202ec48100b907266c381c8838b09bc369847b01ea20d43ca8f3883871a043e188010aaa1b1c0dfc19d05e203920d2c6d320950076303820104b60cfc37f801d1efe209c59c414580ce3c02080c4811a9614dc023814481fb43fc08040b9a20a10743d5407d8cba0c6a00ec2010c0e096c00e904280f7081c1a0860904b2179487e87a510b20a24328807c80f31ae430d912904560f0c7ae81c303da011c33981c508163b7c22c83ed017201e403d862f0bfe18ca023cf5d045607b40e183c30d72186c89481bf09a6090c07e8123034a011c22c41fd8da60c5a023c04703f907ee023842c83ef011c16741f3808e09da059c047016506fe02381be83d7011c19341e9808e0a2a0efc047084d073602384c4838f011c2cc41c5808e3a520dcc0471d3506be0238e92834b011c203419b808e37220c5c0471b81059e0238d228047011c011406b808e01aa02ec6d900b904ae33a866d0ce6199410b40b1825602c2092c1251c45053e3518244805300ec01441458a6e0512040c40b010104761a681ea80d30d6c03440bb83a602ea087c54b03350426066881a81ef033424c40e9819a3f5a073c0cd1fe1039606682b681b7033415e4091819a0ae2044c0cd1ae9002e34b8b34800b00ac74c4003883a00143a380890006002c04840d7808e175c18a40d586a60a8a069c3550559032624d80c902123eb2029c05500a6064205ec0cd057502c64b581908067000451b841d170500a61e78028804b009401940af8aa2125c48740a587a200ac05781170e6d028e33f868b1ba902761f581b8813320043cb86a305ea097c1658587046900a601489d68103083c04c808081370c9406b82ee812300ac20e83d11d85021e3478f4a809f09bc02740739a5e1c0a036c03705b101a676c82871bca071435c8d4080bf0be41ba404f8a82390a024c5f11d49011e0e688ba801b08f40f481f2800f00c400086750cee151c2a68663001a001c547816302b605240b08aa514d6038454c849b00d2292c0518047152a2aa465a8a911aea15448504047800e02940518a9f00ee2a52022c001071a0e3a003c00d00620274003815b008a011c57180a5149e120c56e404780620034003815b008a053c55780d10a9a151c65a8001071a056c03b83e90cee053c2eb8167066e2b6c2e4866302d21be42a4821100d2112421280ed12e6249c1a28a1c808b0034003803102b6059c2a3854d15aa028c527806901da06c4016c3ad159d001e0068031008a01240008007029205540ab8a6f15ce032424d80e70e9e1f140168ad5014602c45278ae30892112c57080db15d100b60188adb14de00041c686770a8e15343318cb500da2b3c15e8087149d001e00680310cea19dc0708069013619d433b80e1008e00340168045013a17542a3854d0cc6058c0b0828f0a2a001c05280a300be0fac0278cb500ee01cc6ba8091030a2b1a048c001071a15241468e47082207bc6e08043085e010c00080c909363eb44368b6f05322bea027c185156d001e33a85d502c61454000828f00d201145248a63149a032424d8e4708223eb40c38006808f003400085d70cee151c2a68663008e32d40368091017a05841478d75066e013c5308a4914b2294424b8299120a0d1c489404f8cee0034023806d012202f40b081630cc615342a38cb51aea0004052805f00ee013c5dd8a8115fe2dd45da8551053241da02fc1851585013e2a68547196a000483c805f00ee013c5418a7121162a1c2498394809f00041c68547092e013c5d48b6f15f61014850404f8192013a05ec0310137034455740918a9a151c65a8001071a198c0188677029205545728a6f159e293c56d82bd092e021e14c80a5121e2b8c03b83e880db0034018809d0cea19dc03480e102920e62023c031008e2b545728a6f014602c40648a4f15c61124570804f8966013a023c00d0cea19dc0a480e100d2011c0438a61096601b2043c4a7014a028c5988b3300be12cc597406d94aa29740368930808f012402380a3149203240278a6080d300b42a6854b03ed013e0248001092e1e1a023c001071a2ccc53a82af01921e1a006c031008a00041c6804f015201a4069907900be00345978ad5152a2ccc259804702be29d415780c9010e3eb2023c001071a17542e4843f01362cda006c0d300d241e402f8031013a00041c685470a9201dc048800d0582072c6b88a8f15ca2bac2128ae1096602f2006c091009e027c018809d001a08446b88a4e801b0244069807700d241e402f8031008a0124023809d000203546b88ae515a21094570837f09660edc17087cd001a433206ac091006202746b88a8e8123034c03b806920f2017c01882c90396035404880e915b1024616481cb00ee198c83c805f0b920974072809120ea03c40ae815f0df102462a3854912b2256c4a28091021d03a62a48ae515d61094361895a81ab0b240e584331c460b240e58077024a41e412e805f01ca03a400086770a8e198c5518aa914d62a4454b80d505bd03a607480f7023a2c6c1628b60823b03d484a40f78002151c2018497001e)) (q (ReplayFast.packedGroup 6 0x1c8c83983bd011e093c00c80fd05bd0196014826900d600a4032815703e20c9418a406580d600a4030816f0cd6173c2e482350e3e1c94322843100c901ae014867700d6024483880eb852608ea035c02906fd01960dd852a80c3173c2e4817d0b92173c2a385490b42191c111806100ca0644075402982360ccc1bb8447060605b40b283230176056437780010056175c33b8547046a1c9419c81bd0a56104423784710052076459281e104821cdc3a2837080530c8c05d841f06b20e0c148802903a22c2c0358305081d076633b81d886ef1bbc2e785c90c8a1c921b8ca3722022afa199c11b0dde009c10fc1bd055d076605e85d70cee08d419941bd8cd608d40dd871e806700cc0da411b8b9e172408d817d8c8606f208dc16501d715242a383c10b41033e1bb8ba6809b19dc05e80ce804b00041c6866b0cee424409381f51c16437418a80ed035e08447ba80eb1cca0bbc1f8804d004a05f410f4025862a00041c685470752046c0ec888d0049078e2e485cf0c8a062c1c1837103c50cbe1978bb0837b00041c6838f06e606f21bfc6770a8e1534025837d81b6421a0bec17d157d0dee0fa866b0cea19dc338866314423dd40dc43798c82033a1b9c5470a920e841b94377883e0a12165c23705950d1e0f8809085972b6c55e817b14b1094606d834680cf019c16585a2831b00041c6838f0319018e5fa826300c60b2a0c1caeb179a060c53341e383c600041c685470a920ea40ec8b7904a226921b9c5470a920e920c6c0011766291c0c6800286df00042a382b686d300042a381d920ee29e21b3cb7716ba0db459b420f800219dc2a3854d196a056c0448b03041e2a0a10fca43043e2c1218ec1e30a55079618e800083b3000457a855116f1075e0eb81e503b22c320ebcb6103ae2c6a012c00116f228d455e83d50049072e85c8adc821707dc12e82930cee02f4000802b000e042c16481cb1cca08dc6fc8adb14f22af43aa83928117022c0ab80e086c742440b4835b96fa291c10f8b0885332df4544829916110d1e11b8b7c84332ddc59b821916050d160c58237043508760008547121a0e8c48541dd84320874516411786822df2088c111022e29da052c00115da2ecc5848a8915962d940ee80a51b41032e5768a8901962b2a197c41d148900d601a8211048107560eb81d5163d0ca60c5821b06e20c52193c1f50c7e389a192c15703160dc410dca3504362bd218bc37116d501d618b83e9084a271a014c075060600a4012836e805300041c68a2d0802289451d802914890c8e0188ad5015228aa18fc66b0ce2112c146431d8926126c540427784ee055c0f142af80020e342ea85c9055d07c6000838d0b9215340f88574863700fc0684303860600020e9c3bd01a1063658481d31639046e56d811916e900ee08d818d15c900d601d803514b90c6600083d107a62eb20dbc2d501a105463358671008208440a8828c8177429c85840098072000401587370e721d143b581b70176002457e910514590c5e000838d07e90abe37782ae862b2b3c56d821f1455046e08d811915b100de01c803715250b96009800f05c90c462fc901485f3004c00782f912710c3e2b688a0847f004c457858b116106662e785c9047d043602c80570331042e0858ad9021a2a3a085c10b022e2a5a185c6b51a41028609190ef01410ba61fb837c847f130c15e823e85bf0b7c17442bf88860afa0bccc79187205e462c430387920f4c5d1430183ba079464640cf837a0a0c06742f58026003c447889305e901e62a4807885ff004c00788da85eb0f5c6ce42e79a0212cc61e42e3895212ba046c69d05f609c40468faa84e712b425a8c3a829f19fc13983110b620c3c2558795029d069623d83f703490b863f290f2813309bc04c408388b6020c21e42dfa09a0bba00ec01d130d0b662f986e2839b163c0e640a1a22e190204fc0a1013e2fa20f1c001071a078a0a2c1451fb50b5e33b825d01b50b4e235846d1b1d0b464f68012803f218c6a3872f003d0afe31882be859f00041c68b09163a0a0c1f990c48597173c2e4831f0c81095e34e827104ae34da03fc189057225843a489c500fe236a162c12f1c150afe31a85de857b0fbc1f58644857700041ea83c917510ae60c489c2856f2254457839711150ac62fd85648417082c29542af84fa14aa0dac1b500250a9e115820917910a9606181bc841307cc72340038156000a023c047041100762f3801c81af19dc06b40a78c1243f2012c0a7004907a635b81e88457198c1154297912a230c28e88a884a309444d489a6802b0ef400a808e848f091c5fd40a18142029c5e94295870e122a146c6630cee19d40dc40d181a20de2145c17f17f109de285852a84d7097c0b481e284bf17242ea843684a717242ea843e81c319dc33a80e0848f091c0c08179189d031e06382d084a316442c789a281970444065424d8bfa400a0c5ca311646087c57840e181c2062a124cd1f2145091e60f817d185d085e5a18b410cf503ae01e8216805303ac0148754839b179433f8444832f01040e68023032e036a122c54d0b9219dc2ba80bc814b1d4405242438bf60da211fc12309ed08f625988a0817301bc1bf80b8846b1c3c38f41e38b92175421d41e183c208d40f181d5192908d60f08c8f03b2328a0f0c1d703ca078464941038312) (q (ReplayFast.packedGroup 6 0x2efc55583fb047a2eaa00cc00702b200f418d4015800e00f402180e28013010c01f866b0cea06540d5805b1139001e33586750cee151c2e485490cc6001c004801502d205ac0a981f703ce00643798529215200d4335802920ae00961098549004900a600080c3065e06d200cc009002a00640d180f100ee0a9409981f505a50066004816900310096009800f12c206d44da817313790056004815f001200540b58028803319dc3318675000e19ac004815303ce0c7200ac1690013005400c81630011006600a801902c6009403a818b03ba086a012c06b002900660b28015800e0054012801905ae09742a3854905ca3e0411d4019800e00540128001071a19dc2a3825d003202f401686ef07e60a0c48d402d8baa001c33a8177002a097433b8019017a00942a4854d06b2035c419802d006a0aba016c00100562bb45e88b1d059e00c408883d50ec2105200cc01504ba001c00c80250cd619dc0ac837b02a23994016835706124594177402d8cd6173c38c80010e3e018c5768bd1163a02c401883d50072011406540258b9e175403b83b1077d006600a85470a9a32d40b68019052619dc06d823a8033001c00a816d0a8e153465a80190cee036c2a4916501160ef41728182803319dc06d85470a9242a414c823a802b0094019801500ea0ca200ac03304d200cc01280750b9200cc2e780250032191421880bf0cee036c01680070a92272c00a83090cea001c3358033010a0b540304019803200cc33b80db02ae001c33585cf0e460c2438c82d504920342019c5d5000e19d40bb802500321bbc39282b10a5500962a3854d00960094134867706f9009600c8027000e175433a8177055d00662e785c900320094019864300ea0292019c6630cd619d433b81f9042e2df41b68b64804b05b406740198b9e172432382a4800f0064003802502ca058c01a825d06b500960128019000e00d4019816b047100d631f80f10a523852019c01904ba00cc1ad8025003209742e4866300661bcc026800700ee111c15d80350b9e055c08580370986028201bc25d009a189401b4033804a001c00c866b0cea19dc338866302da056401985290076112c047403b9c2a189412e8077088e0aec01a8037a0ea00ec000802b071a2bb45b28bd107e600c4180877e806705640b680250032097433b80bd06b2035c0578019000e01dc0128a890a9a152412e8677017a0d6406b883303ae05640b68447057600d4000838d089606bc5768a47071e027c06340258032001c012803701e20d8c01940378b92198c06240338032001c078802503ee19dc2a3854d196a0942012c007003205ac0b6815900660d5c012403382a202c412e8077088e00041c685470a9203c41f9838f07f6271a012d165063d001e003816302be0064004c14d01820cd40c880e1010230aa003c019004a097433b8067000e03942e486630de607dc0048d9f0592044c0e540098032009412e8067000e14a433b80e505260872003c0190a9a152c0fa800702d2054c0938e0b01da008c0d780b701020982003c0670b92198c01286f30032097433b81f51f320b042a485472152149c2948001071a11e433586750a9a0b5c4b58e0b058a45947068261020e1c6c11380bb0a7e136422880070afa00ca003c007000200ac73280370e5a00243a68a2f012a294a05dc15703a500960128067003203f405d8235039503f6000838d0a8e152485480fd02d209ac0da9081176503f633b825d012203aa052cbd100020e3433b85470a920fcc06d82991251009600c806703ee0294000838d0baa02ec38f80fd02d2054c13580250416099a07ec5470a9a32d405280bb046a07d433586770cc63e6406d916505de09dc10882ca8177173c2e4864101862f42052c5470a9242a40c482b9022e2582033c01900020e342ea85c902da09f405286ef06ae019c7058001071a004c10e834f0369029600c80bb02d609740ac80a5043e19dc05e85cf0b920de2052c5470a9242a40c48893014902ee0ac816d003205ac0a8837b0176087c031c1f50b9e175c2e48641201a018a05dc15104ba151c2a483e5215202ec0c640c5864e1bca058c0c507d6071a057c66b0ce20b6c7898f750519023e16d81b88053023c13440198032057c0148269003200a40b4808fa1220ca2032c23500c22b72014c16b0033006478480190cee151c2a680291e2606b406d8eb304d100a601480190dde0d5c7598ba68053006433586750cee19c43318065005207dc0a68163011e066487d81b8811f058c33b85470a92168403a80db068901d633b85470a9a0d1c0d84065803201d42e485cf057a01940148269025e09d427b40758e4a0196014826900ca00a40fb81f10cee0942032c0290032151c2a483ef21c609a2014c01900520064032807502b2076203ac0190b9e17240978725057a13e2032c16d050a00a67898278803319dc2a3854d005200640b18065012206c4149806b0316086c1b680010a8e2d5c53b8b61015e2bca035c5470a920b0c10a85a680cb19dc1bf80b103e2036a00cc02904d20194014837f0032111c33b81f101b614a4184896b139611cc225806b02ae0ca2035c001071a175c2a385490a9a06dc718904d00ea018618b8b2a803300a433b806500c20dfc0f880db0a5217242e7864503e219ac2eb86770a921534184896b03c6) (ReplayFast.packedGroup 6 0x4c34e8005121a17e4626818f130e146429389b5020604dc1744005803e00e44e28ea31ac21eb470e886b0f4620043c6833d04e21b54447889300261a1417d869d000a001c88889ed05660dd41c4819f05c602b4090401f84e21d2400f89c31fa221446b081a6803f0cf400f871b137e004c17d8ea31ac21eb47f6401f807e09c44e2801f10c6351c0d3403f936a04dc3a4833d04963da44e28e1d1ac221743d68fd113861c6c4df801305f63fb201cc0130d0a09c471689ab0d4200e449c89b101f61e5201cce2d13561ad442185711a32236c4da852d0269007e6ec89bd020207b44d54017868234b47d18dd910a624e401c89bc80230d0400889c50f42092c09889b51a9626ac00f88528023005c4df83410e92225400990d510b2215c428885d0eea1e5c6b0803d0f6e26d47dd853b081224e468f82ff040e3ac41f38289121a04c413685130eba004400589bb10b21dd412a82f7044200cc178819d02d602f2005c7490bee002c0ce830c802f187c36f8625002e004c39287131bde1ad44d5814f1271005e1a086df0e9214ec29e89b5135604dc01e801708f61dbc41388510a32391c7038d2907fe26ec3d385ff0e62141c100825b044a16e4041862a807b358409b807d046500ee1a08e130e921b8a01bc6190d62004c00786250dbe00da01cc4c1078626aa01bcfdd00f61c9449c884311b500d63458d3f0d52215c428885d0f2e34b43db8f39102206046ae4031820a0364018403390ba1edc42c8775044206fc1ba403182ea4084048402f8b96245a016c27305cd000600082be8057000487b402980020172013c001053d009600086c48037000407b40198002039a00bc341039100562fb836a8023006c010840d02cd002634f858f05c20aa2003c33d0119001619e825680071abc0e240018006016402a84f9000600140038001071a17542a385c900120a3c21f82b68013000c0198007000a00041c6836f052e094c0a48dc28007001400380010b92198c0018009025a004400a86f9051e05740a590eb1e2613e401b80b321560f1c5438bb1148a2ea4564849b017100560028009025a42ac00381f3000600041c6825f1c8d0046002880d001300140038001071a17542e4866303e6002400a86f906aa0a3c008843f004900560048003000e07cc000838d0486391a004c003002e0794003800500020e342ea85c906e60054004828f087e0512004c7250011005600b800303ca001c0f98001071a097c01a8e468013005c004800303ca005200bc00703e6000c0028001071a025a004c5870006079401a8003000e07cc0028001071a19dc2a3854d1c8e097c129804b03f2058404480ea8007000c0048005025a173c2e484f91c460af2004c2dd000e030c5e24003800a001c000838d0006094c0ad802a80070014001815d02b60494003802f21220d9a001c00700062f140008bb507a62a0c00c8497005a009c520841d175e002431f8b3700a202a40368aa5002e0012013c007176a2f140028161005201d410c4017823e3f6a001c007176a001400085470a921684312800302ba051c0ad8ac7148201bc00b8baf083a02ac882874b0fb200c200bc00700ee07e41b340038b0e001c5da80010a8e17242a48a83092e045401c8a410012009c8548baf166e10740018989002e076c0c78321132100e60028161001215242a390a9000e0d9c1988d71000900c600083d308c100ae0038001071a090c00c4029800a001c0b0820f16ed0016000838d0a8e15242a6800500ae0104021810d0052109457588cf035a0ad2014c0050a8e152411f8005021a00fc01e8028800b001c000838d0a8e17242a68005005600c412f83eb025200e478984f914de0d0c2ba812f09362bac12282b51772243a01cc007006200041c681ef000a097c1f58253082200ac2e4854d0cc600e478984f90b0e15d40978123048a03840fd81550df20a4c11b83688073000478984f90686048c5438aa9030203245e69069175100c601880378a8e152417240318056001400382671e260d0c575803117620fac27c8d4d025e391c115809d20c100c6000841b036900be003832a8057001c00285470a923c4c1a182e5178900162a3854905ca00bc00380010056151c2e48549178a2bac5dd803107a6124c08c89bb112607cc4da80351386391c28f80371b3a001429884a7175211345e640378a8e15340e881a1035a2c1a01ac0130a9226f434f85471376001c2e4818f1c9e08ea017c00700020e342a385490b42090c003802f004e0a9a017c007000206d40178417006a0822017c007036a0c642a485470002152c5738bb5175e00c408c8413006a00bc88d83e31bea129c1df90e31632075417a40358a92004c00789bd036a151c2d080070b92198c37c801106aa084c0388960805f001c0008013001e2b9c5da8119174a00bc27387ed0f8a0372017c013001e001c4e180010a8e26ec1c88ae7176a04645d28365083a290434080ff005e370c72889b4806708a40868043008200fc0038549178a2c645d280ff061d00b62a38549131500a6554817f14cd00662a485470b42001c0008bb5178a2a0c24b8372802b0dcc5e840099792001e0048053000d002600385470012000429482b68013001c02a805909f2005401480f1000e00640148065001100a60038229021a010c020803f0a92)))) (q (q (ReplayFast.packedGroup 5 0x24e4179800313860d54184813e8007002449c800512c2002c0a080031369002e003890d0696028c179826f000a258447a866705b2081442b89bf0f1a021c00980151375000e003890d0696028c00489390e92000c4de86e310ae02640094003800e24340518009127200144b08543000636244d54009800a2584003890d112a0a8c0348ed91a3e026c3b8833b137a04c40a0813d027214b40e089c3136a008c0518049130e043c0cd89bf004a3d6c2ff89ba800f00144b08007039e2712003c013000e270c33f800512c21d241a891710546040c49c834d0f05001e00289610af2271406a89390d5203341a982650a320a041068337026245c462689b502060ba44c340058026001449c80071fba26fa002c009000e1c8c00489c5000e26fc002890d019a005c4e183571c8a0072004c0130012001c4df8005121a1d2419f825b001641cc1b088db04c61f8465b90f306ae26f401b89c28017001c4df8005121a002412d833f00321ad413f800b0e4a0d5c65385a3218e388c1778c3918f20034145400b90863842004cd1f11b6081c35a86d9000e26fc002890d019a1d2412c800b1386004c1ab8109002226ac133802b001226f430c80a70f4a098c19f8ef31852061c6594009800a24341ab8007137e09643a48009067e00b2008c00b138600144868d1f11b6001c4df8259189a261c00982070d6a09fc06686d50e92009c4da83f700f226f416390f28017347c46d8007137e0964304834100261b7c4df81cd0e4a3b744de4007800a24340668749000e1b7c00f89c50db200fc014834100621b8c009803910b2215c42e86b5003209fc3ba87e90f6e11d401e89ab04ce1a8402088db040e0f9c01d8131136a121c084802b008608d4016875d060e002c4dd81c300221b0c89f4043826230e40bc830b030a02d45fc4041803e271400383410072010468f403d800e0d0400f89c5007e1d2437188511ac20014486803904fe1ad40668027136a00f47b1852d1a3e236a018c01f138a38b4003801f138a184c01889390d6a1c4c020c52d002100c64d58007068200a4002890d058203d40188c3e807f19fc00940298676007c4e28007002619fc01c86b5040200ec4da802905fa236a014c007067600e4009867f0e92435442e87b710a2358442c87810eea0954702802906e900e6009874921aa21743db88511ac2215c3cb838a80530bc4002890d04fe007c4e286b506761b6400380cd0e920804110882d007606744da80bd005203bc015817b1a420bac1b081b30276236a00fc007002f004c37d83130dbe1d241a090d500fe005c42840079386001448680cd000e27141ab8310800f) (ReplayFast.packedGroup 4 0x1d2417689bf04c618245948ca70692243487f8c4d05563c6c4d589870a3204c40d2400793860d3400088db04aa00144b08013023a21743db805f12720a1c003800111b609540ff800512c21d241a88032800f270c1a680130002236c12a811d10ba1edc89e890c800700144b080030a6a14cc4d580f31369000e00189c3069a000446d825503fe183c00289610e923d54794807310ce2434178877505020d448a680e48007001c4338775000a258444a81eb136a000446d860f0e9207fc00189bb0a8207f47468987189a2432003c00512c222540f589b50a660b42001c00111b607fc0028961112a07ac4da853306aa183c36887490d260ab41188519130e387c1fb8d3d01f2219a000c007121a0d24003890d00021a140094001800e243400289610012270c3b8893905e6000c4e2820d054226d429983550dba002c4de861d1c9626fc2fc8013061227b466a8cd310ca21ac40087b70002458a005c007121a00144b0800913861dc449c82f300062714354826f041a0a844da85330da21d2444788930a86182c3828e0f08fa11fc43388650f1a1e5c14d829d03520b340c980930e9e1c9c1fe8203103d002600189c5000e00144b087490146002449c82a300d20cec6ee89bc8013000c4e28007006a2432001c00512c20d7c003890d0012)) (q (ReplayFast.packedGroup 3 0xc4e2800512c200241ae8939000e000446d8749028626d436983f9137a225409e81390016034c4dd800d121a0d2413782f300233a343c78086801b1ac41ae81430036037c0c782950e1e00ba005c00512c204e409e8003138a00241ae8939000e000446d8749028626d436983f9137a18641aa851902a6002c0f480210022003448681971bad004609885030a0a14b423a8046801b0bcc1a4800111b608bc3ff400b800a258409c8009065a04c400189c50d620d7449c8007028626d4369800113560a54357822d08f635dc00d87f90d26243402789ba8013000c4e2800512c2001c0a189b506aa000446d825503fe) (q (ReplayFast.packedGroup 2 0x14a462682f901a624340b889ba8017000c4e2800512c200241ae8939000e050c4da86d306aa000446d82550e9222544c383f707f226f4358800b1f9226b41c0800d121a03341408f6f00360c440ef870f0256098c14a824704f603a2006c0070002236c148826f05e600344dd8693049900361a480108017) (ReplayFast.packedGroup 0 0x4c007800111b6000c4e2800512c2001c004835d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34011 : (runProg 6 (evenMask 217) (s34011,get4 s34011 0) p34011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h48 h64 h78 h86 h96 h103 h106 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34011 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R (R Z5839 u48 48) u112 112),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u117 Z1903 117),(R (R Z7008 u31 31) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2787 117)⟩,⟨⟨Z225,(R (R Z4394 u48 48) u112 112),Z225,Z225⟩,⟨(R u121 Z1268 121),Z6150,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R (R Z7460 u31 31) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z541 u79 79),(R Z5324 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1418,Z6383,Z1418,Z1418⟩,⟨Z2318,Z7760,Z2318,Z2318⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u15 Z712 15),Z5583,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),(R Z6570 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2661,Z3540⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u22 Z1098 22),(R Z5872 u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1942,Z7190,Z1942,Z1942⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z339 4),Z4604,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1315,Z6213,Z1315,Z1315⟩,⟨Z2160,Z7640,Z2160,Z2160⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5400 u48 48) u112 112) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u31 31),Z6453,(R Z1473 u31 31),(R Z1473 u31 31)⟩,Z2365,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u22 Z877 22),(R (R Z5692 u48 48) u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1739,Z6630,Z1739,Z1739⟩,(R Z2713 u124 124),Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3859,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,Z6014,Z1165,Z1165⟩,⟨Z1976,(R Z7261 u31 31),Z1976,Z1976⟩,Z2906⟩,⟨⟨(R u68 Z377 68),(R (R Z4666 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1341,Z6262,Z1341,Z1341⟩,⟨Z2221,Z7662,Z2221,Z2221⟩,Z3061⟩,⟨⟨(R u78 Z635 78),(R Z5471 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1504 32),(R Z6490 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3359⟩,⟨⟨Z954,(R (R (R (R Z5771 u48 48) u106 106) u112 112) u124 124),Z954,Z954⟩,⟨Z1805,(R Z6688 u64 64),Z1805,Z1805⟩,(R u53 Z2734 53),Z3637⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6082,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2053 u39 39),(R Z7391 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z2930 121)⟩,⟨⟨Z436,(R Z5275 u106 106),Z436,Z436⟩,⟨Z1385,Z6322,Z1385,Z1385⟩,⟨Z2245,Z7724,Z2245,Z2245⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1597,Z6526,Z1597,Z1597⟩,Z2607,Z3489⟩,⟨⟨(R u4 Z987 4),(R (R Z5798 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z6907,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2753,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1039 53),(R (R Z5843 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7059 u31 31),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z250 u14 14),(R (R Z4487 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1276 121),(R Z6166 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z7502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z548 4),Z5335,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6398 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2322,(R (R Z7775 u31 31) u64 64),Z2322,Z2322⟩,Z3244⟩,⟨⟨(R u15 Z720 15),(R Z5666 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1703 65),(R Z6590 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2667,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,Z5966,Z1135,Z1135⟩,⟨Z1954,Z7228,Z1954,Z1954⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z4624 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1327,Z6226,Z1327,Z1327⟩,⟨Z2190,Z7644,Z2190,Z2190⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z587 68),Z5404,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1481,(R Z6457 u31 31),Z1481,Z1481⟩,(R u78 Z2394 78),Z3319⟩,⟨⟨Z905,(R Z5699 u124 124),Z905,Z905⟩,⟨(R Z1762 u106 106),Z6646,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2717 u124 124),Z3596⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3863,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1172,Z6030,Z1172,Z1172⟩,⟨(R u103 Z2010 103),Z7332,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2910⟩,⟨⟨(R u1 Z389 1),(R (R Z4671 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1362 u31 31),Z6286,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2225,(R Z7684 u64 64),Z2225,Z2225⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z680 78),(R (R Z5481 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6495,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3376⟩,⟨⟨Z966,(R Z5775 u106 106),Z966,Z966⟩,⟨(R u4 Z1822 4),(R Z6698 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2738 117),Z3645⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3885,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1233 u96 96),(R Z6098 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2059 103),Z7429,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2935 121)⟩,⟨⟨Z464,(R (R Z5292 u48 48) u112 112),Z464,Z464⟩,⟨Z1390,Z6338,Z1390,Z1390⟩,⟨Z2266,(R Z7736 u31 31),Z2266,Z2266⟩,Z3183⟩,⟨⟨(R u78 Z696 78),(R (R Z5552 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6532 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2613,Z3501⟩,⟨⟨(R u68 Z1002 68),Z5802,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R Z6945 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 (R u22 Z2757 22) 53),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5847 u48 48) u112 112) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z7109 u31 31),Z1924,Z1924⟩,(R u117 Z2833 117)⟩,⟨⟨Z281,(R (R (R Z4562 u48 48) u106 106) u112 112),Z281,Z281⟩,⟨Z1288,Z6178,Z1288,Z1288⟩,⟨Z2143,Z7568,Z2143,Z2143⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z557 4),(R (R Z5379 u106 106) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6418,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2344,(R (R Z7790 u31 31) u64 64),Z2344,Z2344⟩,Z3256⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5670 u106 106),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1718,(R (R Z6600 u31 31) u64 64),Z1718,Z1718⟩,Z2677,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1153 u31 31),Z5982,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1965,Z7238,Z1965,Z1965⟩,Z2893⟩,⟨⟨(R u4 Z353 4),(R (R Z4656 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1333,Z6238,Z1333,Z1333⟩,⟨Z2196,Z7648,Z2196,Z2196⟩,(R u121 Z3036 121)⟩,⟨⟨Z599,(R Z5412 u124 124),Z599,Z599⟩,⟨Z1495,Z6470,Z1495,Z1495⟩,(R u15 Z2414 15),Z3337⟩,⟨⟨(R Z915 u86 86),(R Z5757 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1773,Z6666,Z1773,Z1773⟩,(R u53 Z2723 53),Z3616⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,Z6046,Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z7343,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5201 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,Z6298,Z1368,Z1368⟩,⟨Z2233,Z7693,Z2233,Z2233⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5491 u48 48) u112 112) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1532 78),Z6506,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2576,Z3413⟩,⟨⟨Z970,(R (R Z5780 u106 106) u124 124),Z970,Z970⟩,⟨(R u4 Z1831 4),(R Z6710 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2744 117),Z3675⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4286 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1242 57),Z6114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R Z7435 u31 31),Z2072,Z2072⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z490 u106 106),(R (R Z5297 u48 48) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,Z6354,Z1394,Z1394⟩,⟨(R (R Z2290 u106 106) u112 112),Z7743,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3205⟩,⟨⟨(R u78 Z700 78),(R (R Z5566 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1620 32),Z6546,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2635,Z3528⟩,⟨⟨(R u68 Z1010 68),Z5816,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1865,Z6979,Z1865,Z1865⟩,(R u53 Z2761 53),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1087 22),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1933,(R Z7127 u64 64),Z1933,Z1933⟩,(R u117 Z2843 117)⟩,⟨⟨(R u103 Z323 103),(R (R Z4580 u106 106) u124 124),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1305,Z6194,Z1305,Z1305⟩,⟨Z2152,(R Z7626 u64 64),Z2152,Z2152⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z5390 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u31 31),Z6434,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2348,(R Z7826 u64 64),Z2348,Z2348⟩,Z3263⟩,⟨⟨(R u65 Z843 65),(R (R Z5688 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6614,Z1734,Z1734⟩,Z2690,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3840,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1158,Z5998,Z1158,Z1158⟩,⟨Z1972,(R Z7248 u31 31),Z1972,Z1972⟩,Z2902⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4661 u48 48) u112 112) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,Z6249,Z1337,Z1337⟩,⟨Z2212,(R Z7655 u31 31),Z2212,Z2212⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5466 u48 48) u106 106) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z6481,Z1499,Z1499⟩,Z2439,Z3352⟩,⟨⟨Z940,(R (R Z5765 u106 106) u124 124),Z940,Z940⟩,⟨(R Z1790 u39 39),Z6678,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2728 53),Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1191 32),Z6062,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2029 103),(R Z7353 u31 31),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z427 65),Z5254,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z6306,Z1375,Z1375⟩,⟨Z2239,(R (R Z7704 u31 31) u64 64),Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z688 78),(R Z5496 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6515,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2598,Z3422⟩,⟨⟨(R u4 Z980 4),(R (R Z5786 u106 106) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z6847 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2749 117),Z3696⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4342 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1253 57),Z6130,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),(R Z7444 u31 31),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2944 121)⟩,⟨⟨Z522,Z5312,Z522,Z522⟩,⟨(R u32 Z1401 32),Z6370,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7753 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3209⟩,⟨⟨(R u15 Z706 15),(R (R Z5570 u48 48) u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6562,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,Z2648,Z3534⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1881 53),(R Z6992 u31 31),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2781 117),Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 (R u22 Z1033 22) 53),(R (R (R Z5840 u48 48) u112 112) u124 124),(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨(R u117 Z1905 117),(R Z7030 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2806⟩,⟨⟨Z228,(R (R Z4396 u48 48) u112 112),Z228,Z228⟩,⟨(R u121 Z1270 121),Z6154,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z7480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z544 u79 79),Z5326,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1422,Z6386,Z1422,Z1422⟩,⟨Z2319,(R Z7762 u64 64),Z2319,Z2319⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u15 Z714 15),(R Z5584 u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1692 65),(R Z6578 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2663,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1099 22),Z5954,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1945,Z7191,Z1945,Z1945⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R u4 Z340 4),(R (R Z4621 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,Z6214,Z1316,Z1316⟩,⟨Z2161,Z7641,Z2161,Z2161⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5401 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,Z6454,Z1475,Z1475⟩,Z2382,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u22 Z882 22),Z5693,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1744,Z6634,Z1744,Z1744⟩,(R Z2714 u124 124),Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3860,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1166,Z6018,Z1166,Z1166⟩,⟨(R u103 Z2005 103),(R (R Z7264 u31 31) u64 64),(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2907⟩,⟨⟨(R u68 Z378 68),(R (R Z4668 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1344,Z6270,Z1344,Z1344⟩,⟨Z2222,Z7678,Z2222,Z2222⟩,Z3072⟩,⟨⟨Z645,(R (R Z5474 u48 48) u112 112),Z645,Z645⟩,⟨(R u22 Z1505 22),(R Z6492 u64 64),(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u57 (R u53 Z2518 53) 57),Z3372⟩,⟨⟨Z958,(R (R (R Z5772 u48 48) u106 106) u112 112),Z958,Z958⟩,⟨(R u103 Z1808 103),Z6690,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2735 53),Z3641⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z6086,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R (R Z2054 u39 39) u48 48),Z7423,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,(R u121 Z2932 121)⟩,⟨⟨Z440,(R (R Z5278 u48 48) u112 112),Z440,Z440⟩,⟨Z1387,Z6326,Z1387,Z1387⟩,⟨Z2256,(R Z7726 u64 64),Z2256,Z2256⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z693 78),(R Z5547 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6529 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2608,Z3493⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z6934,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2754 53),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7070,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z263 78),(R (R Z4488 u48 48) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1277 121),(R Z6168 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),(R Z7522 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5356 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6402,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2325,(R (R Z7786 u31 31) u64 64),Z2325,Z2325⟩,Z3245⟩,⟨⟨(R u15 Z723 15),(R Z5667 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1706,(R Z6594 u31 31),Z1706,Z1706⟩,Z2668,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1150 u31 31),Z5970,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1961,(R Z7229 u31 31),Z1961,Z1961⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4649 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,(R Z6230 u64 64),Z1328,Z1328⟩,⟨Z2193,Z7645,Z2193,Z2193⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z589 68),(R Z5405 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1484,(R Z6458 u31 31),Z1484,Z1484⟩,(R (R Z2395 u106 106) u112 112),Z3321⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5754 u48 48) u106 106) u112 112),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1763 u106 106),(R Z6650 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2718 u124 124),Z3613⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3864,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1177,Z6034,Z1177,Z1177⟩,⟨(R u103 Z2012 103),Z7333,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2911⟩,⟨⟨(R u1 Z392 1),(R (R Z4672 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u31 31),(R Z6290 u64 64),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2226,(R Z7688 u31 31),Z2226,Z2226⟩,Z3076⟩,⟨⟨(R u78 Z681 78),(R (R Z5488 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1513 32),(R Z6497 u31 31),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3380⟩,⟨⟨Z967,(R (R Z5776 u106 106) u124 124),Z967,Z967⟩,⟨(R u4 Z1825 4),(R Z6700 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2740 117),Z3647⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3886,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6102,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u103 Z2062 103),Z7431,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z466 u14 14),(R (R Z5294 u48 48) u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1391,Z6342,Z1391,Z1391⟩,⟨(R Z2267 u48 48),(R Z7737 u31 31),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3196⟩,⟨⟨(R u78 Z697 78),Z5558,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6534 u31 31),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2620,Z3505⟩,⟨⟨(R u68 Z1004 68),(R Z5804 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1862 68),Z6971,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2758 53),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z5848 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z7113,Z1925,Z1925⟩,(R u117 Z2834 117)⟩,⟨⟨(R u15 Z289 15),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1299,Z6182,Z1299,Z1299⟩,⟨Z2147,Z7576,Z2147,Z2147⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z560 4),(R Z5380 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6422,Z1447,Z1447⟩,⟨Z2345,(R (R Z7793 u31 31) u64 64),Z2345,Z2345⟩,Z3258⟩,⟨⟨(R u1 Z814 1),(R (R Z5673 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z6602,Z1723,Z1723⟩,Z2680,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3833,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1154 u31 31),Z5986,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1966,(R Z7239 u31 31),Z1966,Z1966⟩,Z2897⟩,⟨⟨(R u68 Z361 68),(R (R Z4657 u48 48) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,Z6242,Z1334,Z1334⟩,⟨Z2198,Z7649,Z2198,Z2198⟩,(R u121 Z3037 121)⟩,⟨⟨(R u15 Z611 15),(R (R Z5424 u48 48) u112 112),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1496,Z6474,Z1496,Z1496⟩,(R u15 Z2417 15),Z3339⟩,⟨⟨Z917,(R (R Z5758 u106 106) u124 124),Z917,Z917⟩,⟨(R Z1787 u39 39),(R Z6670 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2724 53),Z3617⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1182,Z6050,Z1182,Z1182⟩,⟨(R u103 Z2024 103),(R Z7344 u31 31),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z5215 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z6301,Z1372,Z1372⟩,⟨Z2236,Z7694,Z2236,Z2236⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z685 78),(R (R Z5492 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1533,Z6510,Z1533,Z1533⟩,Z2581,Z3415⟩,⟨⟨(R u4 Z973 4),(R (R Z5783 u106 106) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),(R Z6730 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2745 117),Z3690⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4287 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u112 112),Z7439,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2940 121)⟩,⟨⟨Z493,Z5299,Z493,Z493⟩,⟨(R u32 Z1395 32),Z6358,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7744,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3206⟩,⟨⟨(R u78 Z701 78),(R (R Z5567 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1623 32),Z6549,(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2639,Z3530⟩,⟨⟨(R u68 Z1012 68),(R (R Z5817 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1871,Z6982,Z1871,Z1871⟩,(R u53 (R u22 Z2762 22) 53),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1088 22),(R (R Z5852 u48 48) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1935,(R Z7136 u64 64),Z1935,Z1935⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R Z328 u79 79),(R (R Z4594 u48 48) u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,Z6202,Z1310,Z1310⟩,⟨Z2154,Z7633,Z2154,Z2154⟩,Z2999⟩,⟨⟨(R u4 Z566 4),(R (R Z5397 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u31 31),Z6442,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2353,(R Z7845 u64 64),Z2353,Z2353⟩,Z3292⟩,⟨⟨Z859,(R (R Z5689 u48 48) u112 112),Z859,Z859⟩,⟨Z1735,Z6618,Z1735,Z1735⟩,Z2692,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1160,Z6002,Z1160,Z1160⟩,⟨Z1973,Z7252,Z1973,Z1973⟩,Z2903⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,Z6250,Z1338,Z1338⟩,⟨Z2213,(R Z7656 u31 31),Z2213,Z2213⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z632 78),(R Z5467 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z6482,Z1500,Z1500⟩,(R u103 Z2441 103),Z3353⟩,⟨⟨Z941,(R (R (R Z5768 u48 48) u106 106) u112 112),Z941,Z941⟩,⟨(R u103 Z1796 103),Z6682,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2729 53),Z3632⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3878,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z6070,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2030,(R Z7361 u64 64),Z2030,Z2030⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5270 u48 48) u106 106) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,Z6310,Z1376,Z1376⟩,⟨Z2240,Z7708,Z2240,Z2240⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z689 78),(R Z5500 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1590,Z6517,Z1590,Z1590⟩,Z2600,Z3424⟩,⟨⟨(R u4 Z982 4),(R (R Z5789 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),(R (R Z6855 u31 31) u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2750 117),Z3707⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4343 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),Z6138,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),Z7450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨Z529,(R Z5317 u106 106),Z529,Z529⟩,⟨(R u32 Z1407 32),Z6374,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2295,Z7754,Z2295,Z2295⟩,Z3211⟩,⟨⟨(R u15 Z707 15),(R (R Z5571 u48 48) u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6565 u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,Z2649,Z3536⟩,⟨⟨Z1018,(R (R Z5821 u48 48) u112 112),Z1018,Z1018⟩,⟨(R u53 Z1888 53),Z6998,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2782 117),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1036 53),(R (R Z5841 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1907 117),Z7041,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u22 Z238 22),(R (R Z4485 u48 48) u112 112),(R u22 Z238 22),(R u22 Z238 22)⟩,⟨(R u121 Z1271 121),Z6158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z7482 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z545 u79 79),(R Z5330 u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,Z6390,Z1423,Z1423⟩,⟨Z2320,(R Z7765 u64 64),Z2320,Z2320⟩,(R Z3237 u31 31)⟩,⟨⟨(R u15 Z716 15),(R Z5663 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),(R Z6581 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,Z3559⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1100 22),Z5958,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1949,Z7192,Z1949,Z1949⟩,Z2859⟩,⟨⟨(R u4 Z341 4),(R (R Z4622 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z6218,Z1325,Z1325⟩,⟨Z2162,(R Z7642 u64 64),Z2162,Z2162⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z5402 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,Z6455,Z1476,Z1476⟩,(R u78 Z2383 78),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨Z888,Z5694,Z888,Z888⟩,⟨(R Z1760 u106 106),Z6638,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2715,Z3594⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3861,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1167,Z6022,Z1167,Z1167⟩,⟨(R u103 Z2007 103),(R Z7286 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2908⟩,⟨⟨(R u68 Z379 68),(R (R Z4669 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,Z6274,Z1349,Z1349⟩,⟨Z2223,Z7679,Z2223,Z2223⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z651 u79 79),(R Z5478 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1507,Z6493,Z1507,Z1507⟩,(R u57 (R u53 Z2524 53) 57),Z3373⟩,⟨⟨Z961,(R (R (R Z5773 u48 48) u106 106) u112 112),Z961,Z961⟩,⟨Z1815,Z6694,Z1815,Z1815⟩,(R u53 Z2736 53),Z3642⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3883,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u86 86),Z6090,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2055 u39 39) u48 48),Z7424,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z461 u14 14),(R (R Z5285 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1388,Z6330,Z1388,Z1388⟩,⟨Z2258,(R Z7729 u64 64),Z2258,Z2258⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z694 78),(R (R Z5548 u106 106) u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1601 u96 96),(R Z6530 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2610,Z3498⟩,⟨⟨(R u4 Z990 4),(R (R Z5800 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1857 68),Z6935,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2755 53),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),(R (R Z5845 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),Z7107,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u78 Z269 78),Z4491,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),Z6170,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2137,(R Z7566 u64 64),Z2137,Z2137⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5375 u48 48) u106 106) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1444 u124 124),Z6406,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2334,(R Z7787 u31 31),Z2334,Z2334⟩,Z3246⟩,⟨⟨Z758,(R Z5668 u106 106),Z758,Z758⟩,⟨Z1712,(R (R Z6597 u31 31) u64 64),Z1712,Z1712⟩,Z2670,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1151 u31 31),Z5974,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1962,Z7233,Z1962,Z1962⟩,(R Z2885 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z4651 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,(R Z6232 u64 64),Z1329,Z1329⟩,⟨Z2194,Z7646,Z2194,Z2194⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z590 68),Z5408,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,Z6462,Z1485,Z1485⟩,Z2401,Z3323⟩,⟨⟨(R Z913 u86 86),(R Z5755 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1764 u106 106),Z6654,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2721 53),Z3614⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1178,Z6038,Z1178,Z1178⟩,⟨(R u103 Z2014 103),Z7338,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u1 Z395 1),Z4674,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u31 31),(R Z6292 u64 64),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2228,Z7689,Z2228,Z2228⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z682 78),(R (R Z5489 u48 48) u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z6498 u31 31),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3382⟩,⟨⟨Z968,(R Z5777 u106 106),Z968,Z968⟩,⟨(R u4 Z1827 4),Z6702,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2741 117),Z3649⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4276 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z6106,Z1235,Z1235⟩,⟨(R u103 Z2066 103),(R Z7433 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1392,(R Z6346 u64 64),Z1392,Z1392⟩,⟨(R Z2268 u48 48),(R Z7739 u31 31),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3198⟩,⟨⟨(R u78 Z698 78),(R (R Z5559 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1617 32),Z6538,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2623,Z3506⟩,⟨⟨(R u68 Z1006 68),(R Z5811 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z6972,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2759 53),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R (R Z5849 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1928,(R Z7117 u64 64),Z1928,Z1928⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4564 u48 48) u106 106) u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1300,Z6186,Z1300,Z1300⟩,⟨Z2149,Z7586,Z2149,Z2149⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z5383 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1453,Z6426,Z1453,Z1453⟩,⟨Z2346,(R (R Z7795 u31 31) u64 64),Z2346,Z2346⟩,Z3259⟩,⟨⟨(R u1 Z825 1),(R (R Z5680 u48 48) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,Z6606,Z1724,Z1724⟩,Z2681,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3835,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,Z5990,Z1156,Z1156⟩,⟨Z1968,Z7243,Z1968,Z1968⟩,Z2899⟩,⟨⟨(R u68 Z365 68),(R (R Z4658 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,Z6245,Z1335,Z1335⟩,⟨Z2207,Z7650,Z2207,Z2207⟩,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z613 15),Z5425,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1497,Z6477,Z1497,Z1497⟩,(R u15 Z2420 15),Z3341⟩,⟨⟨Z935,(R (R (R Z5761 u48 48) u106 106) u112 112),Z935,Z935⟩,⟨(R Z1788 u39 39),Z6674,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u53 Z2725 53),Z3618⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6054,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u103 Z2026 103),Z7348,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5228 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z6302,Z1373,Z1373⟩,⟨Z2237,(R Z7696 u64 64),Z2237,Z2237⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z686 78),(R (R Z5493 u48 48) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z6513,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2582,Z3417⟩,⟨⟨(R u4 Z976 4),(R Z5784 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z6819,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2747 117),Z3691⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4288 u48 48) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1250 57),Z6122,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z7441,Z2083,Z2083⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z512 15),Z5303,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1398,Z6362,Z1398,Z1398⟩,⟨(R (R Z2292 u106 106) u124 124),Z7745,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3207⟩,⟨⟨(R u78 Z702 78),(R (R Z5568 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6550,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,Z2646,Z3531⟩,⟨⟨(R u68 Z1013 68),(R (R Z5818 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1877 53),(R Z6983 u31 31),(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 (R u22 Z2763 22) 53),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1090 22),Z5855,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1937,(R (R Z7144 u31 31) u64 64),Z1937,Z1937⟩,(R u117 Z2845 117)⟩,⟨⟨Z334,(R (R Z4596 u48 48) u112 112),Z334,Z334⟩,⟨Z1311,Z6206,Z1311,Z1311⟩,⟨Z2157,Z7638,Z2157,Z2157⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z5398 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u31 31),(R Z6446 u64 64),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2354,(R Z7847 u64 64),Z2354,Z2354⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z864,(R (R (R Z5690 u48 48) u112 112) u124 124),Z864,Z864⟩,⟨Z1736,Z6622,Z1736,Z1736⟩,Z2693,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1161,Z6006,Z1161,Z1161⟩,⟨Z1974,Z7254,Z1974,Z1974⟩,Z2904⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4663 u48 48) u112 112) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,Z6254,Z1339,Z1339⟩,⟨Z2216,(R Z7658 u31 31),Z2216,Z2216⟩,(R Z3050 u124 124)⟩,⟨⟨(R u78 Z633 78),(R Z5468 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1501 32),Z6486,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u103 Z2444 103),Z3355⟩,⟨⟨Z942,(R (R (R Z5769 u48 48) u106 106) u112 112),Z942,Z942⟩,⟨(R u103 Z1802 103),(R Z6685 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2731 53),Z3633⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3879,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1215,Z6074,Z1215,Z1215⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z7365 u31 31),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z430 65),(R Z5273 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z6314 u31 31),Z1377,Z1377⟩,⟨Z2241,(R Z7711 u64 64),Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z690 78),(R (R Z5525 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1592,Z6518,Z1592,Z1592⟩,Z2601,Z3427⟩,⟨⟨(R u4 Z984 4),(R (R Z5796 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z6905,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2751 117),Z3708⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4344 u48 48) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1256,Z6142,Z1256,Z1256⟩,⟨(R u57 Z2100 57),(R Z7452 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2946⟩,⟨⟨Z535,(R (R Z5320 u48 48) u112 112),Z535,Z535⟩,⟨(R u32 Z1412 32),Z6378,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2299,(R Z7758 u64 64),Z2299,Z2299⟩,(R Z3232 u64 64)⟩,⟨⟨(R u15 Z709 15),Z5572,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1659,(R Z6566 u64 64),Z1659,Z1659⟩,Z2659,Z3538⟩,⟨⟨Z1023,(R (R Z5822 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z7000 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2784 117),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z5842 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7056,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u22 Z244 22),(R (R Z4486 u48 48) u112 112),(R u22 Z244 22),(R u22 Z244 22)⟩,⟨(R u121 Z1274 121),Z6162,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),(R Z7485 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z546,(R (R Z5333 u48 48) u112 112),Z546,Z546⟩,⟨(R Z1441 u96 96),Z6394,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z7768 u64 64),Z2321,Z2321⟩,Z3243⟩,⟨⟨(R u15 Z718 15),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1700 65),(R Z6586 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,Z3560⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z5962,Z1129,Z1129⟩,⟨Z1952,Z7227,Z1952,Z1952⟩,Z2878⟩,⟨⟨(R u4 Z345 4),(R (R Z4623 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,Z6222,Z1326,Z1326⟩,⟨Z2189,(R Z7643 u31 31),Z2189,Z2189⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z586 68),Z5403,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1479,Z6456,Z1479,Z1479⟩,(R u78 Z2384 78),Z3317⟩,⟨⟨Z899,(R Z5695 u124 124),Z899,Z899⟩,⟨Z1761,Z6642,Z1761,Z1761⟩,(R Z2716 u124 124),Z3595⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3862,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1169,(R Z6026 u64 64),Z1169,Z1169⟩,⟨(R u103 Z2008 103),Z7295,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2909⟩,⟨⟨Z387,(R (R Z4670 u48 48) u112 112),Z387,Z387⟩,⟨Z1351,Z6278,Z1351,Z1351⟩,⟨Z2224,(R Z7681 u64 64),Z2224,Z2224⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z679 78),Z5479,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u22 Z1509 22),Z6494,(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u121 (R u117 Z2538 117) 121),Z3375⟩,⟨⟨Z964,(R Z5774 u106 106),Z964,Z964⟩,⟨Z1818,(R Z6697 u64 64),Z1818,Z1818⟩,(R u117 Z2737 117),Z3644⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3884,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6094,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2056 u48 48),(R Z7425 u31 31),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z462 u14 14),Z5288,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1389,Z6334,Z1389,Z1389⟩,⟨(R Z2264 u48 48),(R Z7733 u31 31),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z695 78),(R Z5549 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6531 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2611,Z3500⟩,⟨⟨(R u68 Z999 68),(R (R Z5801 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),Z6936,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2756 53),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),(R (R Z5846 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1917 117),Z7108,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2821 53)⟩,⟨⟨(R Z277 u86 86),(R (R (R Z4561 u48 48) u106 106) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1280 121),Z6174,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z7567,Z2140,Z2140⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z555 4),(R Z5376 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6414 u31 31),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2342,(R Z7788 u31 31),Z2342,Z2342⟩,Z3247⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5669 u106 106) u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1717,(R (R Z6598 u31 31) u64 64),Z1717,Z1717⟩,Z2671,Z3568⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1152,Z5978,Z1152,Z1152⟩,⟨Z1963,Z7235,Z1963,Z1963⟩,Z2891⟩,⟨⟨(R u4 Z352 4),(R (R Z4652 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,Z6234,Z1330,Z1330⟩,⟨Z2195,Z7647,Z2195,Z2195⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z592 68),(R Z5409 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1487,Z6466,Z1487,Z1487⟩,Z2413,Z3331⟩,⟨⟨Z914,(R Z5756 u106 106),Z914,Z914⟩,⟨Z1765,Z6658,Z1765,Z1765⟩,(R u53 Z2722 53),Z3615⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1179,Z6042,Z1179,Z1179⟩,⟨(R u103 Z2018 103),Z7340,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u31 31),Z6294,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2232,Z7692,Z2232,Z2232⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z683 78),(R (R Z5490 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u22 Z1518 22),Z6502,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2560,Z3412⟩,⟨⟨Z969,(R Z5779 u106 106),Z969,Z969⟩,⟨(R u4 Z1828 4),(R Z6708 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2742 117),Z3651⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4285 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1239 57),Z6110,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2068,Z7434,Z2068,Z2068⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5296 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,Z6350,Z1393,Z1393⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z7740 u31 31) u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3200⟩,⟨⟨(R u78 Z699 78),Z5564,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1618 32),Z6542,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2634,Z3527⟩,⟨⟨(R u68 Z1008 68),(R Z5815 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R Z6973 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 (R u22 Z2760 22) 53),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1084 22),(R (R (R Z5850 u48 48) u112 112) u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1929,(R Z7119 u31 31),Z1929,Z1929⟩,(R u117 Z2836 117)⟩,⟨⟨(R u103 Z317 103),(R (R Z4578 u106 106) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1302,Z6190,Z1302,Z1302⟩,⟨Z2151,Z7608,Z2151,Z2151⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z563 4),(R Z5387 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1464,Z6430,Z1464,Z1464⟩,⟨Z2347,Z7809,Z2347,Z2347⟩,Z3260⟩,⟨⟨(R u65 Z840 65),(R (R Z5687 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6610,Z1729,Z1729⟩,Z2683,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3837,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1157,(R Z5994 u31 31),Z1157,Z1157⟩,⟨Z1971,Z7245,Z1971,Z1971⟩,Z2900⟩,⟨⟨(R u68 Z366 68),(R (R Z4660 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,Z6246,Z1336,Z1336⟩,⟨Z2210,(R Z7651 u64 64),Z2210,Z2210⟩,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z615 15),(R (R Z5447 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,Z6478,Z1498,Z1498⟩,(R u103 Z2438 103),Z3351⟩,⟨⟨Z938,(R Z5762 u106 106),Z938,Z938⟩,⟨Z1789,Z6677,Z1789,Z1789⟩,(R u53 Z2726 53),Z3619⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u22 Z1186 22),Z6058,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u103 Z2027 103),(R Z7352 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5251 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z6305,Z1374,Z1374⟩,⟨Z2238,(R Z7701 u31 31),Z2238,Z2238⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z687 78),Z5494,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1545 78),Z6514,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2585,Z3420⟩,⟨⟨(R u4 Z978 4),(R Z5785 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z6821,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2748 117),Z3692⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4341 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1251 57),Z6126,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2086 57),(R Z7443 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2943 121)⟩,⟨⟨Z517,Z5308,Z517,Z517⟩,⟨(R u32 Z1400 32),(R Z6366 u31 31),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7747 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3208⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6554,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,Z2647,Z3533⟩,⟨⟨(R u68 Z1015 68),(R (R Z5819 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6989,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2780 117),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1093 22),Z5864,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1939,Z7176,Z1939,Z1939⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u4 Z335 4),Z4600,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1314,Z6210,Z1314,Z1314⟩,⟨Z2159,Z7639,Z2159,Z2159⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5399 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,Z6450,Z1472,Z1472⟩,Z2356,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u22 Z875 22),(R (R Z5691 u48 48) u112 112),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1738,(R Z6626 u64 64),Z1738,Z1738⟩,Z2695,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3858,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,Z6010,Z1163,Z1163⟩,⟨Z1975,(R Z7256 u64 64),Z1975,Z1975⟩,Z2905⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4664 u48 48) u112 112) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R Z6258 u31 31),Z1340,Z1340⟩,⟨Z2220,(R (R Z7659 u31 31) u64 64),Z2220,Z2220⟩,Z3060⟩,⟨⟨(R u78 Z634 78),(R (R Z5470 u106 106) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z6489 u64 64),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,(R (R Z2450 u79 79) u112 112),Z3357⟩,⟨⟨Z952,(R (R (R Z5770 u48 48) u106 106) u112 112),Z952,Z952⟩,⟨(R u103 Z1803 103),(R Z6686 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2732 53),Z3635⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1218,Z6078,Z1218,Z1218⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z7369 u31 31) u64 64),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5274 u106 106) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z6318,Z1384,Z1384⟩,⟨Z2242,Z7723,Z2242,Z2242⟩,Z3158⟩,⟨⟨(R u78 Z691 78),Z5528,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1594,Z6519,Z1594,Z1594⟩,Z2602,Z3430⟩,⟨⟨(R u4 Z986 4),(R (R Z5797 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1851 68),Z6906,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2752 117),Z3710⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4393 u48 48) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1265 121),Z6146,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2102 57),(R Z7457 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z540 u79 79),Z5323,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1413 32),Z6382,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2316,Z7759,Z2316,Z2316⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u15 Z710 15),Z5582,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),(R Z6568 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2660,Z3539⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z5838 u48 48) u112 112),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7005 u31 31),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2785 117),Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34011 ok34011)
