import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s26218 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126450682658821) (lf 1153022671488221232) (lf 90119)) (node (lf 3288670247) (lf 1080990365010231398) (lf 3288670247) (lf 3288670247)) (node (lf 16443482261) (lf 981902372551442510) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 999876089398935564) (lf 8121147495) (lf 8121147495))) (node (node (lf 1138699) (lf 126450682773509) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 119855089664044) (lf 11879702697) (lf 11879702697)) (node (lf 8389369933) (lf 131949449314404) (lf 8389369933) (lf 8389369933)) (node (lf 3260685) (lf 7969714097152671875092) (lf 3260685) (lf 3260685))) (node (node (lf 12013756563) (lf 1144031961552699399) (lf 12013756563) (lf 12013756563)) (node (lf 1515697) (lf 95665834098734) (lf 1515697) (lf 1515697)) (node (lf 66527500755045) (lf 1022418280818081818) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 8117360108436166410262) (lf 3195205) (lf 3195205))) (node (node (lf 10805747853) (lf 10604216364) (lf 10805747853) (lf 10805747853)) (node (lf 14698520779) (lf 6711525434) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 1130525564609478712) (lf 8523751535) (lf 8523751535)) (node (lf 3506553) (lf 8191183119025716002848) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1204363) (lf 95661404307463) (lf 1153043562209460272) (lf 1204363)) (node (lf 12416589993) (lf 1035923578652311596) (lf 12416589993) (lf 12416589993)) (node (lf 103367511432038389123694614) (lf 8322318414) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496543863466164312) (lf 6051207674188580175886) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9887797105876965343236) (lf 112156897542151) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387172460663029780) (lf 139646433460268) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 140202699612375) (lf 124805308178464) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162395) (lf 7231916391796985692180) (lf 3162395) (lf 3162395))) (node (node (lf 118208171532435) (lf 131950321729636) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 918834387863830582) (lf 13624729795) (lf 13624729795)) (node (lf 131957033582792) (lf 124805307678752) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424599) (lf 1153040261929697302) (lf 3424599) (lf 3424599))) (node (node (lf 122606218076311) (lf 100066162147382) (lf 122606218076311) (lf 122606218076311)) (node (lf 990904631520952460) (lf 119855089664058) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161841) (lf 140752723689542) (lf 7584161841) (lf 7584161841)) (node (lf 3539327) (lf 8191345248612301635616) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 95665565057031) (lf 140750776483902) (lf 1105927)) (node (lf 26941055082509) (lf 117653516009516) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 9371927891819419615318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7305658328797149446158) (lf 2089087) (lf 2089087))) (node (node (lf 783713206178758790) (lf 117656804573262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957911) (lf 7896125293534955274286) (lf 101717107957911) (lf 101717107957911)) (node (lf 761889) (lf 1022405085873045518) (lf 761889) (lf 761889)) (node (lf 3522861) (lf 8191327227616722354196) (lf 3522861) (lf 3522861))) (node (node (lf 5972959257) (lf 126452897906790) (lf 5972959257) (lf 5972959257)) (node (lf 98531217821732469624815622) (lf 9371909859828724056118) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 614443) (lf 140754333990944) (lf 614443) (lf 614443)) (node (lf 3391845) (lf 8560117997202043240474) (lf 3391845) (lf 3391845))) (node (node (lf 87650737709102135901454371) (lf 112160789872716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 647185) (lf 963882476215320652) (lf 647185) (lf 647185)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515)) (node (lf 10604290126) (lf 140748494716964) (lf 10604290126) (lf 10604290126)))) (node (node (node (lf 79791760605869320014184452) (lf 1080963975187660854) (lf 8560280150977884684358) (lf 79791760605869320014184452)) (node (lf 131403384938639) (lf 6711525420) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232909905947) (lf 119854821310554) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 1153043559927758862) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 8322138119) (lf 11879456909) (lf 11879456909)) (node (lf 8120639529) (lf 9371909855430677545006) (lf 8120639529) (lf 8120639529)) (node (lf 108203214782563847118798918) (lf 1130525562193559572) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 8117288050842128351254) (lf 3211577) (lf 3211577))) (node (node (lf 10671579283) (lf 139646433427463) (lf 10671579283) (lf 10671579283)) (node (lf 729161) (lf 1080963974449463350) (lf 729161) (lf 729161)) (node (lf 9224444023323630321834) (lf 1022438072832983078) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3285391) (lf 1153011675298037792) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196643) (lf 139648580960334) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698602707) (lf 981896877275037772) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 6493974566855176880140) (lf 2023603) (lf 2023603)) (node (lf 10604306556) (lf 990883183661137958) (lf 10604306556) (lf 10604306556))))) (node (node (node (node (lf 548875) (lf 131948911886343) (lf 8117450194722365145136) (lf 548875)) (node (lf 3825541157) (lf 131951999516784) (lf 3825541157) (lf 3825541157)) (node (lf 1098999269854691476) (lf 117655797940302) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8523800663) (lf 8191246158425383026700) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885902347) (lf 8926462010) (lf 2885902347) (lf 2885902347)) (node (lf 16174686353) (lf 8053882924) (lf 16174686353) (lf 16174686353)) (node (lf 1810637) (lf 139646433427556) (lf 1810637) (lf 1810637)) (node (lf 3244303) (lf 1153009475469443092) (lf 3244303) (lf 3244303))) (node (node (lf 10268876947) (lf 1080983766262743130) (lf 10268876947) (lf 10268876947)) (node (lf 2105521) (lf 100060793094198) (lf 2105521) (lf 2105521)) (node (lf 66527500754985) (lf 1130525562596212762) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211591) (lf 7969822184643240591382) (lf 3211591) (lf 3211591))) (node (node (lf 14832377997) (lf 95668115456046) (lf 14832377997) (lf 14832377997)) (node (lf 981896882577490058) (lf 8322138170) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449927759) (lf 124807857881150) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 999887084515213344) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 95662746484743) (lf 1044936275599540280) (lf 1597587)) (node (lf 1400875) (lf 1144009971319816236) (lf 1400875) (lf 1400875)) (node (lf 135804653084887) (lf 126452159529038) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024123) (lf 8191029986742780477454) (lf 1024123) (lf 1024123))) (node (node (lf 918813498284261508) (lf 1080976069681348684) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796951) (lf 819750797746552878) (lf 31339772796951) (lf 31339772796951)) (node (lf 139652943790294) (lf 1022405085738827788) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178785) (lf 7969822183543728963604) (lf 3178785) (lf 3178785))) (node (node (lf 7895918115861830975622) (lf 8053882887) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 55530505183301) (lf 100062269653046) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957033337000) (lf 1022425977802244128) (lf 131957033337000) (lf 131957033337000)) (node (lf 3359067) (lf 8560289131788860375062) (lf 3359067) (lf 3359067))) (node (node (lf 8191075032088930599054) (lf 100066162343990) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1062970472097415308) (lf 8322318394) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 1044959922616074328) (lf 141303419347177) (lf 141303419347177)) (node (lf 131950455947269) (lf 1153043561135718432) (lf 131950455947269) (lf 131950455947269)))) (node (node (node (lf 581639) (lf 1144009971790233646) (lf 1044957166320730174) (lf 581639)) (node (lf 11068532857727317475340) (lf 8053538860) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5973401673) (lf 117656066490454) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544365527102) (lf 1153018271159943182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473615) (lf 8926298190) (lf 3288473615) (lf 3288473615)) (node (lf 135801968320663) (lf 963865983540903982) (lf 135801968320663) (lf 135801968320663)) (node (lf 843875) (lf 1044959917650018318) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 1153042460818767892) (lf 3244337) (lf 3244337))) (node (node (lf 12416393367) (lf 131949717749765) (lf 12416393367) (lf 12416393367)) (node (lf 963880284776317062) (lf 981884782378696758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 124805576114212) (lf 2056429) (lf 2056429)) (node (lf 3408231) (lf 1044919782925123610) (lf 3408231) (lf 3408231))) (node (node (lf 12013854883) (lf 1035940075085283404) (lf 12013854883) (lf 12013854883)) (node (lf 925769) (lf 1080976068271784012) (lf 925769) (lf 925769)) (node (lf 811091) (lf 8117234002149041668108) (lf 811091) (lf 811091)) (node (lf 119857371365383) (lf 1153042461892509732) (lf 119857371365383) (lf 119857371365383)))) (node (node (node (lf 1646727) (lf 1144014369366392839) (lf 8191345279398627213400) (lf 1646727)) (node (lf 1071953480082866318) (lf 8322138156) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 104576584825608357357895706) (lf 1035947769116541018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 6493929535256949604372) (lf 3416479) (lf 3416479))) (node (node (lf 1812111379) (lf 139646433083399) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 981880384600621102) (lf 12416639129) (lf 12416639129)) (node (lf 131407277777095) (lf 1130491477466808342) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391803) (lf 6493992586751244533782) (lf 3391803) (lf 3391803))) (node (node (lf 14698111115) (lf 139646433460231) (lf 14698111115) (lf 14698111115)) (node (lf 14564270279) (lf 1144014369366966326) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 124806381420592) (lf 7584194637) (lf 7584194637)) (node (lf 3482023) (lf 7969741125347505913888) (lf 3482023) (lf 3482023))) (node (node (lf 127005875314855) (lf 117658348388438) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564352197) (lf 112158239916108) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 1153009474932572172) (lf 1859763) (lf 1859763)) (node (lf 95666437472300) (lf 8191237165519779430438) (lf 95666437472300) (lf 95666437472300))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8321859589) (lf 8560181059691454447664) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 139648580960376) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 1035947767908483150) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560289126291302236172) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 9060712506) (lf 13624254603) (lf 13624254603)) (node (lf 483379) (lf 126451891093548) (lf 483379) (lf 483379)) (node (lf 8523604059) (lf 9372026979807314968678) (lf 8523604059) (lf 8523604059)) (node (lf 3195157) (lf 8191093040436098662420) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 119855828107354) (lf 1237015) (lf 1237015)) (node (lf 17248428193) (lf 1080963973643714614) (lf 17248428193) (lf 17248428193)) (node (lf 66527500738633) (lf 1130493677161185312) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408207) (lf 990874387568115734) (lf 3408207) (lf 3408207))) (node (node (lf 1810581) (lf 95668115800110) (lf 1810581) (lf 1810581)) (node (lf 5167947789) (lf 1080981565829988410) (lf 5167947789) (lf 5167947789)) (node (lf 7449731119) (lf 1022438074846249028) (lf 7449731119) (lf 7449731119)) (node (lf 3506557) (lf 8560172043696106668064) (lf 3506557) (lf 3506557)))) (node (node (node (lf 106501) (lf 981880385338818606) (lf 8191327247407931654200) (lf 106501)) (node (lf 3020251147) (lf 963870381587218476) (lf 3020251147) (lf 3020251147)) (node (lf 122609976631447) (lf 1144046255204073550) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 6493974567954688507918) (lf 2089211) (lf 2089211))) (node (node (lf 9961593105863934074886) (lf 112159246712908) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 31339772698647) (lf 963865983540740142) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376104025) (lf 1022418279878557708) (lf 6376104025) (lf 6376104025)) (node (lf 3457315) (lf 999880487445446676) (lf 3457315) (lf 3457315))) (node (node (lf 1677910037) (lf 1080990363332509798) (lf 1677910037) (lf 1677910037)) (node (lf 13490495683) (lf 100063880265782) (lf 13490495683) (lf 13490495683)) (node (lf 893003) (lf 1130522264463933472) (lf 893003) (lf 893003)) (node (lf 3490139) (lf 8560009910810986151962) (lf 3490139) (lf 3490139))) (node (node (lf 999886538786652302) (lf 117658348077114) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 6375989263) (lf 126452159529018) (lf 6375989263) (lf 6375989263)) (node (lf 9445818464107210014896) (lf 1044959922884509788) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 95668115922990) (lf 8117360116132747804708) (lf 95668115922990) (lf 95668115922990)))) (node (node (node (lf 1630343) (lf 918834388467810358) (lf 8560181070686570725444) (lf 1630343)) (node (lf 34637904994319) (lf 963882476215304236) (lf 34637904994319) (lf 34637904994319)) (node (lf 8120901657) (lf 1035945570361720918) (lf 8120901657) (lf 8120901657)) (node (lf 141304358887647) (lf 140747018321934) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 139277) (lf 131950321729614) (lf 139277) (lf 139277)) (node (lf 1107986675685179542) (lf 1080959575597367342) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1859779) (lf 1022405086275698708) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 8559982887014198624278) (lf 3375413) (lf 3375413))) (node (node (lf 14563942553) (lf 1144046255673950320) (lf 14563942553) (lf 14563942553)) (node (lf 1035945575395639430) (lf 1080963973644058678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056431) (lf 1022438072698765348) (lf 2056431) (lf 2056431)) (node (lf 3228009) (lf 1153040262198132762) (lf 3228009) (lf 3228009))) (node (node (lf 92370051022980) (lf 1144026466142371916) (lf 92370051022980) (lf 92370051022980)) (node (lf 6107619411) (lf 963882477154910284) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 5903633720499123699724) (lf 2023669) (lf 2023669)) (node (lf 126454441500774) (lf 8117360117232259432486) (lf 126454441500774) (lf 126454441500774)))) (node (node (node (lf 1646725) (lf 5234966533) (lf 8560289170271767347292) (lf 1646725)) (node (lf 62125695688749) (lf 1035945568885194796) (lf 62125695688749) (lf 62125695688749)) (node (lf 9224371956933029675162) (lf 1080983765658763354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 8559964871516177481748) (lf 3211529) (lf 3211529))) (node (node (lf 3422740499) (lf 1035945571099918422) (lf 3422740499) (lf 3422740499)) (node (lf 11585104749883086422042) (lf 95665565499438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805189808295) (lf 1022424877619511318) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 8560027923010472411158) (lf 3522875) (lf 3522875))) (node (node (lf 1319067) (lf 10603675692) (lf 1319067) (lf 1319067)) (node (lf 15638143177) (lf 112156897542202) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613)) (node (lf 3473779) (lf 7231916398394055458848) (lf 3473779) (lf 3473779))) (node (node (lf 127005875364007) (lf 1080983767940464730) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584277) (lf 1035940072535146572) (lf 14161584277) (lf 14161584277)) (node (lf 8389599349) (lf 7231916387398939181068) (lf 8389599349) (lf 8389599349)) (node (lf 8925954092) (lf 8191345251910836518950) (lf 8925954092) (lf 8925954092))))) (node (node (node (node (lf 1138823) (lf 139646432804871) (lf 1153040263674527792) (lf 1138823)) (node (lf 15637749927) (lf 95662746484780) (lf 15637749927) (lf 15637749927)) (node (lf 103367511432038939215151174) (lf 1144034160575987790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 8191020979543525720078) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 112159112151116) (lf 11476885643) (lf 11476885643)) (node (lf 12282388627) (lf 131949717749804) (lf 12282388627) (lf 12282388627)) (node (lf 52232909938767) (lf 131949717815408) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211543) (lf 8191102047635353419796) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044238822162438) (lf 1144034160575987719) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5570601027) (lf 918834384776822838) (lf 5570601027) (lf 5570601027)) (node (lf 108807751488355205487591464) (lf 1130500274231050272) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211601) (lf 8560172038198548529174) (lf 3211601) (lf 3211601))) (node (node (lf 122606352326811) (lf 918834390145531958) (lf 122606352326811) (lf 122606352326811)) (node (lf 112713566560397) (lf 119853479051322) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439)) (node (lf 3408255) (lf 8117540257918819696672) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1155205) (lf 1035923580867362862) (lf 1153043562746331192) (lf 1155205)) (node (lf 3959775243) (lf 100063611633708) (lf 3959775243) (lf 3959775243)) (node (lf 135804116066455) (lf 981902373222563926) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 1153009475066789902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6420178585566483398790) (lf 1144026464464650316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 95665565155374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376071201) (lf 1022439170599796748) (lf 6376071201) (lf 6376071201)) (node (lf 3309863) (lf 8560172037099036901396) (lf 3309863) (lf 3309863))) (node (node (lf 2214797333) (lf 126452897874022) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 8486466144289054965814) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1130525562998865952) (lf 909387) (lf 909387)) (node (lf 3408225) (lf 7231916395095520575514) (lf 3408225) (lf 3408225))) (node (node (lf 10805829785) (lf 131951999451194) (lf 10805829785) (lf 10805829785)) (node (lf 7583948877) (lf 1144046255204073530) (lf 7583948877) (lf 7583948877)) (node (lf 1153054011597586608) (lf 140752723886174) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 112160790323276) (lf 8560118002699601379364) (lf 112160790323276) (lf 112160790323276)))) (node (node (node (lf 598023) (lf 981884783385329718) (lf 1153049061109858372) (lf 598023)) (node (lf 97318524510351) (lf 112158508154924) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311374549144) (lf 117656066654294) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153061709118554334) (lf 8191327224318187470862) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 9731956877) (lf 8053702663) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 8043744282121173909550) (lf 3825655833) (lf 3825655833)) (node (lf 107598678076773038304280612) (lf 1022424877485293588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031))) (node (node (lf 50031738707987) (lf 8926494840) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973286983) (lf 8855473083357955145782) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 124805710331942) (lf 1859755) (lf 1859755)) (node (lf 3391851) (lf 1153049058291286042) (lf 3391851) (lf 3391851))) (node (node (lf 30239724199971) (lf 126454441230414) (lf 30239724199971) (lf 30239724199971)) (node (lf 1761491) (lf 9371909871923351961676) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 8191029985643268849676) (lf 2007219) (lf 2007219)) (node (lf 10604306552) (lf 8191183122324250886182) (lf 10604306552) (lf 10604306552)))) (node (node (node (lf 1384601) (lf 117656804573242) (lf 1384601) (lf 1384601)) (node (lf 91882494582086001678942224) (lf 1144031961552699436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1810525) (lf 1144034160576266330) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 12013707411) (lf 117656804851798) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705583) (lf 1035923579860729902) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 1022439171270885398) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277119) (lf 1153012774138593302) (lf 3277119) (lf 3277119))) (node (node (lf 14832328853) (lf 10604019756) (lf 14832328853) (lf 14832328853)) (node (lf 6107553867) (lf 112158508154938) (lf 6107553867) (lf 6107553867)) (node (lf 16175177933) (lf 1022424879901212728) (lf 16175177933) (lf 16175177933)) (node (lf 3408249) (lf 8560081971703559094304) (lf 3408249) (lf 3408249))) (node (node (lf 8486322024707362447494) (lf 131951999451236) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16443449541) (lf 9372026965513663807564) (lf 16443449541) (lf 16443449541)) (node (lf 1024117) (lf 8117396131735627300876) (lf 1024117) (lf 1024117)) (node (lf 8926117932) (lf 7231952435987167510576) (lf 8926117932) (lf 8926117932)))))) (node (node (node (node (node (lf 155655) (lf 126450682658823) (lf 990888681219276848) (lf 155655)) (node (lf 3825541159) (lf 126454441377894) (lf 3825541159) (lf 3825541159)) (node (lf 16443285653) (lf 117654455763022) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 140746884104204) (lf 8121147479) (lf 8121147479))) (node (node (lf 1006739467) (lf 126450682773511) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 1144034160575987756) (lf 11879702673) (lf 11879702673)) (node (lf 14832853197) (lf 131949717749860) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 8117288049742616723476) (lf 3326221) (lf 3326221))) (node (node (lf 7748434236364146507923) (lf 1144031962157006934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515681) (lf 1144009971320422446) (lf 1515681) (lf 1515681)) (node (lf 57731273498665) (lf 1022424877887946778) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227973) (lf 8191147084731138834454) (lf 3227973) (lf 3227973))) (node (node (lf 1319061) (lf 139648580960300) (lf 1319061) (lf 1319061)) (node (lf 13758980235) (lf 126450682937402) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 1044959920468590648) (lf 7584211023) (lf 7584211023)) (node (lf 3187075) (lf 8560118000500578123808) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 95666571788334) (lf 1153049059767681072) (lf 1335435)) (node (lf 15637815465) (lf 1080959575597105196) (lf 15637815465) (lf 15637815465)) (node (lf 122610110882003) (lf 139646433263694) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 6124994650483552600078) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887797121270329483268) (lf 112159246549068) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11363716797751540088852) (lf 819750794927980590) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 122610245099679) (lf 1022398488668962828) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195163) (lf 8117360107336654782484) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 131948912345095) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 131957033582760) (lf 137999447212064) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473751) (lf 8191345243114743496726) (lf 3473751) (lf 3473751))) (node (node (lf 122606218076303) (lf 1035927980457377846) (lf 122606218076303) (lf 122606218076303)) (node (lf 1062962225558880396) (lf 1144034160575987770) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 1022438076188426328) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 95666437472263) (lf 8560280130087163756576) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 122887) (lf 95666438111278) (lf 999917870841004094) (lf 122887)) (node (lf 59926672416781) (lf 119852807700524) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061472918) (lf 1035945568885309526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 8117315068041846112270) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 119852807864325) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8043699246124900122670) (lf 101717107859607) (lf 101717107859607)) (node (lf 729121) (lf 1130491476929937422) (lf 729121) (lf 729121)) (node (lf 3457327) (lf 1153040261795479572) (lf 3457327) (lf 3457327))) (node (node (lf 5973155865) (lf 1144040758115811430) (lf 5973155865) (lf 5973155865)) (node (lf 127007083520195) (lf 981884781036519478) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133264657432618) (lf 1022408385884373028) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424613) (lf 1153022670011826202) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 963882481047224396) (lf 11208532131) (lf 11208532131)) (node (lf 7583932489) (lf 981896874993238092) (lf 7583932489) (lf 7583932489)) (node (lf 974947) (lf 5903624713299868942348) (lf 974947) (lf 974947)) (node (lf 10603839495) (lf 8560172045895129923620) (lf 10603839495) (lf 10603839495)))) (node (node (node (lf 1187975) (lf 100064618840118) (lf 1153042464174211142) (lf 1187975)) (node (lf 792729753094504590) (lf 126450682937388) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 50033349713947) (lf 119855089746010) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 1153049057485979662) (lf 3195139) (lf 3195139))) (node (node (lf 792721505079378060) (lf 9060712526) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8120639513) (lf 8486484154289517969454) (lf 8120639513) (lf 8120639513)) (node (lf 108203214782563847118798886) (lf 140752723279892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 8191075027137100775446) (lf 3227961) (lf 3227961))) (node (node (lf 10671579275) (lf 139647037456504) (lf 10671579275) (lf 10671579275)) (node (lf 860233) (lf 9372026953419035902006) (lf 860233) (lf 860233)) (node (lf 1941613) (lf 1044959919260631078) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 6494001599448057430048) (lf 3375473) (lf 3375473))) (node (node (lf 100616656707747) (lf 1035945572643422294) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698569923) (lf 9371927886321861476428) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 6789122472035066576908) (lf 2056419) (lf 2056419)) (node (lf 139648581017726) (lf 999890383050096678) (lf 139648581017726) (lf 139648581017726))))) (node (node (node (node (lf 286739) (lf 131950455947308) (lf 8560172052492199690288) (lf 286739)) (node (lf 7046766629) (lf 131951999549552) (lf 7046766629) (lf 7046766629)) (node (lf 1098997070428668052) (lf 117656066375758) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8523800631) (lf 8191327223218675843084) (lf 8523800631) (lf 8523800631))) (node (node (lf 9597722763) (lf 9060679738) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 8322318380) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1826911) (lf 139646433460324) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 6493992585651732906004) (lf 3260687) (lf 3260687))) (node (node (lf 10268876947) (lf 1080983766396960858) (lf 10268876947) (lf 10268876947)) (node (lf 2105505) (lf 981884780365168694) (lf 2105505) (lf 2105505)) (node (lf 66528037642341) (lf 140752723329050) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 8117396137233185439766) (lf 3293511) (lf 3293511))) (node (node (lf 1810593) (lf 981880386882322478) (lf 1810593) (lf 1810593)) (node (lf 1679437) (lf 139646433083450) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 127558583386174) (lf 7449927727) (lf 7449927727)) (node (lf 3416479) (lf 1044923081460006944) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 95666571952174) (lf 140749836894264) (lf 1597603)) (node (lf 3154485291) (lf 100059450884140) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881943) (lf 1144040757645852750) (lf 122610110881943) (lf 122610110881943)) (node (lf 1040507) (lf 8559964868217642598414) (lf 1040507) (lf 1040507))) (node (node (lf 1171471) (lf 1080976068271767559) (lf 1171471) (lf 1171471)) (node (lf 34638441930791) (lf 819750798014988334) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610177982622) (lf 1130491476795719692) (lf 122610177982622) (lf 122610177982622)) (node (lf 3211553) (lf 8560117993903508357140) (lf 3211553) (lf 3211553))) (node (node (lf 7896026202252887867526) (lf 8926494820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11953832472922519257092) (lf 1035927976699084854) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909421) (lf 1130512368859136032) (lf 909421) (lf 909421)) (node (lf 3391835) (lf 1153043560464629782) (lf 3391835) (lf 3391835))) (node (node (lf 999887088878043286) (lf 1144014371514466358) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6375989323) (lf 139646433263674) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856689) (lf 140752723837016) (lf 132507057856689) (lf 132507057856689)) (node (lf 8926461959) (lf 1153049058693939232) (lf 8926461959) (lf 8926461959)))) (node (node (node (lf 1171591) (lf 1144009971319816199) (lf 140752387293246) (lf 1171591)) (node (lf 1433647) (lf 8321974316) (lf 1433647) (lf 1433647)) (node (lf 8120901719) (lf 1144031961552814166) (lf 8120901719) (lf 8120901719)) (node (lf 115457101795695841518534718) (lf 8560117990604973473806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 139279) (lf 126452763508814) (lf 139279) (lf 139279)) (node (lf 828762948696850582) (lf 981880382318821422) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 811075) (lf 140752723230734) (lf 811075) (lf 811075)) (node (lf 3260721) (lf 8560289130689348747284) (lf 3260721) (lf 3260721))) (node (node (lf 14563877015) (lf 131950321827952) (lf 14563877015) (lf 14563877015)) (node (lf 1035937878814244998) (lf 981884782647132214) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941707) (lf 1022424878559035428) (lf 1941707) (lf 1941707)) (node (lf 3424615) (lf 8560172040397571784730) (lf 3424615) (lf 3424615))) (node (node (lf 12013887651) (lf 1080976071359070284) (lf 12013887651) (lf 12013887651)) (node (lf 925713) (lf 112158239735884) (lf 925713) (lf 925713)) (node (lf 811059) (lf 8191020978444014092300) (lf 811059) (lf 811059)) (node (lf 119857371734106) (lf 1153043561404153892) (lf 119857371734106) (lf 119857371734106)))) (node (node (node (lf 1187973) (lf 1144014369970962486) (lf 8560280160873489334360) (lf 1187973)) (node (lf 1071953480082833550) (lf 139646433083436) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 104576584825607806998102042) (lf 1035947769384976474) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 6789077440436839301140) (lf 3514795) (lf 3514795))) (node (node (lf 3422724115) (lf 139647037456462) (lf 3422724115) (lf 3422724115)) (node (lf 101717040758936) (lf 9371927869829187059758) (lf 101717040758936) (lf 101717040758936)) (node (lf 135805324288167) (lf 1022407285433204758) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 6789140491931134230550) (lf 3440955) (lf 3440955))) (node (node (lf 981871590588432522) (lf 139647037456508) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15638012103) (lf 112155421147194) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 1022424879364341808) (lf 7584194605) (lf 7584194605)) (node (lf 3359091) (lf 8191102054232423186464) (lf 3359091) (lf 3359091))) (node (node (lf 100617059360931) (lf 1144031963700510806) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564352149) (lf 112158508351564) (lf 14564352149) (lf 14564352149)) (node (lf 1728691) (lf 7231862344203410636812) (lf 1728691) (lf 1728691)) (node (lf 95660598984711) (lf 8191246172719034187814) (lf 95660598984711) (lf 95660598984711))))) (node (node (node (node (lf 1138821) (lf 8926494764) (lf 1153030368069730352) (lf 1138821)) (node (lf 11342766245) (lf 139648580960380) (lf 11342766245) (lf 11342766245)) (node (lf 52232775720983) (lf 1080983764853276750) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 1153043559793541132) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403045515) (lf 139646903238714) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 126452159529004) (lf 3959873587) (lf 3959873587)) (node (lf 6376054863) (lf 126452159676518) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 8560027921910960783380) (lf 3277077) (lf 3277077))) (node (node (lf 10256632912558071889926) (lf 119855693922394) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140749837828256) (lf 100063611666486) (lf 140749837828256) (lf 140749837828256)) (node (lf 66527500738601) (lf 1022408385615937568) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440975) (lf 999881586957074454) (lf 3440975) (lf 3440975))) (node (node (lf 1810573) (lf 95668115832878) (lf 1810573) (lf 1810573)) (node (lf 6241755149) (lf 117655797940282) (lf 6241755149) (lf 6241755149)) (node (lf 16175194343) (lf 1130525565414785092) (lf 16175194343) (lf 16175194343)) (node (lf 3539325) (lf 8191246169420499304480) (lf 3539325) (lf 3539325)))) (node (node (node (lf 172037) (lf 95666437914670) (lf 1153040264211398712) (lf 172037)) (node (lf 3154468899) (lf 981884780365135916) (lf 3154468899) (lf 3154468899)) (node (lf 118211661586583) (lf 8322482254) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056411) (lf 6789122473134578204686) (lf 2056411) (lf 2056411))) (node (node (lf 87420906365067) (lf 112158508154885) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638307680279) (lf 981880382318657582) (lf 34638307680279) (lf 34638307680279)) (node (lf 778333) (lf 1022424876948422668) (lf 778333) (lf 778333)) (node (lf 3522851) (lf 1044916484390240276) (lf 3522851) (lf 3522851))) (node (node (lf 2214797335) (lf 1080990361923141639) (lf 2214797335) (lf 2214797335)) (node (lf 13758931139) (lf 1144014369366589494) (lf 13758931139) (lf 13758931139)) (node (lf 892971) (lf 1022438072430329888) (lf 892971) (lf 892971)) (node (lf 3539291) (lf 1153009475872096282) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 119857371365434) (lf 1318945) (lf 1318945)) (node (lf 100949364644899552838074382) (lf 1144040757645852730) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587504) (lf 140752723869788) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 100066161770503) (lf 8560081973902582349860) (lf 100066161770503) (lf 100066161770503)))) (node (node (node (lf 139271) (lf 100064484245558) (lf 8191327254005001420868) (lf 139271)) (node (lf 34637770711055) (lf 981896874993221676) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691900403601495359512) (lf 1080981566367072342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9445881521099734106334) (lf 1153029266276384782) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288604689) (lf 131948912164871) (lf 3288604689) (lf 3288604689)) (node (lf 1107986125593821334) (lf 95665565319214) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859747) (lf 1130491477332590612) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 1153006177068728342) (lf 3424565) (lf 3424565))) (node (node (lf 14564139161) (lf 1144046255204073479) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 100063612010550) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 1044959919126413348) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 8560280126788628873242) (lf 3309929) (lf 3309929))) (node (node (lf 11074289796) (lf 117658348077134) (lf 11074289796) (lf 11074289796)) (node (lf 5839151123) (lf 8855401037858544992332) (lf 5839151123) (lf 5839151123)) (node (lf 2056437) (lf 6051207673089068548108) (lf 2056437) (lf 2056437)) (node (lf 131951999623280) (lf 8191147093527231856678) (lf 131951999623280) (lf 131951999623280)))) (node (node (node (lf 1253521) (lf 8926117946) (lf 1153043565162250332) (lf 1253521)) (node (lf 62125695688745) (lf 1080981565829988396) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029609626) (lf 9372026973210245202010) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227913) (lf 1153003977911222292) (lf 3227913) (lf 3227913))) (node (node (lf 5570224147) (lf 1080981567239487574) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124557991190806554) (lf 95665833934894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394310) (lf 1022425977131155478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162431) (lf 7305658333195195957270) (lf 3162431) (lf 3162431))) (node (node (lf 14832378011) (lf 112160789856300) (lf 14832378011) (lf 14832378011)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 140752723509296) (lf 8389501005) (lf 8389501005)) (node (lf 3506547) (lf 7969786161343779700768) (lf 3506547) (lf 3506547))) (node (node (lf 6715398561535624495238) (lf 119857371643994) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832836805) (lf 1035940072803582028) (lf 14832836805) (lf 14832836805)) (node (lf 8121131109) (lf 8117360102938608271372) (lf 8121131109) (lf 8121131109)) (node (lf 3892674567) (lf 8560289140584953397286) (lf 3892674567) (lf 3892674567))))) (node (node (node (node (lf 1204359) (lf 819750798618968110) (lf 8191345257408394657840) (lf 1204359)) (node (lf 11879653541) (lf 963865983540641836) (lf 11879653541) (lf 11879653541)) (node (lf 103367511432038939215151126) (lf 126450683117646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 8559955861018387841038) (lf 16577781943) (lf 16577781943))) (node (node (lf 7453250302387237781643) (lf 112159246368844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067571941522) (lf 1144046255204073516) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451415) (lf 1144046255204139120) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 8560036929110215540756) (lf 3227927) (lf 3227927))) (node (node (lf 100615985504407) (lf 1144034161180262490) (lf 100615985504407) (lf 100615985504407)) (node (lf 5033746499) (lf 7896125297933001785398) (lf 5033746499) (lf 5033746499)) (node (lf 108807751488355205353373736) (lf 828750299010629664) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244369) (lf 1153029266813255702) (lf 3244369) (lf 3244369))) (node (node (lf 88521357582479) (lf 100066161967158) (lf 88521357582479) (lf 88521357582479)) (node (lf 121509793800333) (lf 1035947767908483130) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 1022438074980466758) (lf 16040911023) (lf 16040911023)) (node (lf 3441023) (lf 8191327234213792120864) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1220741) (lf 1080959575597105159) (lf 1153049060304551992) (lf 1220741)) (node (lf 11745452195) (lf 100063880069164) (lf 11745452195) (lf 11745452195)) (node (lf 9076798002144061571270) (lf 8486484176279750525014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756252) (lf 6789140487533087719438) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 711647915559436422) (lf 1144026463994478599) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104703966975552176150) (lf 95665833590830) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778273) (lf 1130525561656688652) (lf 778273) (lf 778273)) (node (lf 3375405) (lf 8191246162823429537812) (lf 3375405) (lf 3375405))) (node (node (lf 3825410069) (lf 126452159528965) (lf 3825410069) (lf 3825410069)) (node (lf 56630687948871) (lf 8855401025763917086774) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 1044959918857977888) (lf 909355) (lf 909355)) (node (lf 3490145) (lf 8560081968405024210970) (lf 3490145) (lf 3490145))) (node (node (lf 10805829777) (lf 10604183610) (lf 10805829777) (lf 10805829777)) (node (lf 647241) (lf 8322482234) (lf 647241) (lf 647241)) (node (lf 974965) (lf 140754334498910) (lf 974965) (lf 974965)) (node (lf 112160789856263) (lf 1153022670682914852) (lf 112160789856263) (lf 112160789856263)))) (node (node (node (lf 335889) (lf 100064484425782) (lf 8191327255104513048646) (lf 335889)) (node (lf 97318524477583) (lf 1144026463994478636) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794139) (lf 1144031961552978006) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 1153040261392826382) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805715087) (lf 9060679758) (lf 10805715087) (lf 10805715087)) (node (lf 8120639543) (lf 963865984480493614) (lf 8120639543) (lf 8120639543)) (node (lf 107598678076771388835266596) (lf 1022425976996937748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 6789122477532624715798) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707979) (lf 8322482183) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047028807) (lf 1035927977907241014) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 1022424878693253158) (lf 2056395) (lf 2056395)) (node (lf 3441003) (lf 6493992592248802672672) (lf 3441003) (lf 3441003))) (node (node (lf 56628540203047) (lf 131951999451214) (lf 56628540203047) (lf 56628540203047)) (node (lf 1794259) (lf 981896875664425036) (lf 1794259) (lf 1794259)) (node (lf 2056439) (lf 8559964867118130970636) (lf 2056439) (lf 2056439)) (node (lf 10604216325) (lf 8560118003799113007142) (lf 10604216325) (lf 10604216325)))) (node (node (node (lf 1646745) (lf 119855827861562) (lf 1646745) (lf 1646745)) (node (lf 11216124826914795126800) (lf 119853479051308) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6241869901) (lf 126451891093604) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 6789122476433113088020) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 117656670666838) (lf 10403111059) (lf 10403111059)) (node (lf 69823216672815) (lf 1035923580129165358) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 1130525562327777302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 6789194535126662774806) (lf 3350935) (lf 3350935))) (node (node (lf 1269901) (lf 126454441230380) (lf 1269901) (lf 1269901)) (node (lf 6107521091) (lf 1144026463994478650) (lf 6107521091) (lf 6107521091)) (node (lf 16108069068) (lf 1022435875017654328) (lf 16108069068) (lf 16108069068)) (node (lf 3424633) (lf 1153018272367902752) (lf 3424633) (lf 3424633))) (node (node (lf 8486322024707295297670) (lf 10604183652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564237461) (lf 112158508515404) (lf 14564237461) (lf 14564237461)) (node (lf 958565) (lf 8191183108030599725068) (lf 958565) (lf 958565)) (node (lf 119855693643820) (lf 8117396151526836600880) (lf 119855693643820) (lf 119855693643820)))))) (node (node (node (node (node (lf 548871) (lf 126452897726508) (lf 999895880608235568) (lf 548871)) (node (lf 7046766631) (lf 126454441410662) (lf 7046766631) (lf 7046766631)) (node (lf 1098999269854691524) (lf 1035945568885194830) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147447) (lf 8191237151226128269324) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812045835) (lf 131948912001031) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 126450683117612) (lf 16174686383) (lf 16174686383)) (node (lf 1810651) (lf 1144046255204073572) (lf 1810651) (lf 1810651)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 119855693725786) (lf 1220629) (lf 1220629)) (node (lf 2105529) (lf 1144009971320455214) (lf 2105529) (lf 2105529)) (node (lf 66528037642343) (lf 1022435873004388378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 8560081966206000955414) (lf 3342661) (lf 3342661))) (node (node (lf 14832378005) (lf 95668115292206) (lf 14832378005) (lf 14832378005)) (node (lf 14698504387) (lf 131948912164922) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 140752723574840) (lf 7584210991) (lf 7584210991)) (node (lf 3219847) (lf 1153022670414479392) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 918829990421299246) (lf 990893079265787960) (lf 1597579)) (node (lf 15637881001) (lf 95665565057068) (lf 15637881001) (lf 15637881001)) (node (lf 119311441748119) (lf 1080990361923141710) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466033208) (lf 6789077437138304417806) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 13758472331) (lf 1035940073407561804) (lf 13758472331) (lf 13758472331)) (node (lf 1387172460260261908) (lf 8043600166933097791534) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 140202699612319) (lf 1022399588180606988) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 8560081965106489327636) (lf 3244315) (lf 3244315))) (node (node (lf 118209782210711) (lf 131950455947364) (lf 118209782210711) (lf 118209782210711)) (node (lf 8338874188302428700867) (lf 963870381587415094) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108541313192) (lf 1022424878290599968) (lf 128108541313192) (lf 128108541313192)) (node (lf 3490135) (lf 8560280124589605617686) (lf 3490135) (lf 3490135))) (node (node (lf 122606218043535) (lf 1080963976731164726) (lf 122606218043535) (lf 122606218043535)) (node (lf 1062970472097464460) (lf 126450683117626) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 1022439175700070488) (lf 141303419363561) (lf 141303419363561)) (node (lf 100064618266629) (lf 1153042461624074272) (lf 100064618266629) (lf 100064618266629)))) (node (node (node (lf 188423) (lf 95665833492487) (lf 140751984590910) (lf 188423)) (node (lf 11068532859376786292772) (lf 126450682773548) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9076798001593970114710) (lf 1080981565830103126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 1153012773601722382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140973581) (lf 119855693643854) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 918829989548884014) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585318752055656480) (lf 1022424877082640398) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3178801) (lf 8191345242015231868948) (lf 3178801) (lf 3178801))) (node (node (lf 10268893333) (lf 1144040757645852679) (lf 10268893333) (lf 10268893333)) (node (lf 127008023060679) (lf 8486484158687564480566) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 1022413883442593828) (lf 1958125) (lf 1958125)) (node (lf 3457381) (lf 891797393312825370) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 981896879556739148) (lf 11476967587) (lf 11476967587)) (node (lf 925773) (lf 112156897558604) (lf 925773) (lf 925773)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931)) (node (lf 10604306510) (lf 8191246171619522560036) (lf 10604306510) (lf 10604306510)))) (node (node (node (lf 1253511) (lf 1144014369366392837) (lf 1153043563685855302) (lf 1253511)) (node (lf 1071953480082866342) (lf 131948912164908) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 104576584825608357357961290) (lf 1144034160576069722) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 5682272796012252938260) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 139646433083397) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 8855419035764380090414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 108203214755541699262988326) (lf 140754333892628) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277113) (lf 8560009908611962896406) (lf 3277113) (lf 3277113))) (node (node (lf 14698143899) (lf 139646433460229) (lf 14698143899) (lf 14698143899)) (node (lf 7047159881) (lf 100063880609846) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 140752723427366) (lf 7584194661) (lf 7584194661)) (node (lf 3408241) (lf 6789149504627947126816) (lf 3408241) (lf 3408241))) (node (node (lf 100617059377319) (lf 1080981568917209174) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698569875) (lf 1035940071327170636) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 8191075021639542636556) (lf 2056403) (lf 2056403)) (node (lf 139648580960263) (lf 1044926379994890278) (lf 139648580960263) (lf 139648580960263))))) (node (node (node (node (lf 548883) (lf 8926461996) (lf 1153029268558086192) (lf 548883)) (node (lf 3825606697) (lf 1144046257351671920) (lf 3825606697) (lf 3825606697)) (node (lf 1098999269451923604) (lf 1144031961552699470) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 1153040261258608652) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403029131) (lf 8926494778) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 139646433263660) (lf 1466419) (lf 1466419)) (node (lf 6376087639) (lf 1080990362460094566) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 6789140490831622602772) (lf 3293455) (lf 3293455))) (node (node (lf 1220755) (lf 119855693889626) (lf 1220755) (lf 1220755)) (node (lf 17248493745) (lf 100062269489206) (lf 17248493745) (lf 17248493745)) (node (lf 62129454227529) (lf 140754333941786) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342663) (lf 8560117995003019984918) (lf 3342663) (lf 3342663))) (node (node (lf 1220749) (lf 95668115636270) (lf 1220749) (lf 1220749)) (node (lf 42336231399437) (lf 981902372551442490) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 17181728830) (lf 8523735119) (lf 8523735119)) (node (lf 3441021) (lf 140748226281504) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7158066364012550996100) (lf 963865983540641799) (lf 8191246182614638837816) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 918834384642424876) (lf 3020251171) (lf 3020251171)) (node (lf 119311441649815) (lf 131949449314382) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 1153003977508569102) (lf 1007707) (lf 1007707))) (node (node (lf 9961448974183116652550) (lf 1080976069815566412) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638441930775) (lf 9371765740242601426990) (lf 34638441930775) (lf 34638441930775)) (node (lf 139652943790238) (lf 1022407284762116108) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244321) (lf 1153022669609173012) (lf 3244321) (lf 3244321))) (node (node (lf 7896026205551489900678) (lf 139646903238756) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11953940559313576148996) (lf 1080963973643878454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 893027) (lf 972865487086747680) (lf 893027) (lf 893027)) (node (lf 3440987) (lf 1153049058022850582) (lf 3440987) (lf 3440987))) (node (node (lf 999887088878043278) (lf 112160789856314) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 6375989319) (lf 1080990361923141690) (lf 6375989319) (lf 6375989319)) (node (lf 141303419314353) (lf 1022439175968505948) (lf 141303419314353) (lf 141303419314353)) (node (lf 10603560965) (lf 8191102056431446442020) (lf 10603560965) (lf 10603560965)))) (node (node (node (lf 1237127) (lf 1144009971924451374) (lf 140753058463806) (lf 1237127)) (node (lf 34637904994343) (lf 139646432919596) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973401625) (lf 8855473100950141190230) (lf 5973401625) (lf 5973401625)) (node (lf 141304358953199) (lf 1153022669206519822) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2214731789) (lf 126450682937351) (lf 2214731789) (lf 2214731789)) (node (lf 1107986675685277862) (lf 95664223141934) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 811043) (lf 140754333843470) (lf 811043) (lf 811043)) (node (lf 3309873) (lf 1153043560330412052) (lf 3309873) (lf 3309873))) (node (node (lf 12416393365) (lf 131949717749767) (lf 12416393365) (lf 12416393365)) (node (lf 8486466154191170060422) (lf 9371927874227233570870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941675) (lf 1022425978070679588) (lf 1941675) (lf 1941675)) (node (lf 3457383) (lf 8191246166121964421146) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 112160790216780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716463577138528272) (lf 112158508171340) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 679987) (lf 8559955859918876213260) (lf 679987) (lf 679987)) (node (lf 10604306532) (lf 1153049058962374692) (lf 10604306532) (lf 10604306532)))) (node (node (node (lf 1253509) (lf 112159112134714) (lf 1153042465382170712) (lf 1253509)) (node (lf 1071952929991475342) (lf 981902372551442476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610379350171) (lf 9371981937213971415130) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 675621312126959636) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 117656670470230) (lf 5570207763) (lf 5570207763)) (node (lf 34638576050203) (lf 1035923578652753966) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608413863) (lf 1022408384944848918) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 8117306065240637866006) (lf 3473723) (lf 3473723))) (node (node (lf 10805797013) (lf 95668115193900) (lf 10805797013) (lf 10805797013)) (node (lf 14564270277) (lf 963882476215304250) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 1022438073504071728) (lf 8389501029) (lf 8389501029)) (node (lf 3391859) (lf 8560036935707285307424) (lf 3391859) (lf 3391859))) (node (node (lf 127005338427555) (lf 119857371447386) (lf 127005338427555) (lf 127005338427555)) (node (lf 14832787653) (lf 1144026463994675276) (lf 14832787653) (lf 14832787653)) (node (lf 9224480056518695862450) (lf 8191102043237306908684) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 95666571690028) (lf 1153030367398641702) (lf 95666571690028) (lf 95666571690028))))) (node (node (node (node (lf 1335429) (lf 139646432804869) (lf 8117540266714912718896) (lf 1335429)) (node (lf 11879653543) (lf 819750793317302316) (lf 11879653543) (lf 11879653543)) (node (lf 48934106488855) (lf 119854821228622) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 1153049057351761932) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476787339) (lf 139646432919559) (lf 11476787339) (lf 11476787339)) (node (lf 3691405347) (lf 1144040757645852716) (lf 3691405347) (lf 3691405347)) (node (lf 8523604055) (lf 1144040757646000230) (lf 8523604055) (lf 8523604055)) (node (lf 3326229) (lf 6494001592850987663380) (lf 3326229) (lf 3326229))) (node (node (lf 10256777027746147745798) (lf 119855828140122) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1597507) (lf 100063880101942) (lf 1597507) (lf 1597507)) (node (lf 66528037642313) (lf 1130494776672829472) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 140747555192854) (lf 3457359) (lf 3457359))) (node (node (lf 990879889287708812) (lf 1144009973467955246) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 51132458639373) (lf 117656066375738) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1044959921273897028) (lf 17114734831) (lf 17114734831)) (node (lf 3359103) (lf 8560181050895361425440) (lf 3359103) (lf 3359103)))) (node (node (node (lf 303109) (lf 1035923580733145134) (lf 8560280143281303289912) (lf 303109)) (node (lf 3959808043) (lf 100062269456428) (lf 3959808043) (lf 3959808043)) (node (lf 122609976533143) (lf 139646433427534) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329366109) (lf 7969714093854136991758) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 96217938927759) (lf 112159112527948) (lf 96217938927759) (lf 96217938927759)) (node (lf 34638307581975) (lf 95664222978094) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376103969) (lf 1022435872064864268) (lf 6376103969) (lf 6376103969)) (node (lf 3162407) (lf 140747420975124) (lf 3162407) (lf 3162407))) (node (node (lf 3825410071) (lf 1080990363466727526) (lf 3825410071) (lf 3825410071)) (node (lf 13758963909) (lf 8043744286519220420662) (lf 13758963909) (lf 13758963909)) (node (lf 909411) (lf 1130524463487221792) (lf 909411) (lf 909411)) (node (lf 3318163) (lf 8191102050933888303130) (lf 3318163) (lf 3318163))) (node (node (lf 158331889188880) (lf 10604019770) (lf 158331889188880) (lf 158331889188880)) (node (lf 5302231113) (lf 131949449314362) (lf 5302231113) (lf 5302231113)) (node (lf 1153054011731837104) (lf 140754334482524) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 100066162434102) (lf 1153018272636338212) (lf 100066162434102) (lf 100066162434102)))) (node (node (node (lf 204807) (lf 100060793061383) (lf 1153040265016705092) (lf 204807)) (node (lf 91277957943850287122169894) (lf 112156897542188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564384969) (lf 1080981566635507798) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619886) (lf 8117459183229922230286) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 270353) (lf 131950455947342) (lf 270353) (lf 270353)) (node (lf 1515577) (lf 95665833754670) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 1022407285298987028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 6051252714582900473878) (lf 3473717) (lf 3473717))) (node (node (lf 7969822190145161576596) (lf 1144046255808168048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4899528773) (lf 100063880446006) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 140752723410980) (lf 1958059) (lf 1958059)) (node (lf 3342697) (lf 1153042461221421082) (lf 3342697) (lf 3342697))) (node (node (lf 11275640964) (lf 119857371365454) (lf 11275640964) (lf 11275640964)) (node (lf 6107586627) (lf 963882478497087564) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 6493929530858903093260) (lf 2007267) (lf 2007267)) (node (lf 131951999451143) (lf 8560081975002093977638) (lf 131951999451143) (lf 131951999451143)))) (node (node (node (lf 1384593) (lf 5234966535) (lf 1153049062720471132) (lf 1384593)) (node (lf 62125695672337) (lf 117655797940268) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224362949183415074970) (lf 119855089909850) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 6493947549655459119124) (lf 3260681) (lf 3260681))) (node (node (lf 5570256915) (lf 1080981567373705302) (lf 5570256915) (lf 5570256915)) (node (lf 34638576148527) (lf 1144009971320258606) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394278) (lf 1022435872735952918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211583) (lf 8191102048734865047574) (lf 3211583) (lf 3211583))) (node (node (lf 10403094669) (lf 10603839532) (lf 10403094669) (lf 10403094669)) (node (lf 5302231115) (lf 1080976068271767610) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 140754334122032) (lf 8389500973) (lf 8389500973)) (node (lf 3252619) (lf 8117360113933724549152) (lf 3252619) (lf 3252619))) (node (node (lf 8486285992611741450374) (lf 1144034162723766362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482329) (lf 1080976068808933452) (lf 16443482329) (lf 16443482329)) (node (lf 991349) (lf 8191147079233580695564) (lf 991349) (lf 991349)) (node (lf 112159112134700) (lf 1153043561538371622) (lf 112159112134700) (lf 112159112134700))))) (node (node (node (node (lf 1335431) (lf 819750793317302279) (lf 1153042462697816112) (lf 1335431)) (node (lf 12416524453) (lf 981880382318559276) (lf 12416524453) (lf 12416524453)) (node (lf 103367511405016791359471638) (lf 131948912345166) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 1153002877996924942) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155085) (lf 981896878013235276) (lf 1155085) (lf 1155085)) (node (lf 3825508373) (lf 8322482220) (lf 3825508373) (lf 3825508373)) (node (lf 69825364451407) (lf 1144046255204171888) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 6789194534027151147028) (lf 3277079) (lf 3277079))) (node (node (lf 118208171548823) (lf 126452763508836) (lf 118208171548823) (lf 118208171548823)) (node (lf 5570650179) (lf 918834386253217846) (lf 5570650179) (lf 5570650179)) (node (lf 132506789404873) (lf 1022418281220735008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359063) (lf 8191246163922941165590) (lf 3359063) (lf 3359063))) (node (node (lf 122606352326799) (lf 963870386419318838) (lf 122606352326799) (lf 122606352326799)) (node (lf 130305886822541) (lf 1080983764853276730) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 1130525565549002822) (lf 17114718383) (lf 17114718383)) (node (lf 3473791) (lf 8560262115688654241824) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1351813) (lf 1080959577141149742) (lf 140750642249790) (lf 1351813)) (node (lf 11745452171) (lf 1144014369366392876) (lf 11745452171) (lf 11745452171)) (node (lf 8191327264458147414166) (lf 981902374564741206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690716) (lf 1153011674090078222) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 783705509597364358) (lf 1144026464598868044) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730988573316399126) (lf 1144009971319914542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761945) (lf 140752723214348) (lf 761945) (lf 761945)) (node (lf 3440941) (lf 8560181044298291658772) (lf 3440941) (lf 3440941))) (node (node (lf 5972893717) (lf 126452763689062) (lf 5972893717) (lf 5972893717)) (node (lf 98530627489893313900199942) (lf 963870383869182006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811083) (lf 1130531060557086752) (lf 811083) (lf 811083)) (node (lf 3514795) (lf 1153018271965249562) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 10604216378) (lf 1335331) (lf 1335331)) (node (lf 7583948873) (lf 139646433427514) (lf 7583948873) (lf 7583948873)) (node (lf 958563) (lf 140753059471464) (lf 958563) (lf 958563)) (node (lf 112160790339660) (lf 990882084149510180) (lf 112160790339660) (lf 112160790339660)))) (node (node (node (lf 335897) (lf 1035927978913873974) (lf 8560262136579375169606) (lf 335897)) (node (lf 131403519221903) (lf 117653516173356) (lf 131403519221903) (lf 131403519221903)) (node (lf 52233044189211) (lf 1144031961553010774) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067249) (lf 8191345238716696985614) (lf 17249067249) (lf 17249067249))) (node (node (lf 11879456911) (lf 8322138117) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136297) (lf 963865985822670894) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 1022435872601735188) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 7305631311597431685142) (lf 3424567) (lf 3424567))) (node (node (lf 1270046982567772170) (lf 9060712568) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 598085) (lf 1035927978175676470) (lf 598085) (lf 598085)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363)) (node (lf 3457387) (lf 8191093047033168429088) (lf 3457387) (lf 3457387))) (node (node (lf 88858040197222780681601030) (lf 10604183630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 8486484170782192386124) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 1153003977374351372) (lf 2023651) (lf 2023651)) (node (lf 10604290172) (lf 1153022670817132582) (lf 10604290172) (lf 10604290172)))) (node (node (node (lf 1646761) (lf 8926298170) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 1080983764853276716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8389369947) (lf 126452159529060) (lf 8389369947) (lf 8389369947)) (node (lf 3195149) (lf 720657308400746516) (lf 3195149) (lf 3195149))) (node (node (lf 12013723795) (lf 117656804884566) (lf 12013723795) (lf 12013723795)) (node (lf 1432213954964701230) (lf 1080959576402952238) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1908841) (lf 1022405086678351898) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 14832328845) (lf 131951999451180) (lf 14832328845) (lf 14832328845)) (node (lf 6107521035) (lf 117653516173370) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 1022438074040942648) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7969822190140798730272) (lf 3449251) (lf 3449251))) (node (node (lf 1384489) (lf 10604216420) (lf 1384489) (lf 1384489)) (node (lf 16443449493) (lf 1144026463994839116) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 1153022669072302092) (lf 2023543) (lf 2023543)) (node (lf 8926298156) (lf 8191183127821809025072) (lf 8926298156) (lf 8926298156)))))) (node (node (node (node (node (lf 155659) (lf 131950321729580) (lf 140749300023344) (lf 155659)) (node (lf 3288670245) (lf 1144040759793533030) (lf 3288670245) (lf 3288670245)) (node (lf 990910679371776148) (lf 1080981565829988430) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800679) (lf 1153029266142167052) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812062219) (lf 131950455947322) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 131948912345132) (lf 16174686377) (lf 16174686377)) (node (lf 14832853197) (lf 8322482276) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 8560009907512451268628) (lf 3211535) (lf 3211535))) (node (node (lf 1243006692703223812) (lf 1035947770123173978) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1450145) (lf 918834384642457654) (lf 1450145) (lf 1450145)) (node (lf 62129454243881) (lf 1022438072027676698) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162439) (lf 1153018271696814102) (lf 3162439) (lf 3162439))) (node (node (lf 1319053) (lf 918829992099020846) (lf 1319053) (lf 1319053)) (node (lf 14698504331) (lf 8053702714) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 124807723647038) (lf 8523735143) (lf 8523735143)) (node (lf 3375485) (lf 990879885126254624) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 95666437734446) (lf 999900278654746680) (lf 1335443)) (node (lf 8560118009301034123428) (lf 95665833492524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122610110881991) (lf 126451891093582) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543862660726840) (lf 7305586271203111387150) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 13758505101) (lf 1035940073541779532) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 8855256906177794457646) (lf 1499191) (lf 1499191)) (node (lf 140202699579551) (lf 1022401787203895308) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 1153018271562596372) (lf 3277083) (lf 3277083))) (node (node (lf 6715326495144419672198) (lf 8926462052) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 981884780365332534) (lf 1613893) (lf 1613893)) (node (lf 1080992019110232232) (lf 1130511269347491872) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3227993) (lf 1153042460952985622) (lf 3227993) (lf 3227993))) (node (node (lf 720663361889681550) (lf 100066162311222) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8707854107422429315212) (lf 8053882938) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192074417) (lf 1130525566756962392) (lf 132507192074417) (lf 132507192074417)) (node (lf 9060335621) (lf 8560289137286418513952) (lf 9060335621) (lf 9060335621)))) (node (node (node (lf 319495) (lf 95666572329006) (lf 140752253059134) (lf 319495)) (node (lf 11068532859376786292748) (lf 131948912001068) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777753) (lf 117655798054998) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 8117360104038119899150) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731791) (lf 119855827861582) (lf 2214731791) (lf 2214731791)) (node (lf 100617327796375) (lf 918829989817319470) (lf 100617327796375) (lf 100617327796375)) (node (lf 827491) (lf 1022438071222370318) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 8560280123490093989908) (lf 3211569) (lf 3211569))) (node (node (lf 10805780631) (lf 1144040758250029158) (lf 10805780631) (lf 10805780631)) (node (lf 127008023044291) (lf 8855419040162426601526) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 1022418281489170468) (lf 1941731) (lf 1941731)) (node (lf 3359079) (lf 999883785980330010) (lf 3359079) (lf 3359079))) (node (node (lf 12013838499) (lf 112160790052940) (lf 12013838499) (lf 12013838499)) (node (lf 630801) (lf 1035940071326990412) (lf 630801) (lf 630801)) (node (lf 974899) (lf 6493920523659648335884) (lf 974899) (lf 974899)) (node (lf 117658348478550) (lf 8191327236412815376420) (lf 117658348478550) (lf 117658348478550)))) (node (node (node (lf 1384583) (lf 1144014369836744758) (lf 1153049061244076102) (lf 1384583)) (node (lf 8781442908838841073806) (lf 8053702700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825608357357961242) (lf 8855473103149164445786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 139646903238734) (lf 1543675923) (lf 1543675923)) (node (lf 12416639145) (lf 981880384332185646) (lf 12416639145) (lf 12416639145)) (node (lf 108203214782563297027211302) (lf 1022405086409916438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359035) (lf 1153009475603660822) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 139646903238780) (lf 14698111123) (lf 14698111123)) (node (lf 13490512069) (lf 1144014369366933558) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 1022418282294476848) (lf 8389533805) (lf 8389533805)) (node (lf 3457393) (lf 7305658338692754096160) (lf 3457393) (lf 3457393))) (node (node (lf 127005338443943) (lf 117658348355670) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832836819) (lf 1080976068271964236) (lf 14832836819) (lf 14832836819)) (node (lf 1859795) (lf 8560009903114404757516) (lf 1859795) (lf 1859795)) (node (lf 139648581034110) (lf 140748628934694) (lf 139648581034110) (lf 139648581034110))))) (node (node (node (node (lf 548899) (lf 8053424135) (lf 8191246178216592326704) (lf 548899)) (node (lf 7046832169) (lf 10604216440) (lf 7046832169) (lf 7046832169)) (node (lf 1098999269854576788) (lf 119853479051342) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 1153042460281896972) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 8321974279) (lf 11476770955) (lf 11476770955)) (node (lf 450611) (lf 1080990361923141676) (lf 450611) (lf 450611)) (node (lf 6376087631) (lf 1080990362728530022) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 7231862348601457147924) (lf 3178773) (lf 3178773))) (node (node (lf 1253525) (lf 119854821228551) (lf 1253525) (lf 1253525)) (node (lf 17248493729) (lf 1035927976698921014) (lf 17248493729) (lf 17248493729)) (node (lf 62129454227497) (lf 1022407286104293408) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457357) (lf 1153022669743390742) (lf 3457357) (lf 3457357))) (node (node (lf 14832279693) (lf 1080959578684653614) (lf 14832279693) (lf 14832279693)) (node (lf 6241755205) (lf 1035945568885194810) (lf 6241755205) (lf 6241755205)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087)) (node (lf 3473789) (lf 8191237162221244547104) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1089541) (lf 963865986829303854) (lf 1153030368606601272) (lf 1089541)) (node (lf 3959791659) (lf 100060793061420) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415255) (lf 131949717749838) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 1153006176531857422) (lf 1007675) (lf 1007675))) (node (node (lf 9961593089371192508422) (lf 112159112495180) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 65425170178103) (lf 95662746583086) (lf 65425170178103) (lf 65425170178103)) (node (lf 139652943757470) (lf 1022413881831981068) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277089) (lf 990873288056487956) (lf 3277089) (lf 3277089))) (node (node (lf 1253401) (lf 139647037456484) (lf 1253401) (lf 1253401)) (node (lf 11953940561512800755716) (lf 100063611830326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1007725) (lf 1022435873407041568) (lf 1007725) (lf 1007725)) (node (lf 3473755) (lf 8191075029336124031002) (lf 3473755) (lf 3473755))) (node (node (lf 999887088878010510) (lf 10603839546) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5302181903) (lf 126451891093562) (lf 5302181903) (lf 5302181903)) (node (lf 1153054011731837160) (lf 1130525567025397852) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 95668115193863) (lf 6789194542823244169252) (lf 95668115193863) (lf 95668115193863)))) (node (node (node (lf 1368199) (lf 100059450884103) (lf 8191246189211708604484) (lf 1368199)) (node (lf 26941189316623) (lf 112155421147180) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120901705) (lf 1035945570093285462) (lf 8120901705) (lf 8120901705)) (node (lf 141304358953183) (lf 990869989521604622) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3288473613) (lf 126452897726542) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685277846) (lf 1035923578652573742) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892579) (lf 1022401787740766228) (lf 1892579) (lf 1892579)) (node (lf 3326257) (lf 1153049057888632852) (lf 3326257) (lf 3326257))) (node (node (lf 14563877013) (lf 131950456045680) (lf 14563877013) (lf 14563877013)) (node (lf 1035945575462789254) (lf 1035927976699265078) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958115) (lf 1022435873675477028) (lf 1958115) (lf 1958115)) (node (lf 3539303) (lf 8191327230915257237530) (lf 3539303) (lf 3539303))) (node (node (lf 6778363941) (lf 112160790249548) (lf 6778363941) (lf 6778363941)) (node (lf 1728595) (lf 8043744298613848326220) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 1153002877862707212) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 126454441230343) (lf 6789194543922755797030) (lf 126454441230343) (lf 126454441230343)))) (node (node (node (lf 1384581) (lf 112159246352442) (lf 1153043564893814872) (lf 1384581)) (node (lf 1450033) (lf 117654455762988) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 1080983765390327898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 8117243013746342936596) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1035945568885194759) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909034) (lf 1080959575597547566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407143297191) (lf 1022418280549646358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 8191093041535610290198) (lf 3506491) (lf 3506491))) (node (node (lf 10805797005) (lf 100066161770540) (lf 10805797005) (lf 10805797005)) (node (lf 15638012101) (lf 981896874993221690) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 1130525564072607792) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 6789194540624220913696) (lf 3424627) (lf 3424627))) (node (node (lf 127005875298467) (lf 1035947771666677850) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832787605) (lf 8855473095452583051340) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 6789194529629104635916) (lf 2007157) (lf 2007157)) (node (lf 100064484048940) (lf 8191327237512327004198) (lf 100064484048940) (lf 100064484048940))))) (node (node (node (node (lf 1597573) (lf 139646903238700) (lf 8191327243009885143088) (lf 1597573)) (node (lf 12416524455) (lf 95661404307500) (lf 12416524455) (lf 12416524455)) (node (lf 47834326425623) (lf 119855089664078) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783927) (lf 5903624714399380570126) (lf 17114783927) (lf 17114783927))) (node (node (lf 13624270987) (lf 139647037456442) (lf 13624270987) (lf 13624270987)) (node (lf 12282388643) (lf 131949449314348) (lf 12282388643) (lf 12282388643)) (node (lf 8523604047) (lf 1144040757646032998) (lf 8523604047) (lf 8523604047)) (node (lf 3162391) (lf 8117315071340380995604) (lf 3162391) (lf 3162391))) (node (node (lf 10256777044238889312262) (lf 1144034161046044762) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4765294659) (lf 1144014369366425654) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 1022413883174158368) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178833) (lf 8191237156723686408214) (lf 3178833) (lf 3178833))) (node (node (lf 88521357615247) (lf 100066161803318) (lf 88521357615247) (lf 88521357615247)) (node (lf 100344827939107644646129676) (lf 1144031961552699450) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194287) (lf 140752723673156) (lf 16175194287) (lf 16175194287)) (node (lf 3383707) (lf 1153030366995988512) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 1035923578652311559) (lf 1153042463234687032) (lf 565253)) (node (lf 3959775267) (lf 1080963973643681836) (lf 3959775267) (lf 3959775267)) (node (lf 135804653068439) (lf 139646433460302) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050675347548) (lf 8560009904213916385294) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 96217938911371) (lf 112159246745676) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 1080959575597203502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778329) (lf 1022438071088152588) (lf 778329) (lf 778329)) (node (lf 3227943) (lf 7969876226739257507860) (lf 3227943) (lf 3227943))) (node (node (lf 5972893719) (lf 126451891093511) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 963870382527004726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1007727) (lf 1022439171941974048) (lf 1007727) (lf 1007727)) (node (lf 3375457) (lf 6789194537325686030362) (lf 3375457) (lf 3375457))) (node (node (lf 1319071) (lf 126454441230394) (lf 1319071) (lf 1319071)) (node (lf 647245) (lf 131949717749818) (lf 647245) (lf 647245)) (node (lf 1153054011731804336) (lf 1130531064717836382) (lf 1153054011731804336) (lf 1153054011731804336)) (node (lf 10604306490) (lf 8117396144929766834212) (lf 10604306490) (lf 10604306490)))) (node (node (node (lf 335879) (lf 100064618463286) (lf 1153042464039993412) (lf 335879)) (node (lf 91277957943849737030778894) (lf 112158239719468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564384921) (lf 9372026971011221946454) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619870) (lf 1153030365788028942) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 401425) (lf 8926462030) (lf 401425) (lf 401425)) (node (lf 3825655849) (lf 1144009971320078382) (lf 3825655849) (lf 3825655849)) (node (lf 107598678076773038304280644) (lf 1022418280415428628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 6125039690877872898070) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 8322482181) (lf 1269787) (lf 1269787)) (node (lf 598087) (lf 1144014369366769718) (lf 598087) (lf 598087)) (node (lf 1859787) (lf 1022413883576811558) (lf 1859787) (lf 1859787)) (node (lf 3359083) (lf 8560289133987883630618) (lf 3359083) (lf 3359083))) (node (node (lf 1368103) (lf 10604019790) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 963882478765523020) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 6789077436038792790028) (lf 2007251) (lf 2007251)) (node (lf 131951999639664) (lf 1153018272770555942) (lf 131951999639664) (lf 131951999639664)))) (node (node (node (lf 1646737) (lf 9060335674) (lf 1153049062854688862) (lf 1646737)) (node (lf 11215841098488869093392) (lf 117656066375724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956382669815962) (lf 1144034160576233562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293449) (lf 8559982885914686996500) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 117656670634070) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 8855473078959908634670) (lf 69823216705591) (lf 69823216705591)) (node (lf 8781695141208057757862) (lf 1022438071759241238) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244351) (lf 8560036930209727168534) (lf 3244351) (lf 3244351))) (node (node (lf 1269909) (lf 119857371365420) (lf 1269909) (lf 1269909)) (node (lf 6107537483) (lf 112158239719482) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 124806918291512) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 8191147090228696973344) (lf 3375481) (lf 3375481))) (node (node (lf 8486322021408760414342) (lf 126454441230436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832836757) (lf 1080976069077368908) (lf 14832836757) (lf 14832836757)) (node (lf 8389566565) (lf 1153018271025725452) (lf 8389566565) (lf 8389566565)) (node (lf 112155286667271) (lf 1153049059096592422) (lf 112155286667271) (lf 112155286667271))))) (node (node (node (node (lf 1597575) (lf 95666437570606) (lf 8560289146082511536176) (lf 1597575)) (node (lf 15637749925) (lf 95664222879788) (lf 15637749925) (lf 15637749925)) (node (lf 103367511432038939215052822) (lf 8053882958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 5903633721598635327502) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887652990688889487364) (lf 112159112331340) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460663029796) (lf 139646433427500) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 69825364418639) (lf 139646433460344) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 792714902438805524) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488019) (lf 126452897726564) (lf 100615985488019) (lf 100615985488019)) (node (lf 13356277955) (lf 918834387595395126) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404841) (lf 1130504672277626912) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408215) (lf 1153030366324899862) (lf 3408215) (lf 3408215))) (node (node (lf 87421577519247) (lf 981884784928833590) (lf 87421577519247) (lf 87421577519247)) (node (lf 1062970472097464516) (lf 119854821228602) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 1044959921408114758) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 1153040262600785952) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1613957) (lf 95666438078510) (lf 999907975236206654) (lf 1613957)) (node (lf 95668988559498) (lf 5234966572) (lf 95668988559498) (lf 95668988559498)) (node (lf 9076798002144061571222) (lf 981902374833176662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020088513050675347548) (lf 747675607630135310) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 783713206245908614) (lf 117656670355534) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101717107957927) (lf 918829986730311726) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241853473) (lf 140754333827084) (lf 6241853473) (lf 6241853473)) (node (lf 3457325) (lf 1153030366190682132) (lf 3457325) (lf 3457325))) (node (node (lf 3825475609) (lf 126452159528967) (lf 3825475609) (lf 3825475609)) (node (lf 98531217785703672605851654) (lf 963870384137617462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811051) (lf 140752723378208) (lf 811051) (lf 811051)) (node (lf 3375461) (lf 8191183115727181119514) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 139648580960314) (lf 2617548835) (lf 2617548835)) (node (lf 925775) (lf 139646433460282) (lf 925775) (lf 925775)) (node (lf 958547) (lf 5903597691702104670220) (lf 958547) (lf 958547)) (node (lf 10603839493) (lf 999889283538468900) (lf 10603839493) (lf 10603839493)))) (node (node (node (lf 598041) (lf 1080963973643681799) (lf 8191345269503022563398) (lf 598041)) (node (lf 96218744414351) (lf 119852807864364) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278171) (lf 1080983764853358682) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249059056) (lf 1153042460416114702) (lf 17249059056) (lf 17249059056))) (node (node (lf 10805715085) (lf 8926494798) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 963865986091106350) (lf 66524279136281) (lf 66524279136281)) (node (lf 57731273252903) (lf 1022438071625023508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 7969714098252183502870) (lf 3522871) (lf 3522871))) (node (node (lf 1270064574753816586) (lf 139646903238776) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7047028805) (lf 9371981917422762115126) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 1022435873809694758) (lf 1663147) (lf 1663147)) (node (lf 3506539) (lf 8560027928508030550048) (lf 3506539) (lf 3506539))) (node (node (lf 88859811084653856798556166) (lf 10604216398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728659) (lf 981896877006602316) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 8559982881516640485388) (lf 2023635) (lf 2023635)) (node (lf 10604216327) (lf 891803990382592038) (lf 10604216327) (lf 10604216327)))) (node (node (node (lf 7379454317793767374980) (lf 9060515898) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 119854821228588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 68725718605901) (lf 1144040757645852772) (lf 68725718605901) (lf 68725718605901)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 1144031962022789206) (lf 14161207443) (lf 14161207443)) (node (lf 1432213954964668462) (lf 9372026949020989390894) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 62129454243941) (lf 1022407285701640218) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178821) (lf 7305703369191469744150) (lf 3178821) (lf 3178821))) (node (node (lf 1810587) (lf 10604183596) (lf 1810587) (lf 1810587)) (node (lf 13758980291) (lf 119852807864378) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 999900278990553144) (lf 7584211047) (lf 7584211047)) (node (lf 3473785) (lf 8117396142730743578656) (lf 3473785) (lf 3473785))) (node (node (lf 2751782949) (lf 139648580960356) (lf 2751782949) (lf 2751782949)) (node (lf 14832672917) (lf 1144026463994871884) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 990868890009976844) (lf 8523817079) (lf 8523817079)) (node (lf 6711246855) (lf 8560118009296671146032) (lf 6711246855) (lf 6711246855)))))))
set_option maxRecDepth 524288 in
private def p26218 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99e025804f04cd46b6316862f174146ae2b881cf048946a6316862b18f1469e028843ca34b131c2648c7ca347181c3048c50a343125c24a8c0aa33f125c2488c16a33b3d74742829d1f0139fe70b83af1cfd466e033801d03a1386670c83af1d754666026804f05a519b6314866ca32f0be417a88668fdf1fbc3f482f50fe14646264858b0c1e46428cac235231f0be48c75193836e0c4a8c8c1db09c5463e2c787958c521e528c6c13b0dc9462e2fb856d0c7318a431c51898daa1afe3b486be9f77073c7dd463b8c5218ea843c235210d43661e8849b08cd1e5631c90d90f291c563b487148dcf126c321466d8cda1b9a8c3c29b0bd94616317823505ea0bba8c1c29f0e8b1d143b486d4a3031d0c3be86bca2ff1b0c376517d83fe358a8b6d16d00c145ee2c984f4a2f3129c88c51778b2a19523a5c597050a16c2389c74b0efa1c4a8bac7690e8919ce3ba867300c11c6e38d8060a2e71d0c3be878ca2e3052403f46978f061a5a8b7c74d0e5d1db63c5876d0b9d19d633a8060a2bb457434d46918f0a1a428b6d1590ce145ae36687350d1945a60738114a2cb18c48b29167891a123c2488c0ca2cb18cc31890c9a192458e62084931831432624a849718011b8e13e82e50dc61b2233ed0c90cf9458617d8abaa2ab2c548aa8b688dbb1df436e515f8bf61dbe3be876f0b9d1c9e3ba87268d0b1e0c342515d8eea1ab28adc2f516d11c8e30684190e4613828acc7850cf9455e17b915585f22aaa8a9c67d0f0a1a6261cc4911871454637486da8ceb19d408387610d251c6e33987750e3524be496892f00fd453e0a9807ea29b0a14189514b85120a1c03f51498b2e09a28a3c3e106460d22207c2d3059a03ec0a48128880f101c2eb840ea28b0c8c18f8404a28718c430985990ca9450631782f70e751c863be87208de31bf4378474d8ed21d3289fc1650355438e31782f721c51e563ca86e70c8b18ac32285c705dd44f68488786a277168c1378264a27315242a29078a26f0f442468464a1cb132487251358c0e161c32151338aae179c23a50fd86761382395c72b21f944c606e80baa25f0dbc03f512d87020f6c24184748d431e0c350512b8d5e435686a8060a2531ab4371c7750dc5449e10f8526a24b0f4420d512389da1492890c11b00fd447e2bc85aea23b1604321511b8b2e16d23aec75d0a8544662ca86528f13165c13246698cd21e22878c62d06ee15cc878466d8cda1e1c31c511786fe1582888d1110e411ca63cb8728a1fb18b423484670a7243f2324c62b0c9144562c68648a13f165432c473b8c16191a395c6290f2a1e6433686690f0e1cac84f466b8cd61cea886c575221a190a1eec3dd07be00b2221c61d024a0b4a21ec4430bbe10f2889c58f0c56182c17d8644a2231df43cd510f8c56181c2c3864489cf1324273510da1d618f2885c4cf09a607d23acc7590c851d5e33687570a8544262a187870f2e1d5a398c66b0e61441e2ba910588fa18da881c57308fe18de24e862b210a18dc3c3866d0e521e548495085893a0de42c6862b0b7616fc321908508c944063c5872a86ff0e0c1bf802ca10b421439550ffa1ce1e6a87ec5c50c8543ee26884d3005943e61f084a308ed43de304849f0c851c3e3b4870ea1eb1e7432150f38b461d963c4878b0ec943c63cc86690e561e54336878708fe18dc2df8464a1df18ac32250ed8c3a049416750eba1b21e52874c5eb0889439e3be874aa1cb0cec27347238e9a1da439150e385260bba870c23505260bca86fc3e10c3a128c09284448c8718ac32150dd836e069a86dc72921b31e5c3c346c38ed21b0a86bc0c1017e008403981288dcb0b9403086e521ab1d8433a50d3853217b407f82cea1a30c7c1a550cf807e02441cc80a8a19b00f410981c303a1432e34890c98f0a1aaa863c3e108e1431606681b4a0fb186c83e50c38bc217ac21d50c1884610a42f650bfa17e3dbc1088f78a17f08341078f82a17b00ec0a6807ea17713b41b590aaa173133c2778560a16b014485a50b786c60d747c850b586420d22859d07b069e0d9c1cf50b18402083c7b650ab809e42aa7adc20f04163d6a857c04f042e01fa856c3810ac142ae0fb802b069942a6028836b00fd429e2d08faaa147013c85150a58426013c0e181f6a14707dc00a807ea143013c10a81f88e0f1e0c38346ef8c521b9c377866d0cd61e1c398909f88ce11a42df85310c7d42762ce8654a13714b429985cf05de1dbc3be86eaa12b0f843198477070a0d2a848c7970dcd078e14b82e703c60b32847c62b0526182c17990890c894216334879896b3131c2fd857121092a3e5478b59191d3136319838108e92d66648862b16b219b43c3908c96b332443948795212232445008c8f211e18ac612858d0c861714304860b212a31345ac9099824a425e0db81aaa12b055c0b28c6708fa119a847c48b211e319c23e8c25212718ac2c683790c861714232508f891618ac2518c4d184a18248475091892e3092847c58d0c8542362fc85750c71422e31586470c9216ec2958638a1131e64374c78b0dd1421e14882eea10b073c26d50838c561ca4395866d0cd21e1c3cc86370a56190a3acc5430f321e2c3ac50818be215cc31c507f8f2e1e5283ec4cf0b3607c427d507b86420d4283cc6170cb5148e11a822f14491486290807d0a45) (q (ReplayFast.packedGroup 6 0x57c08a869b0d494a0e8ac80a0a503022c06c80ba8c8b41fc8488644a4ff43bc93ed08905dd49ee10d81d0a4f308740e8512f807e44ba93bc08b015149d63a186228f031c943c0527389364822938c6030896123420c526f8d621dda936d17309ad3a3e2e382ee9c6303540658e309abf00cc01b80351d1d1cd66cc8d5f09be36a2338c6710e6a146a935c52b0c7d3dd67ba84c320291e2e1b3878aa4d31d0c3cd4c399872312a933c03f00720e8a932c0db017d498e2c7864aa4c31b4c150525f876e2f4a92ec20b21a9496e2f8863aa4b31a0434952578bfe191a92ac1f105a5494e2b9863ca4a303ec094524f8b8a14e4232524d851e0ae2925cb85076e2dd2924c3710a51491e0e785fb09b1491622d84aca487185c84e52418c021dba91fc29703e948f60e7829ea4770de42c883b2a47314f423252378bf248c291ac08b005948ce2ce865aa46315d431f522f8c1e1814646522d8c16181464d522b8bf248a6841872aa44f051409352258c3213d2911c4c90c1e1dba843c591210d47461e8844b2386474420d52218bf218ea90fc6b10f0d487606a912ba25606d290dc44b224948660a5812ca42f3c8c20a905ea42b0ccc2024147828e049a909c22f24230a44178520f881a05441b68458a41b0e042438474a4170d8c108871b8e360f32904c5ff0be24812903c56d0bee18fa329c6130b32194a902d08308ca14c429c863f21d6190a901d11108351ce639c87370cd241fc900c63f0a56190a8ffd07f08ca14e432151fd867213ca8fdd0eb0c7147e60e381d0a3ef0c7c1a451f58e4a173a8f9c5990c260da41b884f2a3e3166430984fb09e6086429451ef87b210127cbcf97075e38e28f6c21903e547ae8808464a3d30cac37d8060a3cf1df48f2c62123c71cf43bb51e19f3e3e5c20a8ee6a3bf1db43cc51dd8e62173a8edc6690ef147660a48126a3af17cc2808622a3ab09a4135823b03ed474e20c91d18e421cb28e7cfab1f3e187c7c251cd8ce21b3413e47978f2e41da8e5c21104061daa8e4c6970ccd471e04980baa38b0a0c140807ea38711ec1bb875ca383120c1ed846ea37f11ec87e51bd8b3a19628ddc29105e546c624091998ae618fa8bcc615213944362b9847f221a45a686d863ea26f109c22c510d87a211fc87ec37708c9438610d81d4a1b30de423250d781f6049a13fc6710d9a09fa859c44b0c41426e11a82f2a12b088c29350938e421062847c0dd017d421e115875a8f2f40e430f906e8f170c7c1a647858a0218823c1c62922191c8e2648722881f4664207452f8a5e426a3bec60d21f91dee02890b28eeb014484a4773893a424a3b8c2f7211d1dae26491b08ed318bc8434767808a45a23b0c63122f11d7e31590d88ebb18b489b4751809a435a3a3c2f521c11cee315873a89cb132427244d7898e135a270c4c909c10cae01b832a865b00dc196409f8062027a050c0310141028e01880a2822b011408a4119808a046208bc045022d044e0228112815b010c05640af808602ba058c0430161077e02381de83bb011c0ee432f806e0cba083c033020d0cfe024833e868301241a0433d80920cf2323c62b0c8d138e26484e28e831e2c3a046b18f2e1ac239ec7970e8d1c763cb871c8db31e5c36c40118ec20042340c7610d011b2e3b086ca8d171d8434546658eea1992381c7750ea11bf63ba87028d6f1dd435b469b8eea1a6a33bc6fd0ced1b7e37e86de8daf1bf436b46c18dfa1b02392c73d0e491d6e3b4875c83831da40e047558ed21d9a3a1c77d0ef51b4e3be86d28e0b1df43a146fb8df61c123a9c6fb0ea91c3637d870c8e6b1cd43a946cd8e6a1b3235cc7350d71198e3c286628e031e1438046a38f0a1a8a330c7830cc11bce3c186f28d6b1e0c35a45cf8ee6173a359c7710b9d1ac63b585ce8a871d7c2a146798eb6150a0e0c6b1038119de35981c080c319e403046718cee0182337c67100c1199e33780608023199c00846658cca0042331c66300214456315911485df18bc17742f38c5e0bca178c62f05e118fe314863e8c7b18a431e50818c524202325c62b0c9511a6316846888d718b423544658c5a1192233c62d08cd136626384d889b7131c26d51af80a246ba8bbc63122ed44c60259130a2f7133c8bd514780a2451a84fc631213d44663189118a1a3014486850f78b1a43da87cc63321f1431e31990c6a177086485d509d8c6242720f9c04f03e507d602781f483ef013c0fb41fb809e07ea1a6c05106990d460288350869701441a5434980a20d221a7c051069d41ee028907a8caf18c432b46558c62195232cc6310cb1194e31886528cb718c432d50798c6241e20fcc04f03f111ce319847288e318cc23844778c6611da237c63308dd11d63198474839b134c0e6432589a20c9205ec04b0179030602580c089f7133c27d4129809a04a2095c04d025504b6026812c817f012c05f40b9809602e205dc04b017502a601c80a8824f013409344f9899e13e227bc4cf09ed13d626784f489e7133c27941d5807a07520e8c03d03a1074e01e81d2866f00fc19b508d8c5242328d6c629235946a631491a8a25b18cc896519b807a466a899c6332265442e027910aa3730cec83346618cc200428dbc0970ac146d61a684d1064617b204dc5590aae026c87d51b3805200841c451b18b0e138a8d7c3210695) (ReplayFast.packedGroup 6 0x136a9d6c5670e9d4eae2f892faa75308d43b84e599cb20ebc82d53a78b2613ca9d2c4a50cad4a1e0739286a52704c494953a38cba45da9d0d15927054e7e1c9939d81060314050539b862e0cf29ccc1bf03b94e5e1b4807ea72b021c9af5393806203549b6c13326d94e46014842d06914e3e0a982eaa71b0dac1a5538b86d60d22680cd0103694e2606d80baa70f1a840af538581a20e440505383810a028219ec35706794e06242933787b611d2943c131250e4cda9bfc083018a02ba9bec0e726f544a60da912905c94dee08393798d221aac0da5377871e0caa9bac6170cad4dce1ed84708fc71f9c3f1807e8027004c00c807ea6b306849ac5371801a001c1ca868301414dbe1ca80a0a6db0114895536b8eda1d24273536980920c5c8f45367844a14929b2c1392511024604780910ac14d662159358a6c7094c05653618d5a06d29afc3af015d4d7603c807d08b119d60198674a6b700cc09e83610ce94d660a592508e130f64222425d86aa0c5c19e832b0e021c2212cc25904ba158234ac0e90d294d5e0d09250a6ab13b4293535386d613b48d75351829610ac094534f806a04dc022836524b903fe21880ff02514d361a7835100ee009405e40b983ea008c05c534b82624a0a9a4c579074d4d1e04a8259017947de1b391f6a68b096c0fa802301794d0e04380ac8e831d043a45341806e435299fc09321f534162618d04a67b04f4697533b87220344051533982624cde073811297e313fc5f8532d86c60d746ca517da65a45f46a94cdd828204e466e53358d26041a999c0cd2663021404f532f89a649ea996c20b040a350a995c08b0179355e6ab8d710402358a6abc20f040a355a98cc36926314ca66d28d2f096e34da6d2c4c309763692993c4c319b94c963ad86ed05e14a9634280ac9a034a943544cff89a649e2667cd0119fe0a74667532389aa3492990c133022933ce024804519e54c7e26184c11b454c76269931b843e0742233c48d07a2119a98cc4cf09a2109c1a646fb80c21bec19746638cc61b1a133c26721f54c5e2fd84d5053d4c4668e8d0f053a3342946c16902ce00b28dac5810bfe43ba891c495171924a61b591228873011421c8e2c89e315142a682688873011c72292a71c9a012472b843909da398c8668e3d09e2396c30f8929039e203a666c1c9053513c60238e45219a38f46658ccd0092395c21c84f1236a4adc98a82c70bda0fac98b51b58092395c0238e45087213b473192a7219a39349888e3c8873011c72280491cae01346668ccb251a0b2416382c31c9a10e421684331cb643348da8e3d2632398a21cce4d008e39140248e570872433471e91b51cc64c4698c8e5b07fa4c5a8dac219263510e60248e570f1639340238e45199a46d41b4836b1cb643347318e53087238f2946c0471c8a012472b8ccd19964c440fb802703924c74219928d02554c760248e57008e391498881f7004e4c5472d90a51c7a4a9c72693191cc64c6e1b58524a63310e47298403262f0a7470e5315829610b40955311808e39148528e3d008e391410b8e4d00f20a7470e80f703064c4471c51238432448a21cc61f09aa24a2219c433087217b2946c07b00f20d34855832305924a32989c21703ed4c460248e57025610d42168e610972396a938c3d124e147b627d91ed09e54c3e1e283bf157d4b0e2f992c2a61b013402581b0a617197484f530987a211aa983c60b21dd4af695e8776a60b0e04237530388160e6c20453018d161a9a97fc60907a216e297ec57525f747ec32152f987a24be22dcc47d240916de2dc85450b6d1df6264877ca5f311f497bc63f21b6436297ac60308fa112c979c63f23b61882978c28f0c221ac2977c4e10c420ce4223843aa5db128432d51e78b06132428291e68e7b1cf43c346e78c121b9a975c6690c714ba62858620a5cf1d0c31052e38de21e848774279813e4b8c13c52e5819e09dc04f92e3a2b21b1a960d2c10c414b8631091e309c14b7e877853b05dd4b7630c84f28d671d6c35952db843e075296cc28f0d614b5e1b78336a5ab11f486c87310f2218f2969d0db08cd4b4619d8722a59f08bc17752cd838607ca965c381070a0cda964d2bf0f394b1e93a879aa58b142c26c92c10c454b0e28584d6a5831d043bc52bf8eaa168a95ed07f0c851d3e2fc86388dbf46440ed874f0dbe0af295dc25303b94ae606381b4a56f03fc07e85eca56b08ec0f692b38b360992958d2a50ccd4abe0a5842d02510ea62a2855307450e861d4854b07411a561aa8317020e1a5419552ad89be077a955c02b066d4aa600080a0a54f052410b82c305d54a9634b811289d313a41a552a3819a00c402280e70ce94a862a6855f07494a7e1b885248d3f1c3434f529d8092011478e48218b32196a40ec84b10420bdc40e529b898641ba341c32b0df61a0a94cc52700f2116294bc07308b1002e089800b03b94a561ed848502ca11c28e0c381238143a62a2855307491a5637d869482a3054422c50778b4241da2f0c61d024a43a422142d18c36166c0f884f485970b442f082caa4930894924527781b249da949c0e7020d4a4621691f6a51f0b1416085eca51b0b1c2f6528ba4b2041a944c0e9020d4a1e34c8691020d4a1600380a0a507039c083868f0d2e1d9a343c083015e4a0c34349899312125c4ca46a581de))) (q (q (ReplayFast.packedGroup 6 0x1dbc06b82df05ba0f2418c91e8a5d317cc9744bc5877e0f145e254c1892e4452a5fc0d3225552f61b6840c8e8f4b3c53442f385260bcc3a3822f144d52ee193840ca34346844ef9463890a518a1b2c3650ce552e629c846aa96718142f891faa95712448df52e3845e4b8a9e7c58f296547ee14982f7279e18e4a5591faa5c7160497154b78c32166c27a54b580ea01cc17554b38b1a2b5227bc59309ed52c628e86190b260d1427953a98b1e4ea2a57c163016e06b2266c161024206aa14ac4cd052a1ac21c1c0a507060e92a56c1450255493616d924ca3f74f3c8fd54ab8f0e14ec84890e2a5bb166c96e54a985de44f431f54178b32184ca0b54a78da60a7aa52c57924cd528ea0184faa943159c31f549f80e60a2a90fc4c7243e481aa4ec04d0096069a930d2610f1950e630c9438a9270bdc149846f08ea122c0ab94930c8d526e11792e2a933076c37586dd056d48e63c687870ede1ca491c549784c608648ea54958c5e08bca07c375281d524e84482f2a923076ca1444e18a0a1382a47c58d0c8552362ff911ca8a718b4321879b28a61e62a45c4cf0a4236f28c0d1812355522614882a4a90f09bca42c2d50625446e142911aa9070a442ff927f85f2163c11a927ea9031dbc39684648e7f424439f547f847a09b21f1c5970c6615e41f1543186f250c2a3ec61728f712ac32b5479850a098a8aed15d022d424e849879aa8ef0354a3ac211225551ce00886aea60b121c98254718b1e4eaaa37c57527554fb699581aca7d74fac9f6846e8ed714043b5509982ca4262a12c4c9284951b6280924689cf161c273518f845e15d48c7546b85f25142a34c291243e1d3a9a2c2152689519e30b93a2a8cb18741f08125094610faa10c2972841516ea2d92eca8c70594a2f545b82ca154ca2d54618c2a17b2a2fc4a3218d5176237817f08ed516e1f084a108ed51662ce92ed8c2a4bb29f8c14527e1515e3c89198a8ab076c27354538ede440491c54518b1e43ba8bdc61b22f5513e2b886b2a89b06bc0d5809301794f4e9e98768a89705fc0bd83a4a89313241bc9424a83f08bc374941ea88f18542508656a74b185c9d25427894e195a9e8c61722ed0f96252816527a10f8e1c08487241a44cc1f183e5284e1582a22c4a720f147268e48114a5b3181496c54438b3213caa20c6150b3a50fe253865aa87b185421d543b899216241bc875aa873075c8bd524189924902a1bc5570bd950d608881d705a51c663808718a8670d8c33954318b221d6aa17c4fd05a150b6027805109f550362bf940ca85701f40fa41c3838607d2a14c57f0a0a180427153f98a0a180431145438c1a13241bc849906764fe42a1541d899250720e6c2970399461e014802b230d509e11e823b0059038e05a80e2a24306b40d580b5224150962c48756a847055c0d55421853200b2a0fc15705e113e630d84f8a7ef07c416652c585a24fdc83e44d98ad6073c28592c509b2171c8c1541d8c1a1dba33cc7050cf1506e2cc861309e950662ce9078a82f075c27a45698ad215945f55415805205aa856c5792159504e30c917aa8230384054540f8aee1d6a8f1c1db23c5503628285a2a81732646418501191d50262858c92a80f0e641ce8560a58b159496254058a8a154c1cf540380a20d1c01652b383e24aca92ac61b24a950062828c7ea7ff013402581aea7fb0994898826ca3c718042bf850509c6478c31153fb87420e9401f837ea7f31c9421051eb8dce0f4424d91eb0f314fde112836b0a514fd60f893e505a60b34014814902514fce0f8861b05a20b3427e82d50c454fc607b8128839b08ec0f581cca28f0b4483e836b228e42d423a53ef8ada17dc26c4473a7d64a34238847307ca4fb61c3802ca7d70f8c1c2846ea7d3142c96391b4a64b18bc99252c98b0215948da850b25914f9e11591aaa277166c16881f109fa44ea9f2d07d27160b429f1c5fb0a164f729f0c22b04e242348d586c18d821e4a8fdd1fb21dd4f7e3a7913d0ed14b3e14892cea7bb0b6c3028622a78b088c9e2536b89924daa9b4c35526d14b5624792d4a3cf18348f352e38c164b8a172c14305c94eae2ff93aaa247124489152a382664a8a9edc13f25714f66112929ea5330dc494c46df8c1e1b7a9eac29327a94c1e2c09306a72b032c9ca535f81964d7a9a2c0dd26891a1e09c8106818b031434352ad840a4ab28ebc60123ad070626681c08cef133433b514f8c26453a9e3c14b278d4f5e112938ea587159496144e986d613a23bec5890ef938c606b8e30a397181c8e5476b8c0e1daa3b3c1310ecd1d8630a87608e8f18bc3a352a5819209f495286c4a59b084c966534781ba4d1a21cc04308714cae06c932a9043184c41050d186ce4342971c2f725c6438a9eac22f05ee0bba9e9c6f10f2618ea9e8c381090e11ca9e7c52b0a6649fa9e6c61b09f5453e2538820844308848a753cb866e009405453c9844614a29e3c42f02554f168a5852688070dbc29243f187e2100c2f653c3833e471a172c61f05c94f0603e807b03e6009c09551b7847a09848db53bf8346471a9dec0370dfa19cc002832aa77747c429053b98d961aba18fc31f066d454614982bd22a20bba9dbc61522ed4a5e003811284d701dc94b426384d6155413153b58b3a166456753b3899215fc3ab53b18f4219229d7c78f22ea) (ReplayFast.packedGroup 6 0x11f491b87870aea2ed41178c8d1411545e31692d50b9250c2646c7292a2e208464694491859545e2538c53299a30b28fdd1fb193509562c58254aa2b08bc17c85c18b1e1702a89c47f23314ff622193fcaa230594504550f852217e4a54550d8c1a4392a1bc633286e11daa85c60f287149f605283a6a213131c2b69109231519b633682f08f2b133c29245c18f2a542c2e0927caa1743bc2dd8794a60f0bdc9835509a28607d2a83c5670c714b7e30592dea2ff170417844f589f613d4190938a84ab0bd454981db22fe0952a61c2910ed217e4a6154b9a0fe1ca41e8849b29721b9a872c58921c9541624592faaa070f4424d860924095406046802c8e27139c38983b2a2c7459c8b1469fa27a0bc2154c419224a0cfc154869f022553fe2cc82dca9fb12342498b26a23f165488f54fb8c060cec2c492e0a167180c85951ed8b2647b2843c4c7210d53e6a7c839ea5df180497754f983260e8aa32c55f073d215646682d110a91dd6a3290df06d21dd2a7bcb2704ce2dfaa7acba104ce2d2a970c50125c153ce12480cf0489091e06b80d1048d53c62f785d927e553be5c48267166147fe39491fea9db2d841338bb6a9d7099c59554e9876e2f82843c571210d53162c6858f155d0dd61ba94c4a9cf0dcca6254e595be0b4459f543595520bdc55c4e8f8c92191c29d8e8e884350d421054e3894a48caa70c23528614fde0b2920ca58f13fc5014c4d82ae31328fdc637185947ae30591faa2d3165c85651198bb217449fb4bb38b5615825d8c597050a16ca5d7c3bf18352eb630085670a0a4bca39ec56728521cf431f4ba58b1a12743214a4586f229125cdc5ff258e52325c7c50509fe321a5c1c36906992dce8e6820d041e188a587c57308f617142dd9169237d26de07d809302d50b7616e89b6948b16348f54883892a182488e42dd97620b74240847d16e62e6c440c16522590b765d882dd0f0e2e9216ec2dd29c22eca16ecbb105ba15d452242dd975e17c488c8b8f29c618fc16e849317050b765d79119171e17c4225878d0e861e443358bad161e538c441888105b92eb6a338baca9c7120423e8b7307ca2e6aa70d07f22322e3c87b8b82a9bb17fc32154d189fa491a88ccbb1170653745b99119176653445d287870e5241fc3b98b9b29b30f842519304a9a3536423e94d0974b481c5d254dda9ba2ecc88cc4a70c2a2eb432e9118a9bb2e0c88194631735536e23e9206975b2e0c1df8baca9b311e423e945f173553460b28b9a80171a6c35b800a84430db401f804b01ba08821cbc397064e101a353c0110d4e0572a53d237039e529c3c654578e62515aa66c3d109324362a65d4490f0d4fbe9f79173240d52ce3aa86eca30b461431c54a581ce19d2a4cc3770eb551b62b8946ca89318b4a2450ad8c6642b2172c21105c94bfe24892fea7bb19749ee44e78c0e139a2b4c5670ad1491e2b89246a563011c95851838ae2491c0e79182a92714046425443a89a03740d754398526526454954278256008405e53dd894a427a961d1dd0eb94ade3099442a4df0bd44ca453f8e5a1ccc3b786f10a7e0bc28d0d1010eb9107602480450839461689e8a92a18718c430a85ed088a430c0a592b7024d450630a942695270a4c8c24811898e49bc9744747846a0bba2a0d03709823e12133d4b304ce536417b87990dd24b3c3cd87430dba52cc17b829329a22a2c5498a9885e7075ca664267a966181413394cb05e6099c2f9943885e70bdc3cc86e92966150413394c905e51506a5982f70f321ba42a094e12966099c3cc86e90e8e08bc3ce862f281e16f4a1c474785ee1d1a2a0d4b31515099ea5982f70c0a099c87791410b1a4682133c62f05261e6ca7184c70c0a17cc3b783cf05ee1b7415e879d0c6620442cb82850a82121c1c0920d292652940b481670452099c85645418f3a0a4c30282f70f361b7415e94e30c5e131c2f9876f10221d0ca598541045e2a4e2f9860505b64f7415b862523ae13f40eb844b1526504c53b45418c5e0a4c3cd94e3098e18142f9876f0f321ba43ce92c30ae21502961c62f0526131c30285f30ede52cc52c856f0a8352cc17b8605090a15042c6874690230f3ca59860529b60e2c2438381292608bc40892c31531536ea59862f29b62a6411794dca9c752cc17b87990dd24b3c54554e1a59e2962a6fc0cd2255150631783cf0b9215043ad54dd8b922a645fb8c2f281f1634a0754dba9660f1445992c2a98f0efc5fb45418a82531aa1cd4b30c0a532c3cd874327ba13f436e82f705260b6c15b81d70c4a112ca6d82350f3a12141ed949306e60e04a1c9463189253145eb54398f361d0c30282db0c4a112ca1c54db85b62bcc56f93e323ae2bf4a098afaa8731e6c3a186dd29660bdc14989fd13d2181416d93e327ba475c15b8a0b09fa50e450254d9a33e450216ec6050c420b743124a5388fa120452942dd8c3e131406a836305b94ee69dc81b4a9af125c5e154d5890a4dca15ec047008a0af2a69c27115e553463a193e31515533e2bc83350b660dc420354c5898e15bca6254cd89fa52daa65c2f7279e43baa64c1572259531e1b99492a98b18bc2c782350eb5530ea5386ea85bf17d49ee42dd85be0b7489553e98b92118c964c62f045e15ac3ad52c385ee46d43ce91750f361814149862f098e17cc96493e92586)) (q (ReplayFast.packedGroup 6 0x73c5264d6597560bd457a48659a920d644ff8d7312aa26fc93788651306073c6a382db1421354e2a785590096013c13648658a9e156426790a5265e09923b2c24125c91d262d187652a0d1af62a78559099e552413282850a4116c65268bab1ae6134c0e9949289cb360c1558d6289c7351c6a982ab2a92350a1acc95509c62ab41ac8a3d045609bc2678b5f16ae46ac35e870528da2d9a271c359050a0c246b443599aca16c44aa84cf16be21944348b571ae6134c5b485f709c62d9c28086011b0635c43a481d703f6092c185918b1a761e3c3c6813f01a61d343a18b7309ca0d6431044e392aa2da42678b5f16ae13fc3a484e30c022d9a3a4cd651ae235244aa854f0ab209946b1824d1559138e4aa84cf16be15fc5ab84ff03ae138ca9c87489acb25545b4895516ae17dc2a78d490ab255241328aad099e2d7c2c584fd0b620c2c8c5878f0f1a1d343a18b670c021884271824d0986345a2d8c955099e134c2d881fb1aca2ab22d8c9550a9e15642a382652a9216c46b44d4992aa35245ab8b690bee36342678b5f16ce1404300830b231634843c684c325cd35a64aa84cf16be2d5c99f8b669a9335241848d8c9ab3133c269821503ed35266ac8d7312aa133c26984d12a7a35dc6b48d8b03ee4294a9b8c9100fa35241a5830b006a3624690804906b604fca5f4d8b8a9e156413295491b1532462a384fd0e963242a54c22f29513566aa68d592a963522aa6c4d303a5552e57a81cf1451552626784d3043207da056d5450159551e06393432a8b1a14aa0c6a9036954f62a7855904c9524e0e78d469ab3133c2698955049607ec6ac9493099e0b726acc1db1ab1524e26784d312aa092c0fd8d59099e076c63f8c970ada4f7a6dec2f505ba076c55e4d73860a36f26b2cd651ae636326ded53d1b7a54f42a3854f0b5d36f66488dbc992b55046944c91992a133c23b94931921550e1b183611b51550668984df1a7536866d08dbca75f15b42fb93af240d4c4e26784d3262536866b284df1b41251e435894703b621326aacdbd1b2e13546aa553fa64634ea8f2d1e5190935ce1268d72aa7b133c4aa82250a4a01ec175473fa48e1cfc967553b86e2088c3ca54dd872632ca4aad4dd12aa153c2a38301060a16d2a9cc6692315100e267822508054c0e9818336aa6732a468b82411a1d54b610c81f4aa530dc43ca551180ee01d43ca54dd92aa5374a99830b0a9e151c2da54ddaa5a5444a9485f90bd242343c7878d22ea1d0c92394dd2166312c87689feaa532554a9995292a5a17742f484cf12ca25a4a958d531a8e35146879537027e034c166912b04320d4c2924d519ada35441208cb6aa6f08241068d44aa232a842fc952d151a15b42678a950bce17548c58a9f0f1e1e3430091750e86188426b84472a2154d60c88404aa5f133c268842d06994a36496928caa5b54bca9689552a6717742f48287050a442c1665531928614044af55298bba17a4a94552f860254b627e854712aa153c2d95323a646343a0b6c18102da026aa95cc8b039e2a82a94d0cd05994a3623c847d251a3192886c48d2219549624284ac92ab2554a92527d8aae151c93e552788fa31b24aacc9512a94a3626984d12519549632f948aaa230c9ca88552385220a7aa90cd551ae6090465e4d859aaa361414e8ce2a71b133c268938c992b133c64a528da51a44caa8fc48d18c950060bb810d031a026a64ad4010a1613fc64a5401899e5004644454387a2150aa8ecd3b0b42345a8c4c2910bf608bc0e791ab23120a7aa8dc5e70baa54661b68408aa2310140c8840a8d0f001c343533f8a02522a4aac4cf0a4232142678c9112aa11dc67f85011aa647960e78a9a92ab47944aa836906da283464284cf192217742f490ed059a315c61890cd067635346cf84d51b1d479664284cf192217a423b85011b522834876844b18ad2bfe07d933e92ab25544a885dd0a9e15642f48aff23ca442c167814b00fe471413480b5141947962ee85e905992bfe2238c85099e32442ee85e9059a075c0f28aff0b1611dc30085f30a02479427154dd953e491c64445558a9a15542d85275827206d287fd2750f19139e89a90ff09cd532e24b9134a85b3e9425d9072a4e73e94261906ca0bf00ac0f7834a837706ec0714e5d87a249ca5d6ce5d075e417a43fc5f1175921be83283af1cc11ede448887f10f61edc8e0886f076e21da9cbc61507c231ba43fc87708fa1edc9c888970c6e15b443f539180ca01a422c92678c2a0f6463747b78f6e21da913c2cb05351ede43f848b00ca01a422388910bee222c22c87b70f1a1e1c3a1907f23f6225c64d82dd0f0b18043c251fb8b1a53723dbc87f240e11f443d84a30f6d45be032806908b1326e2cc8613285932661178575299648c2640c36927224c52637c04d00a21112629c8d511a200b2616c16521f12fd607b9226952f01449cb4a098abe15349334477941211dc54b946318dd11de64c84770f3219a48c58c8088ef11dc64d8c5321ee30b223bca9718de54448b78c2d152e31bc1db8bf5070211da371c20d0dc511de54b8c6f07b611da8b7ca9718de129450450e386f21d748b7950c991b1e64374879b0da61e7435f91750ae208bc14885fb039e491c8718245053e53cc15284db06be083c8c64bb5a0fa45149f24a97952e326423e857523f6) (ReplayFast.packedGroup 6 0x3572075c4ff1b35037e075830b01bd0416156928681d7037c07580a31982041420180a301be03ac660810b020a0dbc3ca821f2621042e268810506de0cdc025803f0aae151c26983fb07fe34bc1d2836101b2022c01680e501ee042c673912f263a04dc0fe82250432088c6878d1d1a26345c01a82b101ae4ac2082c10507f634bc1ff84bd1a65041669d836319a2067465480d10d72041409d813d1a3a08846974105832e343c0828d13008e34ec1058035007e19bc3488865251233f2432c1051a26012c26984d101262bfc0168ce701ca4ac415a8d208d73067465480d119a234ec1b181971a1e082c01a804b007e153c2a3951d0b6654cc40486b915fe1a3467346b9901232a46688cfd266219fc0ca867307e64cf20ceccd1033a04bc098813d19ce34bc1b683f31a6612cc22c842b1a6d06760cb819d01ae345c1869310833b34ec0cb8d0f04160d8c0ce804b09a2134c01f808b005a039433a8cd0833b179c26885d5009201146948ce706ce54bc98141979a76012c01f854f0aae151c26784d309a20d8c67f8d1d042206740cb8cd1265e1c5c09d8d172a3a16cc1d280d7011600b4072867512660d64491419799fe347469d83fb032d067669d8cff1a3a0fcc0cbcd2f0c3e4cbc2a785472a3a16cc23b40df81d6037c69f416d844a42f206fc0a302da0fcc1fd8717007e155c2a383a501be134c2688ccb0096022c01680bb0bce17a40cd8197020505b60518ccb19d6067406d80bf238e133c86885dd02da4274432416d890a44ca075c0a301d605b435c4d0183161022650c3af1b3d1ae626790d1075e34a2075c0a3099e03ac0b690d11a511a3609894a48a071ae43464383862232f2076c2c3262503ae19c8043014617742f384cf01960d5c1c1816d1a660fcc6978cf11a760ffc0758cd119ce110409e8415294a300c2818c0481d705b405183831a660ce46788d3b07e634bc26784d309a2122419b807d01d6306c64a81f70586347430f8c1e81d7028c1c1816d1a660ffc66883f319e234ec6978ca10196010c26780eb1852140461940eb827a00cc1ab85f7240e4ebc3c6820b26b6018400680ed01d61c3419f941d067933c6268836f09120cda0b6c16d014513fe6d1841519ed05b60558187031605b21c1c0ab014611e41c184ff030e05b266cc20b0ce91c5e2f384d10baa546419b416d8aae151c26883a5066e01a4a8d810d02d913fe67e817b08f2155c2a384d1074a0cdc1b684bd1a5d0e0e23c8557007e179c2a384d309a2055c043847509fe120423e8bc3118e0e0c01680e519b24d7a27fc4790bce155c0ab8475182e11e42ab83570196151c267847b0e2e0f342cf8bcd074a308461484ff030e133c2908d3a8e2f1c5c342939499d736e425b8daa842f013407d821699b34c040af4cd58bba179c02680510881324603380690f29294e5298a588147028c66c8183192133160259234996704cc0778d0099331a5caa04c919a4a32442608d909923028c0c88cd892ab094495248658bba179c25684a90d8f0694220421789a6134401c95008147134c05181d31a95028e051829d1af1041610a825b221502c63bc8620814700cc64c80b11ab6085c1808d6b0146349409c8d870402011c1268ceb2399028e1808d6b0d8e085c8ac81050bce17540518cb30d17062420640a3813a1a2c99880a31a0653740b98d908d17134c12092791a95085e06880d51966061c69240b19932085c88580b101ae032c6b5825b198902c60589313058633c40988865054e00cc86a869d267102c610b910b0496134c4aa869d0d1632446b5825b198a02c41d7927b1b1e352c9c6820b1b2932461038c908d8f1a64363895592aa4c4a007d2ad09be003c1a04c9986a6133c64c46c78d8e361a64cd36726591b1e6ad8c991ab61b1c66a8d6b0402035c13e8ceb899e167c2d085211b2933561868d969933365c126830d1ad5324667f8d4a92ab0b0c153933919e1219602380451ab60b0c67846bd84060ac40ee45b18bf617e454544e5827e09de06993b904ed05b601d816c89c700eca0043598a0213fc23b416189a625546a4835910ca074c6a1824b02c20bf437986a909c6358c6ac8bab149a16c416c81cf036e351468780d30369138e0b083591a920aac2d841619a860d646a48d7312aa153c2ac816103ae099418486bd192213920b0c8651ae635241ac89551ac635642a78d430ab209a40db84cf09a607dc03e84d10696354c03780b7005a07f40e981611a8e138c6a28d4d1a1e0ab416c804906b6034c675912b01ee00cc66a4161aa56350c6a984d109a6133c4aa8d6303ee01bc432854f0ab2356413480b7005a0d642ee85e70bd217540b08d650206069409094371932549c307928d2316073c3c78a6b14f21d348724c9990ca350c6a984d109a6133c4aa8d6303ee01bc2a785591ab209a405b802d02c217a42ea85dd0bce54ac1ac8d6502060694a1b81210bf218ec3c7874d1932073c54a8a6b14f2183c8724c99899e31fc5468c23193231926b2cd431aa6134426984cf12aa07dc03788650a9e15646ac8269016e04340164d639a8625542a7855904ca0c2435e8c911ac5350e26981d306b235244aa84cf03f635a46a18d6505ea552a6b4c4d303a60d646a48d730556351caa584cf06b236f46a44d65899e134c4aa81fb03a60d646a48d431aca)))) (q (q (ReplayFast.packedGroup 6 0x5860b088a108fa245a433c2a912be24b42f98817246e1e3c8ba924709fa54c41688867051e0b6ca5348a1941242b23eec2a90f7301b4035803b007e01bc03887e3090a518c46945ef898e457a18dc06d007600fc03885d111410aa6036803b007e01c43ee88fb06360f6422c840708f20aa447b88d7121a53343988791240e249a154c7dd11f60c6c1ec803b007e01b40388459080e11e42f885df0551144622586030c490c6e18d806d007600fc038840b081a1164a2087c1076e12243dc431b91f61f74036803b007e01c42e885ef1206510491984590916101c23c82a911ee235c493890d0ada4be2154c9032466122ca2082a9120a232447687fd25f10aa631484c7240e1e343c387910e421d0c394866b11e622fc462844b0c060f4485992710eba106c26286250ede1444280831b026603c415448f38ada0efc9d188f31211240e3e083bf27461f4a47dc03b007e23ec242840691f701b4038945908b11f76036803b007e01c43ee88df12b2510422c88fb080e11e41df894b1206244ca66872d0e4249c419d8933927a248e30993a2920700ec01f83db29c6174420548f3a5f223ca47fc3d125a9234e22c84069157159c31e48a18bbe185422c840a910b17ac206485f8ba2177c206480f8bd6102a404c2d110cd1ffe09f8ea88ffb15b42ba87fc8fef17c497a47c790a60b6c46b47578aea52a2345c5f325c11a1e278911a8b57131c3ab86bb23550c86190807f0f8e1a2c190807f002e16ac3fb90df06961a1c61647f78f8e0c8403f8497092a22fa3e3c32100fe122ca0c88e70f8e124c47f47c7864201fc245941911ce16ac2479463122d1a2e248849711891a1e168855f25660a1429445e1a302491a2d5c32100fe122ca0c87e3092e1f02190c48b28320c84475805109165064190804f0fc61784249890287ff013c02685eb0bbe0b4a190c48b06420ffc98684971182126c0b288c687ff1f1c24f87c486430144027804d0916187422285eb05a50c7e3e2849d0f9509e60238043253a3bd4714832104f21ffc6ec831f0af243343898eef1e520ffc42f8f02863f4a7444280471dea0c8418f90cd1dde1ffc6ec83910fee228412084d51e0616ac794431f8ffe37640238ef5253a43343898eef1e521a1c49188ab09aa1a2c18f8f1690070e4445547ff84f2010c9958e288e2708641b5935484f31ffc13c80431c52011c77a825b0e263c0a345c36707223c5a13cc0471dea09e40f8941900922064273880284f3011c77a868b214a3bbc0218e2904b63c0c13c82410fff37640c981871e461304771427984f21a2c0238ef50642151494e880310121ffc40c865b0c2a203c85d85051e511ffe023804909cd09e60238ef50d16429477780431c52096c781824b0642000402980570b3e15e493b8dd9048209e2345c0471dea010c714825b1e060c8494e84ed1e521a2c2bc90cd24ee3bbc6ec82410ffe1354442cf170e2f0d9c18f468ba53a011c77a84ed1e52010c71488211e26096c78185a10d150c860218e29008e3bd494e8cfb19f20c8406e871704be098405a856126a63ca42d986870fa91c5e0218e29064203646ec80dd1e0601d40238ef5253a1c5c0fc92cd09de13b47778f290b66217e120868710111c5e78980431c520c8406e807500ee011c77a929d20be07d427784ed10423ca42d986871076254c17c88848e2743341208eee8643010c71480471dea4a7467d83210e191a1e34385a11e051c3605e80250046025404b90b928560d2a190c0431c52011c77a929d19f633e412f825b04c246dc7818f130ac202ec9a98f290b4216cc94e832106e6234c38b871320f64f9438647138086011c0248345288224cc4a985890e251c5e9a991af05a21c36410868b90be254c17b88848d0f167c0238ef5008638a4201c25b07ff085406e828a87070fac1fe85ec832f0a6408140a38cf2491a030c06101aa065c0c080cb19820434051419780c2003419385e70baa065c0be840c832f018406a85e70bd2040c05181970196330210bc00d064e179c2ea840c832f179c030800d064e175434540df801a0c9c2f385d50815028e01c84d309a23312030c0d101ae32bc06a8383195100360cb80df00c204e40da86ab0146003403080df0d224d941f983fb0e2e0e2c1cd929307fe100c10b84c119ed100e051800d07e6037c2608d0687ff028c00683f301be32dc6538ca5096a4d6465c439ba2b21a4434380a0867b49649c1422186ae43520cec35b21a9065e06a80de80c3028c00683fb07e6037c2608cde801b065c0518cf1044200342018cff00c103b62698d5724f645f2030cda90416353a006c4030146065caa180df099e36941cd8cb5001a1e2c21a83ff19ea4a8c993400d84420b541cd819d080632d406f80d52a8603b46cc800d0716028c0cb80df07fe3374993866f22b202840038674801b037c05181971b4a0354268833707fe01ec66e93270cde018495186b922b21c3433a8cf51a0a001c0069357014210441db833c8737037c051819701aa0884aa184d107fe0e6c66e9327066e0d9c07686b902fa341257fd3a10cdd219606e93be833b00d4018819c81db042c0768cf28d7303a433a44ff8092336a110c0df04424c9c2018d7b09a60a740e98d4e8807130c06f422181460ffc0cb419d995a33fc6584197a63e037a085c049008e) (q (ReplayFast.packedGroup 6 0xdfe00a837e87bb00541ee4903802a43ea47dc015215d23de00a90a8805b0054016407f802a01fa479c8f307260e4480448f39be60e3c6f848eda86a0bec17c8b1291cf179ca5d800c8fcf1f9c3bb48df8c62518246bc4c70bf60a3c3b648d1a4865422465c48d25f1150e2c485428443012411048278aea209a005c2b500150e6e066839a919318a488448bf8be653ea45cc62d29c122d62fc94a6911317dc44445e1845e1782457c5f92a45138e02684e289eb154c27a41bb850606ea3bac4a30ee91cf62f8873c91530bd4a85403f86d200fa44cc1ff2731224e063934284f3011413c488d89424e5a444c629243d21f6316923889b317d426c48738c364fd2436c62b281d216e2fd918290a717e49e948498c5a50c23f3c5f525b116e601b9368814312442dc403d87224ef433f80a10002002401e47cd85864762110c0d5044114ce1c887c089ef19a437482910e9e14cc177431f8fce1f1418f84d7876e1ef218fc7c5063e0efc3eb4381895e470218fc7cd0fc215b42fb831f07021f1424b8051009e15e41cf83270fb247ec3ce917509ae13f428084f70fa120d60a0813f0c490c7e256831f106920ce1d78f1c863f0c7c3e2883310871f2c23e87e0907f013c025804d05960c341314835895a246c475848f106611f44b5483380a2012c5d64827845e45fc31c400b849a08040054825935a12044de481f802a5084221481b802a434c88b4817892e123c4fa480d86da4a42403c03115fd1ff66fe8e150c3e38323fdc35d006e035409f866e8ff30c5c9bb47f18c3a10ec220812509591fbe19d92708fd30b2c91f82ce8fa717fc3038c688f8303349c147b986ba0d8c82847ab806600c46e147a38c06112c974473f8e861b7430282db05be0adc27e94168b5709441278fe08907391c721824d1c9d0ea61178291039e17ec2b8878f0f1a1e1c8ba86bf0da642445ac824529e6548c15282f106be083409d86b886370a3c16d85c080e300d492e406f830601b60bb81a680d700540269170807f10b498a8029069900f601b839106ba47a201cc22b2a2d00be1d79066802f398c82682531fed005600a803d002e248401f803900d6005445483a108f2252c9f781cf100d005e0388015005e00f423b801709fa248424192b70692453c3e9403d877e0054017806b007200fc46f88d11132235c2fc856707420ea423c863f0f1a1d0c01e90b305be22fc42994450f8101ae00a83b7078a234201ec50b119100be00a802f12a20efc473403b85ea4f7a00ac02f002a00eca33892c8077005442d8927005e00ec036806b00de01c416d8605106621f417a9439123a248c49740158636005401e802f1126205c2d587b9122d16ae11a802f12ce15b4017896711ce4234a8b878e807b00bc01d884928ce206a00ac5fb0076005403782a7051e07cc01e883f05b616ac8c187e88b5700bc01d884909fa1404a0d8834807b01bc03682a705d60a3c2fd803d0f562564444856d046a2a4c17a950f101a1bb437585ab039e45d435f86d309b60a94a61824929e60d7c09d82d726e219d201ec2a7005e00f44b388930ada465c9ef403d8c0a0b6c01e888d05ea50e4499403d8cba0b6c01e8fbb0ada00ec15387ef27be1fc2372c2ad1fc90c6e18d93a284ab08d412a45c18bf648f22d5c92711121cfc40644838a16140449843298ae216aa017c329005e25642ff888d071b0a4493f4329807600bc42142a985f2120a017c02f00760ca41c6878720fe0aa441288af236a0be443642a989120aa21c6c2a908f222ac0174329878a00ba154c02f078a0aa401783bf11310aa601c803f074100be2fc82a90ae600bc8ca87f110fa131c2c785730c5608ac846878f22ea1afc3ad81cf16b20e34124402f855215cc01d802f0f461fa4419881f0b8242340e7822f23d60a443c7878d22ea1afc369874316b2491c12294f32a460a94194821102762dcc37247f58bfe18922e0c03b0bfe20fa190c609092a4bea154c3210ff61fd43fc82a90ffa17023fdc321100d170688287fa890708d42e043218bf242343c3907f09060c844574483a11a1e1c83f8483101200ec413918f10e5229630484950c85228617c8768913f0a3c2f74867a1d65282428ce8509863b02409c12505951f1e2c085a28d1b011434642a9807200fc1c08487269105862c0856725f500ee15487c710ce00ec3fa84fd113e058445083219012226201dc2a90f8e219c44f81610bfe01b4035806f00e2204c19082d1114a140489a803b1169204e15487c7113e0584428826710d90a7e16d828f053d1f1e433889f102622e428084fd02c242043c7878d0f0e45d4369907f10121fe44658b5905a2214c3e3828f262d234e40490eb2101204e0b0889f0bfe219c40988090ff2237c24088c5839e4fba409c03b1142204a01dc5f3007600fc3cd87990e8619a43109207088e11e420348b9876e237a450c79d22ea491a44fc2a9115e0edc46b4867924e0aa444f892b21021e1c83f81611192202624b91fa8fbb125c2c692fa89072564493856d007200fc46b9105121a120c1d042a9807200fc24483a082c300ec01e806f00e20aa44af816112a21f7449685290be620244b3865f1d9e3f3414e90ff23152026154895f0c02181440489428fbb01b4035806f00e2142c49741618552165c4b3886702c222e43ee847f122d) (ReplayFast.packedGroup 6 0x164465a875b0e5e1e3c86c85bf246132d62e485bd25ed32be2c492d090db125c2c68573045e1e0c31e85c310da1e3a653c19f1212098a652c04b24ee022c1bf8325005930b61e891d329993096848907f05260bdc96f43a98f1e45d41d49246980b15d4a8a4bfd838a07425f1c13d0282050c73d400f8d6a1c1c0074b358c5251a2591c9a505b611da543c079293d1d4e0118a868e471c8c3a94aff9e560ab481c4a6d95fe124424a8a6c95ff2a0c2468a78952f12a40d547538ea629320dccb97091a2e8a0aac1b902a92a3606e807e95173e14261903281b7036c06e83129513013402782ca950f008414d4a85809e086403f4a7b824a1fa2537c1c703a51d162e0874516b1298603b807d051529569258a35878a287e1df8b6a942b3cf42d08f588ea7285c17d8a2a8e471c8c3a94a09806e00d40188dea92f343340ea828104c9259e4b389e1092627aa4b3c497092a274a496d167219122ce24b849113a9219e1478b0a8ebf0a3c58b4753947a0bd4514472385f20bdc50a463586ee11ec23445ef8a6216fc31a84648b6317e48f54503951617bc2818a8d0b621e645308809151116c654586690b6218ea313c2f910a5142627b87988a07140c32e8509150d17be23e848114f6295444089788a130efc53045038a061854284909d143d140e53785030bde29ec25289788bdf29842848a1f1512112c84e8613150a0f44281848b0b120edc19d8a550e460efc27e911f150d14262848a350a0625e425384a514de29ec53085ef22862a122f7c1db21c611f4545452d818202fc011807503e514265309467077e2a1a281c50326ea28d2281ca89213e46f450f8653150a2a1c28294910e9a1dfc16f4419894a4a52202c5ed080a0c9c00643ed8b16515219fc2db0c0a1892049c09304d903c61c88ddc814303c4050848523520f3c24484790a060cfc5f18ba30ae617e4148863f0f1a17bc632433f8a12140c19f80f1014212148d483cf091211e42fc841916f60fb4148852d0a624b0a284c503067e03c405083cf0912121423c850917c62c8c5bd848d052617e443e863a8a13140c19f80a1090a17e4284910d1745142624280a1067e140c2fc857301e246a41e78479052218fc3c687870bde1ca48e18c648a070cfc050848518f212245ff91c30e5a2efc07891a9079e0a442f78c8a8833470c39887910ea50cfe07880a1090a46a41ec83cf091211e45ec8c4118ba15cc19f8b41172e0fb62fc82910c7e1e3443e876f0992140a19fc48501420f64620848917b23174078847907b20f3c8b3828f0bf221f4a8940f181420f64244848501e22f646208c5d161e03c41ec80a1090a459c62040f181421224242860318ee2ff464f848d161d028607880a1090a46a41ec83cf091211e42fc83ed067e30f45ef849523621e343c3907f0c8614d43b78291173d0fbe433888287db16ec3048c3d067f124490292ff161e2f52078c489014203c45fd42b3852217ba078c485079e02840788731295631d2078c3d90f3e316487b8c32814312140508489079e0f6407884950bfe0f9c1f683ef08f20cfc3ce879b0f321e7c3a687210e864404335844b098a106420d841d12ce03541ab81330566305c3af91bf116624b438d85092396189a496d4290a0a24b43134967a99a53a2159c5ff0896131420c841b01aa0aca450c13303690cfe87b8479182e17fc24a86430a7244d422590f723fe119439b872d098a1c8406a927108360ace1ab8133036a1aa435587070d220cfc94983171d6d03c62ff8c3f17ae52ac398879f174a302a050c48523520f642f583cf091202844508489090a11e407885f10f3219a4903919917b503c62f885ff07ce0fb41f783cf08f2125407886430f0e49aa078c71d0be217fc2258495083a106c39c84190c86191c262852b0a6a04cc1ab80d50c7e1ac43c682b301e21d0c94381132166189475b869d04224d02450c5f10bfe2f3c840878d0f0e1d0c8488b8d04ce22841488b3515b249049f98c3a814317c42ff83cf0141257ea5e840892b309049994345842a0b0c03590a1068a4f0205cc4ed0432037412d88f703f2046c05c400b80164d824a8c0d12705252e2ff84910c8520d606a86250c4220d490549338a7214d4a404683a70a0e443414649892224cc32386490e62493a4a1c2f924c502ce05981a6926712443cf92571266192449ec58d186524ce248879f24ae1e4423e91150c8e19242dd852b0c7e30ca34fcba7248e2922281c48b0d3e2084245869f091e1234a338503184e301461289d91852159c092847d0be218fc16e8787052208d4848893d05e1070e10981c28d3f24cc24784910916459c4f08b8b046a0494148893d184630dc23e869f240d24f60ab909681230244054493b83d2147c8bd4933891e1244615848f0922459c4f088eb15ae24c6092907d03e2166c92a8347124202dca3f4503a76a41e20eec8930a060772497c62d293124b61588cb2925717e449547538bf2544a367c7530d9d24ae01a803329112006400893a89b700d401b85fb09b52006400857512561e3c35f8031006a092411782dc92574234400492783f207ec03e802b0695005600a8a9692470054a514921802a508248ec01527d50f8e00a83e2922f0054a014913802a4482239c01508e5243600a93c4921300548e2409b802a026a482c0152295))) (q (q (ReplayFast.packedGroup 6 0x154202dc59f00b63692678c1fd198633c202dc1fd06da0fec184852900b63de46ae90cd1eb536961e583fb1b4a39e476c83c90d1936962cf83fb1b4a1c5c68485509b4b0db49e44d93a77a36940044d65841e081c1068d931f712a96552929291e742fc01e81351af5002601b86730cfe0e549b7800923d1201e6c88045000237547828d651df91eae09f88f3100e00dc3d548079be2201c79c4d539bc23dc476c90b71aa5369633f92a89b47364469e868d1b4637526c7cd931b1d368e346803d1df915462a883571f2936660688d2a9b2f29bc0e984d30bd936567e18f19006a4db26c9d0cd19e936461ae83632015363e10482111f6536361038fb89b1739e42d08e869b1315442d08d2a9b0713047fd4cd99b0e33cc6bd80d51b063bec7d78fff008a33626c3ce9d0b423aaa6c1c5a1098240d26c0c0d51df63ebc7ff8f37008a082c1b186b89af73dbc2d08f829af316841b182111d161a347744d7781aa16841b18d071ae713047804d0784121a3468346fb806a13541af86fa9a8b18c42f685610396489a69bc049008e3bca694c0470086388a3d5c13f24391a06027821500fd0f0e14e8ed48737010c339867f07350ef61de8eab04163a321dec20904223a4a1dcc3c306c60ef470d80c51b990e6e1e284c1273a372216bc2d71d061eac70b8e671b8639ec6948e8685af032c06a8e1680e30f241cd805705ae01c4786820b1dd501c694986930772392c0388e3a87730ee42608df885af082410882d7250e3bc21cdc0330d1a0e6c14e8f0b1c4a375c9cf804322d90e6e34680331ba63884776839300860e6c33745ad9a6216b494986930d02351469b8f7f1bc64e7c7194d459f4638dc9cf8de68b5b34c42d68e1e99e307f46a28cf09ae31a149bf4d6f878a0efc44d4d6b8976130c80b4d6989764a6a6b2c391270a00f433f850f0dfa0cba6b1cd09261e3acc70d82531d351ffe5f187fe9abb39e47b18f79040a34aa6adc3711986197a6acc0d101aa37a2684c59f1a1133ce09d813902623b6a678ccf319e1354e09a803c8a0f145c287850718f52a360258a8c9a973cf46fb85332019352600980a89a7b3a946e38e9d1a7a3a826a2c04f00fd350e09f803c8d7b06fc35e4d3d827e08441af803c833b3d240ce8f449a730d8c1ab90669a6f0d8c108868c87731a3c34986850d024dfc1dc939c9a6b03540688de09a63035469849c1878a0efc4e04d3181a2032c6df4d2f87ba10340818cb4801f0d6c0074d2b9ef23b641b1868c8b5b010c0198dd11dca3b8476d939f027616b2694d39f06c6011409a821122d9349e2608ec69a4713047374cd981ce0d8c66c4d1f827e04cc7354d19898212ec80d412d8096036403f41298c6204b4094861721a53456919932a9a2313048234d0999ba142c5e24d079d46130473c4d058986130480a4cff86e211623a4c5670be21d22674c47d20e5156e2a4855b074933868c585f724d9293e1e283bf149d337e52b83b914cd334e02580b500fd330e2938c9b00fd32ee2bd809099570d5c82e436780a20d9c03f4633884e18ca637c4c1098641aa552c13926f105260a482c30255002e099800a9187034c7388e931d723af409982070b711c2e0218e268d9b39bc757800b1d2d18ce8fb834906461032057d545015d176e767830d1e590676024819c81f703ec09545519d0e1a34772417d82fa12ec2a8817d19c2130c2608da707ee36ba2d6ccdf0cfd15460be84bb02fa04e426184c11b4e36bc0c9817f19763424074928b0a660fcc6c9417d82fa2a946828d3919fe12cc69a8d371a721544674842d22c915462a885ad06ba34ba2d6c68d07ee334a2a8c3690c620fdc669825d19d20c340a98d1f041a084468c85ad1a790c3622c8411269509761b4842d0403052c22c417d954a05f410084bb096634d2100cd290bb61794319863102fa24b4222814b18de10446838aa51a0a12ec69583ad118634dc1008d3104ba347c09d819119a5097631885510a920c3432f8d190b66167c1f982251a46349c03f939b04ba0e443858cab0d9a036413e8251198508060a586310cbe241468c8201040e34548668d109a630eb425d8d309a6f03440c98caa9a630d5c02486670e0e4e6c697c3f31a4d230e319863111861244472417d9a522a9468286311a72367426080d500920d5c6d7817d061a360409f85ad1b6e08448958033006233840c78cba8b5b16b432f417d9ade05f41828d8082fb36741ab8049041a04fc06a83f707e633846c986b9007a34240be8cba9a0f34a42a88aa51a0a18c42a483711a0e2a941848d049a532a942f285db0876459469c84c31b4d2a961858aa49a4b0eb412e4d218922125c687d4f71829341e2d9865e954b062c6da84b31b7522ce17b82f91549205e459881713c134166a084bb1b75340e70790571eaa021418b868299ff34e425b8d3099fb01240238f6699f7081c7db4cf9841208347d84cf599ea33e410782011fb533e667a8fcf040a3ffa67ac203042208347ea4cf3840a08447b24cf19eda080c7c14ceb8296005266fc211286507ce12d821503e5337623b83c5077e2f2a66dc6190881178614885e1290e216a33ac13b0ce9332e6658e0f071e381a665c3910726415a662ce0d07224152437c86f07620eb472b4cc186ba00f265cc4a726e932d6199802c8b7f15d4115862906f2) (ReplayFast.packedGroup 6 0x1a04126cd09261e3e2c7bc824d1ed90f262cf852107910ee61de83150772111216bc5ad05ad0f266b2850707923ffa222cff9007a37ba1e4cd651b1d0ef6099813f1df6168478643b9862a201c3d5439b872a364a18ac0d31a6909ce06b8d34833b36a40ce423f877a0ee41cd8e1a814b15440bf80a483c33ffc7d9829d1d49030e019803500623712056c3150b421562052c5510b3e20842908007061205dc05681e1110a217c1679233289a01d406181f9014a33d41e441e190420fa4222878b03c2167c290823f0b4234620f0c59f0a4242fc6d2819c815b001c05683a1138102b600383090b3e2084290855102ee0fa41b6844503c209ac3c5845900f21ad419b90e920f2471c13981f919ea1a5405646b5804a5052340cd09047d154600386b507ee0fcc18481ab0b3e208429085510b3e148407380d50d023acc73b8eab19e239c235ac1ab1042001c0ca83fb0b3e148418485510d2b167c29085d781ce08fa1e4c4bb09820f24762868d1e45156685f8d351aa63dba2a8c0e7062b42dc7bc8f911bce3b9406b88f2847f12ec260907083c34b2ca2e41cbaa7e54cc281419da17e362c6cc8de0800f0c1400340e794de27ec28289f681b30da489b408b834e4e04255400f86ae1ee2003c17b000e194400786310612022c99580d9031a064c10b812f00e601e403d859f03aa14a40ce8e3119760e2c0da86ab0e02357c66c83c90982039c67c800522550366003808b0c9e003c184818d0326221416780d900fa0d4c1b891f3047e07540fc8e310f5a357c0e58cf5225503660078007061206340c9859f034e022c3278885059e116421393bb23e227041c580a701b207f48518cf481b3069c0c680d9259a072c0568e310f5a04b61e483bf0f7e44aa06cc193031a067471887ad0aa2168434a408b800e0c240c9818d0ca2003c3188559011601ec03c812f08ae49dc1c5818d032619442cf86cd04ca433429480d906920c540ce80d5036a1aac38080e799b20f24260832b19f240242d08d9481b30f24073408b800e0c242cf8631001e19440c681930ab249dc06c88850d9a25e4132808b0bae040c0f08015025a0d4c6ad80e7a4ee0e2c0c6819301cd078603e81e108b2109c652408b8612001c328800f032618c40c6855924ee1b34132897907160364045804b110a239c69790c103c2116467f801506a6039e1e58cd901ce04fc2608cf90aa21684461868d1e49154635a85508ab3221413184f104d2013c2ac855f011e08ec1ee8103005a0c94213826b073e0242678c2ad1965326624489c094df142c963400782f6001a442c5d9110905ae013816a800f0c1400347e988f612044f946cd8a9a519235ec6170fd1103604380ae86a313448c3434b94c22a1c22c4007801e06340c9885f1042196c91985450aa606ac9408193031a217c184859f29f21af471887ad036a1ab400383d908aa1c24206834b0bb200ac167852103a607ec6af81cb19ea0f243394007832606ac940818d0f5a167c1359299015200941a880068d7b167c718852101491ad66c18d771af11a563d6855111861a0693a86ab0d224a4c9b28ed08aa3402c8088ea50d2a3cea11fc3711c6202960528d8a8397011469441078b423d2a052d0b7217e362202dc0451a6d003e182805b014a0c9c00686310aa21944a0383f907d2193c2f681cb07f60fcc11f824b14de003c19987ad061205ec89686810096097c01680e50f5a03540da86a90d561ad434881070d7a130436646bd9d2a3a7474586bd1cd11a061318e31009e069c01681b501ca1aa435586970d22041c6918115082212aa110c4c10b420884830455186da0fa42a88153088a11622a8c3fb001e0db41f483f30b3e111422c80790a521544940817b03551546410878b0f5a001e0d7817b0612346406981b50d561a4400392930b42349a139c8210b3a50648ea400f860a016c0528631064e00341fc83e904e6193c2f68651280e072c1fd823f14de0e741cc80a706da003c1b683fb0b3e01e42948309033b0f2c073d0bf0339003e2cf845919e2129c21392812776003c718855101cd003e12586811a8a0b2c072800f1b6e399a007c459082233cc18681071dca3b7476b800f0d1d02b671880ac84e70fa4222836d07f6167c22c807902a614a403c81d5061242fc0bd81ab250238c40cecda901cf34ac73c40ad8aa23572046c6ab01aa06d202dc17b07d236ac135841100b6023493b859f06da0fec0d38305088a109c9dd87ad01ce001e6a480d3036a1aac3488007033a09cc0564007800e021c0838e64888b1854410844481cf326407380ef0b4239da64cc7ad01a6326499047ad8272347a0cec0d3036a02b435586af04e2094434887ad033a4d947364d73826645740da4d498b4238aa222d0d10889023602d808d01c2030c039836d07e60fec0bd83051ae60c346dd8e9f055a3a72046d277064e00341fc836d07d20fcc1fd80a9219e4aac010808d266e0c141848e311b6a115c46f8d4905360a9c16582131b763bec734829d1dd136ee1868cb31ce936d60d384ab1a31016e2cf805b064e00341b686310af636d404880750a5136de73e8e7f1cf60ab44cd4db58b32148202dc05b1b6a083c10390b1219a3d7a6dac05b07f61c5c6d24daf8a8a196a6d5c36d279536a613785a11af7362c6bd829d1ebd369606b85518b42)) (q (ReplayFast.packedGroup 6 0x7de047817b011e07dc0d1826b238d07de2cf8551033212240cc83a106da11640a98333000e023c0fb935922862e0c16b41f782a205cc1b683a083eb07dc92181f485af120c28383f909820b5a241d04d1e5a3b3c082903a87eb4e3c06d431587ea17b20ccc9c1011e05fc252808f0332167c00391432532120c003844722860c52241cfa51f560244222cde907263e921fcce0f1f4a3c9c7648d3925450fa60b88312873f09cc1a88a1506960e760da867d0f8104c6098813b1e1d09661f49022811f023c896825909550e661fd83a084b3023c244800707ce12243188217073e0db40a88459032a052c0a98399073a069c995825906250e7ea02839e87d33f5c26f901287cf0fec0c683a087930ad4158902a864b3c5477c82ab1e1d02460b5809108fa0c921dec0c51c1d0ee645b847b12290e9e6819062862b130418a437f8696332c3e0434b9bee168470a408f800e023c0c1834a86d3490c35e434b9a122f1451a85e1149d023e0478479000e111c8a1831484db0dfc753408f8b3e001c1b4830726ba0654a0892770696008c04792430b3a09b48a181f6873f217c32a436986d217442ef895f02a2001c22c815306250dfe2d08ece86d30da4003865528f6154c99b4369800e167c84e81b7032a4cac8a18313034e4a649538a1506a238c41138d6286a740742d09074849b1fa44e7847d138907560ea8483049a400a1a8d0a71ef50c962828bdc862b167c66e83c5077e2f1c43f8bcc84d3151c2ab839e84bb151c2ab83a6801f0dfc65a800e849b094c7e8423f81ee52b20cec0450339082e0a580fa83c3088c54641d58b56120a058c5f50eda02c20e4c50b0a0a2f92056c7ad0159071e1b4834e838b039c7d184b31f4d04a614b881a820f08bc99240ff898e132463f40e5838a074a06cc2cf12420ccc44240078616001a054c3bf1661022ea0c86bc80e30bd436f4007860a001a01ec033027244aa007c02d07ba0c92003c007001e10ac04580070296003c215826b26b200f49f8935101fe12ac0108485241a02a40ca403d801e001c0a5842b19fe0c2422c835301b24adc32783bd0c62069403883fd07d60fdc086818d09c60f242f694ad141234c41d082c704c600f4126912b027e342498790291ffe09447254071801e001c0d2814b085633fc18480d9256e4d643278651077a18c403884890d9a09a495b83cb013603946bd84c11a4e089c7a940e58a1614145d7409b877e30cc5338ad327c2307a038c14b08b201f41358cff0b3e03941fa83e7032601c404d91d52781026e026811f058e026c2f64071832634c41318d091ac60934113807081cb085c65d8194812311f42408bde801f0244003800f011610bc91983d90c62167c410865b047e43342a2855329f2365c0ea83f504361112048c007001e022c21783d90c620fe46cb408b8296116403e90cd03a2009c0e3812b0c2e0b32007c59f1042148404580070296003c1fb825d012210bc32d85450aa653e408680e5024e041c0ba8d150359041e68484110d023e446f38fa71f463e541ca8d2481cb04944e04091800e003c08683f707d60ff4045814b0c6204ac30b941920f244e42a9854f073e17b416383090889003e0e4859f000e09741fa8489090a022c410814b0c62082c2ee864d0c2a185c9e3845904d604a407d8027004203948d9807d035a07dc05e857b012209641e48273001e34240f08107062a089c75c8d871a86373218acd8b19fa19d47c141079e62041c6ef8d431e81082e0e492330912082a113d27521964d92105c3091a120784105930e8393022c42f865b0b3a154c2a294f91a1201c40ab81951a2a06b44e0408b8b3e208429081c880e315a4045807083930ee40038327001a0fe41b683e907e6052c02686310ab210bc09288df0242196c1a8829b1b5e154c0e483370612089c18a807e8ab3001c1dec36d04010ee62cf8007064e00341fc836d07d20fcc0a5804d025210b421788df2186196c1638daf0aa64eec184822700fe270418ac0a707490886a69850282d72e3ca048c7c814b04e435c4043827e44a201ec049008e010c7204007807a18c4052864f000e0ff41f58d96800f029400383e707ea18c401e864f1b2d001e003803d014a065411081d3094e1284011816a8443088403e81d4847f0dc4893422188b201e40ea420b84e2293a01ec30500790676024870a807b02942cf8551007902b66798e67026a39ea045ca35261e0a441388235078a337c52c85f50cd901c651a930f0522161411a85a329660bc201ec309014a194400386310b3e082c038848907ee05fc2bd80ad062a0ef40ce81e11aca00f41b49319084e42d41358561069e506c318808b04be1c320cec3bd0b4234f46d182111b0101c61058007061202940568315077a01c40a7817701b24adc1e4819d0b4200f6504800f1b2a00f49b68dda833b36441dc40718612001c052820b015a28240ca82210b420ef418a819d084e09ac9df8071047d08861de831503c2368c1088d8284170c24052800707f60fcc107819d014a001c1f983fb041e0c24105420f87f20db41f983fb0c6506760ce83bd01860784107820d1b19083e11086931a4e13049498f2484171564108820f04163eba2acc19d062a030c1de85a106c6360c6bc912b1a0e012477f455186e214a49dd807901b1029618280a4888b) (ReplayFast.packedGroup 6 0x36140bb8191031a4cdc6d98cbd074a0e54048401380be0c2418080ad01b601bc898908f0502115422b801280df017c1808309060e01bc05692770b3e100c06d804b018a10ac21388650596115422b8909151a02f4061875303220ff41fd90c105ae13046a040c580be0c04184830700de02b493b80db0096133422a83d908ae242405e94430046058c2178125053603140c885ac818b06540fb8314815b01bc4e0805f060e0c2418084110d2a05ec0bf81771a6216b421580ad01c20412037c45500de017c02580c5022a423a062c05f06020c24183806f01b6012ca6c80c510ca0dfca26811588ae2422062c05f06020c24183806f0b3e100c02580c50856109c22b848912122a349958399018503860da84c10d01030e056805b03fa088c10d8d3901860d4c6ac912a818b036c02581ab085e052c0928909265602f43a984890ab60e0c0ca406f80be09cc214830900de195484e9141084e10ac1c583070602104487080c501c206440c690e881c3167c0ce80ad022a038414581fd06a6035409641159a620e9c12640c58aa61514a25406f84e6109c21584230716017c18383090602104403784ad090e48340bd81771a6202b4062406f84e6109c215838b00be0c1c1848301082201bc0d380ad02f605fc69880c5822a06d47cb80c486db159c87988aa84e7017c18483f304e60ef41b643f38c2a195a1dec3e126090db602f830706120c0420881af102e3ea48258f2b20720354326427380be0c24212842f085a4c1432b8273091221bc40b89d519d2277a139c05f061210b418381ad02f605fc1c5886f018a156425a83bc81e316042bf8a0680bf017c0c5805f02fe18cc02f80f1193109b648b870883ef32fc6868d4119ca033411340f180be064c136837100be0fdc238845701e23a241868ee681e3017c1f9847104da0fdc208831327ae0a9c13981f706da35cc078447184da04949eb8312874f06d408ac6a90d561a5c8ac83a7273a045471643a79b9e1d9c6ee436d84e609340da86a90d561a5c8ac836d1ce604546e7436d8ece3b4c4a88ddc86831c1c1a0424d9d1237a4799824d1dcd0d4e7448f85053a3d82136c05f032618cc02f83f704da05fc0c5836c822b1aa4355869722b24a1408a4351a2b21f02126c76722a64e0a098c0ef2641039e1388a4c80bf04c40b8859f00be039c0988633030e0c0c1d390c703060d4496d824d1d923f2414e903686a30dc486385210c320d442168352874f167c02f80e706e204c40c38429084e0d444e0435388ae0dc41a986530a4104c62cf86330262039a1a9c8170bb50d4687485290a42086427d42d7a0c60d5c1d34131a4920c4a073c131030e18cc073842b06a1039e098845707b21154319805f02f6063416b847101cd0b5e098818d08ae115431982d6826304c4215842f07b218cc02f835302e2195c23888170ad10d4e098842b0c660d42098c6330d160c0c1a9818302e204c21a8c56906a212d41a9468b8c660d4c260835081cf176c0738653102d176e766830d1e55039e07385da8d031aa434b8ec90ece3c9a33fc921059d03460688cc08c9f180434545438c5a150a2f0c1390ffd1366316943a888b15b467043e985221d7a07cc0f919990e7e1aa87f886ff067c4db434b8be62042197c619124505b674882411b95017e20883e905aa17840bb945f030606341828695293a11541fd82730742332c02f93d702da0a9c09280b50c9e0cbc7d28d731e4d0cbe5298271261d017e66583a104e60d4450a8353069611141cf837f010a294c02f867f0cf64dc437e86a1065e057c26c847d17f517861f4830307d2167c92483e9060a11540a9835306a2178416bc26d061a122c21582d71e0d175e30e870887d3175c0c383e885af09b42b4830d08560b5a1f4c3130bae0fa42cf81870d72197c2ce932b0d29175e35a81830d0116b6a1685ad096a175a35cc6b90cbd1ad60db86b48d731854a1f46b587d2065234ac1a7085606b2340c6330625038e0718a8504c916ae76685ab207119462f895068c9f3c1c6b98f7a87d318cc1f4464d855a35ca319c59f000e197a1e1c3c31ccd178625a8568888b41642d0900c818b111406241059d123e1477381051f19175e2598fa88b5b13047d440c59c7203146f445ab853a3f2a098c26d142a0d2c09892890726168e068833c8ad341dc81045599cc2031470943bd877a397a2a8c8ed0aa22ef417a8b668aa323b458141c998721254a8f416f839205ba283c2671685138e1c9838f1c09120e2a2854d04c90fd686691f905990cce7d385a11eed082e30486432222107a0e2c5f5216506c6019918c831315942b5850282df2fc45f4408f811e0634199408f866605bc003808f03124dd48de921904164fb20b7c1b102de06242cf8007011e194c29085d7038906c60b78c9883130ccc04780070cae17442ef8189241d05be1998007011e05bc8de932b035d05be0d8816f066506c6003808f06660fd40d843f981a6089a1fad1bd26550cce1998489000e0ccc04790e90cb10cce19989c086db0d441398227142903c60788f1a8667001c0479375237a06dc199820b289a06bc03a83f48667001c0479375237a06ac0d6814b0256008413580bc83ef04e40998e72833304e409f8eac811f023c0fb81750332023c0fb81790731066604781f702ea066216bc5a11e59))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0c2804500de0fdc994406f831601bc997810b060201be037854f0a8e16cc05280450bba153c32d865e80df133c0c9931d01be4f645f4800d00de072c63e80d0839700346688d1d02760342052c0451b7212ec69f4045808a4cbc0c880a502170c246c240a5860201160c8818b09a6074c02280df014a0c140c98c6f263200341938be9039605fc16b8ccf1932089c27f40a5832631bc0bf931905ae2f948668d5702160292022c0df001a00dc26783710a421e549b38b8f03fa087c10c8061176601140c98c390cde4564636912b2a6531b6636806e87730ee423e84811139093e6b68d61049e331a02fc00d064e133c6aa805e9933003401b912b18fb04e409f8cd697cb00341938be4814b34fc67180a51a1531be06a8d17019e32a2636d33b0019035e06a80d71a2d2fa65f49537040e351a61cc35d00192fc66d684bb1a6506be8aa81af22c12fa6a9b8d66808b011c0228cec93c327744f0899a91e3137c4784be59aaa54842814b8f8a9e151c5c74bb39766347409a8ce6976704cc09f8cee8e370ebc38d4b11898641122d3c5a717650c9619282ad16212f8e1568f2697bf11c450949e1935e099c4f04437886e08fa5eec477089627925c7c42b171d2f161ee8408975f2ebc302860b14212ebe4d385ff13552e3e1cc8200970716dc112946722861a2c366478b8f163d421e4cfe707923c52345c07b00fa0baa0eac68b03a90b4e173861705a51b3629285b68d7b0d8c1b08caa8ca71b3435e86531ef92d7e009808e96b712ac9db84ac91a34d749c742d391a20b4a4e6c971130625bc133897e881717442054407842e101a4ccc9d1139a26b413389988d8f18143634b35841208447e64b11856a3f72584c49709223052073c0e715792b5e51c8a49144a0954548485f90be2aba3b3c7671c192b3e7de9003048237fa555cc77091e30d2546c4fb21f129be276952c82ab115c0aa48b7960a22dc55d443b8bfe182c21d444187b21102363c60116bd10ee3038b5a87631b1c21d43ad875a0ec472a4a53896e3dca2f0c5e117c6294a0fdc1fb03f2008c03a80bc90232c444088b628d9b0504366426d8c3209b2529cf7d027604fc7404a4f861e1a52520c5050a162bb251ac48f0b7d101ea0384068493073c2b88248942b04145be44218bd60f3c19d860d0e42439c2104a0994122f041e28c0694130efc92f47f7845e18bca12433f88960cfa298d0b30fee1de429891a093ef13f419c92b705b9275631084fd176123b616e88ed29891d1e27e82d11659093617c824d0e8d27161db94c693830f44246887c936f17d419f495f8c56163c1158758906b20d4262471b86ae1c6a41ac743106925565758c6d03b62d321a6c02b0699248e2ba8a7c922b48dc92d925314ad23ce2f885f9193d23b61688b0891cf05aca0541afa2ae10a207dc1af01f606b2205c5df0815237e2f8862090230be440848c38bfe18245c945078a0e318245cc253247522de5558267160122aea778c32910b47ec433d0eb24b521962ff945090bf2b5c5698267154502c614880b0903753ac613481185ee2a9a08ac4c702291cfe147873e88431084a86453f8a7e11aa403c50b248d14fe317853e880b177420247ff8cd21fe68c586390aea140a3f4c5050e911efe2fc8b348f732a2434081f10236329a3d6c201034d1da61e892d28cff4a9c13140db85f2036c3b445e99286422435a45e78a96154c2d745d5951219fa202c5d50bd2179c20247ab9492112c520475f938202b23a9c75f0ea51e2e2618f328ecf130c6f4475f9ad21c1a3a9cd691f3d1c36000800302bd021e04280871b811c2e0438954825b15e40964707896e3ea237ec3dd242a00b237dc29110cd1b7e2fc82910cd907260e481cf14d91b3609b81431db51af609f81331e111ae606a8cb28d171a2c26084bd1c6a093c7b441b9a24606e235ac2f921351a2e6828f75097a3dca294c52914191a060f882ca8437086c506465798de3e8c25e8f9c8a5314a423b40af818e02ba329c1351dbd03162ba80c48c9b190c89a858d0b1e2b3a174c2e905ce01fa319cb7917f6099c590438191020e022f7c5ff257a188a2edc5f30c4511c62388a0e8a8b4b5c2d944b389661512159c62f056511d60b284748b73156493944b1896216e22a2c5450976176a2a2cf99096e3e82259c4b30a89176e26190688b733e9483684b920e5156626084bd1f3d151626084bd1f3512c62588544881b031c2064557a10a4bfa2a2cfa9097e41ba258c4b1096a3e7a294c9b904ce269227dc54b0aa616d2238c9bd04ce26a2217c00d0df616e46a64429960a456c5df408b894e5114092859901150b3e18282ce86d3450c1b482cb042a0c4a211c61923d90ef61c7800c874f4b3c8449256874b083467d43958aea0e521ccc3710b650e56117866c86ab034c0668df486a731d4a7a8c78862b0dc42db42d7801a0d7c1aa8d9e853704940f282ca84e70b9c189424d8de24ec2111c74705de08bc4b6421b93720be44c741f7a09612ec7c6419d8c7a17bc31d419588fa0412096d0e90b650456903856d11721e3a082d0850c761e1c394907f0ee5038624b878281b742244a140c58ada140a061c49113e102b64e583b713b502465db82f915f901be6588ca3053a32b202fcda1123d004e02f80130612167c180800d265e155c2a384cf2916) (q (ReplayFast.packedGroup 6 0xfe0db8f7b00ba3c1c099808d036e3dec260901d0106063c0419159007e39240db8f7b097640840d183fb1a95020e348803f1c9206dc7bd84bb2042068c09d8f3c80bb00fc72481b71ef6069425d9020807f00fc79e805d1e0e068481081b71ef605fc041405d836e3dec01f8f3d018e045a01fc03f02ae02ac0db9007034e094c7eb92a7232500fe0db8f7b112600fc78381330d0a1aa495c403f80ba00fc0db8f7b11261a143548157018e02ac0d68141086e03dc0db8f7b1aea02940a4842b0862406413484bf0802407202ec1b71ef6224c34286a9018e05c201fc1b71ef6224c34286a902be06dc7bd80c7112601740c382a7029a00fc17541878d0a1aa40db8f7b02e349d4753415fa7b640020a0d001027e06d202ecfd7036e3dec44986850d52031c0da81b71ef6224c34486b711323ed401f805d03ba06f40e8411386d629bc276834c807f044c01f81711e79045e0bb82c4807f03a401f8117204104ee9b28ea6822f12ec7bd403f807e045c6fb80e91ef607f40d28f07041e4e4a01fc0e91ef6045c6fb80cd006200fc09f81fd087244ac7248f7b218a10343559159076a1f0208bc19301d201f47bd4113a90a00fa041c4b5203900fe0db8f7b007e064c03ec4c1203900fe80081b71ef637dc066821d1f6a00d403a807d00f223ec7eb81bf044a408c0fe9007007e39240898f07034a067c8108f3d010a12e480c8141022e04e475383fb201a020c33d86a1032240749b8813a82830d7c1ad900d101a404a08bc0cd1fae011c895411383fa01d403e807911f6089410e8fb51fae06fc01a81b71ef637dc803803f1c9203348118133056a050480c934f0d3a045c08984131e7a068c81041418266401c6fb80cd044a408c03a807d00f223ec7eb821d03fa05049be8ea682833ed401a804707f640341af90d50d3a044c0bb8f3c810737dc04280cd26de064480e403f819a3f5c02390230106094c9b186890d6e4aec0ef82a7056a137412c8f07007e40640a0836482773cf4810845d02bd03a60c18ea702e23cf40748303200204ec0c3818b1bee40741c9928b12a10ff69408e4886bb12fc80e42c5954a3a9a107c36106ae0d7480c9013041e4032160cd75028204fc0998139203240047838ea717ea4fc416282c107fa1094134439f9cbe0e7c729465b906638a22f6c5ff245117962618ec28bc7130c81845dd866a0e822e9c22b0a85044e07782b5022516be2cd90d0856339141588e2c8b4f112c23b44f589ea4e022b7c4850b5909162ba85070d8209122b0c04d234d14be306852e88bf162426483790c5e15d411781070fee1acc3c3845f2461155e2bf87e889a7134c5ec8bd717aa155c3cc8669211a29422abc8091781134e5eb89c3036e15845b6874f0f1a1d0c26994671411134e58d855715822f542698bd327c62f42269c65d09a515862ba8a508aaf00ec17a88530ace11f45e993dd179d14be19d84c90c5e0f441bc876d26d61acc38888b90a5d153e398866b0e4a119c26286b9224910de16484368a8f0f141df8bc28a430a4429045378bf2498484645218bf249849d645078aea18e227fc6090dce126c1e8909289cb42348b988068813174c2f2840889c304dc94144df8be24bca166c5d90599134e8a68285170513462b9856d17b5133e17c8aca88671814926442f8ade15dc281440587b250f21f8c50717310ef624e89de801300242d34383801245a2094c00902510db6004928e86b300241c14341801242b216bc00907e10afe004843284ff00242b04269801217b212ec5750ae6296a127d307165d09362c0836c843f16042c38c8e842f161c28092ee83a727a424d89f283971d04a36418584ce2dd20bacbb90c6e2e120b7c6010afe13820aac2d105b903e62ff862281db17fc87f40eb823a0552072c58f0499037e23e85568017034c00540d78bfe1b1a052c2bf01f1020623f90f1223a16ec1bb85c528ae119202fc05f28a50186072897880bf14dc4994045841a139201bc49918590036240886c801300240228183042d00260068327099e134c0048067009e01446488037192a34ec48f81d1264500de004804d00c23244028804f0082012c0338045001a0c9c2698081006e12fc052838b04ba03b40e8805f01ae45bc10b842f02ea2ecc8998a4f1085035e6488051009e00342678d4f0e6a135448f40a5806e002404083bd039500de00480eb006e10448b740818012324402281851b6100de648805105ae0134030804f00820114006803719ee35846cd8db10266081418b84df0682199a004c045001a0c9c004927d1206043402282168013020400484fd0a9e151c1de816f014a16ba004c0df008a085c0a78081001a133c2608d3b2a7654441b89529150a0d741c780d726ce07f410f8d131a3a011c0c68ca92a6600241718a568103003402280df042e053c0e98db106be134c268810d005a02045f893191b360c5c341818d196d074e0228d3301aa003401b84cf2a761484a8883712a5235b42cf9367150a07f410f8d7d1ac204fc0238c3904fe47346a8824b2656093a075ccd519220144027804d008a133c6d88d611b3603ac47841cb899e22c44538501114506160258051008a00341938269192233241c78ca1113505be267816f17ce0d645f7410b8e320caa06fc5e3008a1012052c3090b6501be1db88ac808b) (ReplayFast.packedGroup 6 0x7c034919b1f8200d40ff810b207a0cdc1c5871b0d1a04dc75a83fb2089042e0278fe703fe014482083570096002c065804d1e2a0c5c0b88eb502e6042c1e64173871e0e44823818f1c0505c61ab80cb0d19035e03780cd0096002c028811704a6035c10788468293012c0058051009a052206bc06f01ad05261d78f1e81af0334025800b00a2045c129886f0916035c107882f0f6206fc0db8831293a208c1bc83d10fda055c23587330e621bc43c8882681af4edc066804b0016014408b8253041e035c0df81b3109a441c3f64117875e410206bd3b700a2012c4378b5b02e6135a066c04b0016014402783af1fd902361d7902e806f0cec306804108fa438ca6680370e5e1cc422684490e9a1e443be9207077e0f0410287a90ce101be0c2814900de023423b80cd01ae244446d85670bf2232c47c84a70fb1035e25287d8819b197c046c06f030a19744b188db032a24440d18487037e0c7a037c1850292019403180410036006400e801f00ce01a4046865f1936330c03784a5094e06dc06b87a918a6242c06688f481af0194034845901ae11e423e86570a0a241a06bc0d7077e230206bc44b077e21fc467406f8036006400e801f01ae045c0378c52822f35bc06bc48901ae12ac208865f193605c42238007126a061c300847d022e24920b8c06500c6019c034865f19861f5c64d818b077e05c20c5c6570a0a1f4206bc04f0096035c184826281af0194034865f09421164243806300ce330c64d828b0616013c02581d50cae290441e408d830a052432e81bd011a062c18f408d841e19742f8848b00a2013c025804d036e069c0ab8165095202341ff84430fe20a343db80c50cda14ec11a93ab109902362f88051003a108c06b81df011a11f40ee41df80a2013c0258897109a21ac4a388eb05ea38fc1d78fde83bb21ec42c93a910610236841922903ba21ec0468858837b083c32e81df0379083e027804b28f1077e2f8848b009601340db81a702ae05941dc820f03be225c2f6887a841f17c445e85ed1139077e026804b036e069c0b283b902ae17c4245857323321e1c39481dd046a1b7a0eec84d0e5620c20dec65d2a4a0c7a0c5c487095906160a4895d030a062c4a7418591221974245896b04ce218c0c2883f1282211c89a87990dd206f20dfc1b702ca52720dec23505f246ec0ab81bf0fc106ce48d887b05f220c20d4c29101c9062e1df88e282e7128c0de4149829205cc3e241719936233c0328063009e012c0338069061e0c4432e8a8904c6236c66188d510ae20ac2f8817082e70524471818b24ce23040d481730832231a0b9c051009a11f40df815708ce1ca439b93ff036605cc90b84c4837f012c02690dc8353012c026848d118e059486e4149831605240d481bf077e106448541bf8cba062a0d4c7cb076e47043de4149891e062c028804b02924e4472c4149831606a40258051009a111c21e88fd08fa052424483b709a506a6028804b03524e4425e8e5883530144025814900a2012c9c88e59089612240d1c3b71161062e025804d0346062c1bc81bf03ba12640ef90f7148a1e6423c9101063e4c240ab81b70351077e025805103bd07760c581bf0346014402581dd03bf11f40a483b7091222f20eec18b037e068c0ee910300a2012c269847d091205220eec18b034607742b0804b00a2013424e865b00ca01a41fb830d1c31077602580510346062c0df847d029106fe028804d034625ac0df88fd0e1218744ae886304ce22420dfc96b093a0de487b8a4507a21e6423c9101063e11ac0ab930c831706fc028804d0e12062c30e891112362164133887a837f068c028804b037e05240d1818b125a12f4025805100ca01a422c8e58837f062c24483b7113906f6243831e834701443d388e311d6010400d8019003a013432f859f0316231c23e81a30922230413685610e12236c46784470bfa17c489a87390f3643c441a41a388fa397446d418b890a4dcc0b2831e830f23d4446890a830b014402781818b264f320bcd4670b2a326c0258067050a47520b8c505009e01340ed91e30dca3bda0afc48f21b1053630783ec82930eb45d64141889612341e889b71afe1f9a09dc4bb14a504d6308813188fa270208bc56d0a02137a074c74f23b626da068c5950681033623e83790eba1ca439b872d0e861c8424c83d10be2180c22590b30836131431280d5077604cca3a40a5846a14ba046c2930c1617a2043cb111f19020e0c28bf880fb1cbc3ce8772801701f472683031c7201f4726804f1c8a013471683011ca2002c01f407d803a019c03e81d11c7901f603e804d1c5a04d414e8e1d030606340bb81911c7237047178e5f010e04c4352869908f60d4203ec07d01061a4c0268e2d011a4a4c70e408d809a38b40288e57082a396c0278e45040604d421c83fb07ee394c1cf870101a21fec6e081811c71020e0288e5706ae013c02682b10f4a38b47228203026a10e486a83c110ad01f6026804f05aa0b2a01fc03f01d23dea02eca890f6900fe260901d00ba3cf40bc8ea7007e12ec810846d011a12aa02ec03f00ba01f4041901907ee089c753408d81064064208842b26963c1a041c08303220d72041cea7097e40740bf8f3d26ca020c6fb80cd007e0b049bc408383260d7202ec0cd018e0ff46fb403f807e40640db84c31ef5))) (q (q (ReplayFast.packedGroup 6 0x1bc4361874d0da61e4c8a185f91256423454886dd0522162c11a81db0c1e22a412a9223232205348a88257057a083416c80f30192105c1ad91c883b305949c0419d8b1e08ac0e78571098e18ac147860b05f6192c3ce879b0f4245d4497875b0dba227c26d924716b20c7415e83d706be0cac37f819d03b219da1d7c00b09510eb613e86cf0a310e7e17b93d521121cea1c9c3d10c0613248fa87ee8363049400581b082ab13f42808154871f17d49609246862f0c5c52141eda96e4b740f68916864b127419243898f3a15ac95f437d93e60ef4509437b8b6e0dac27682190d99060e0c187e5137e4eb44e68365875227fa0c1c18306ca0cdc4cf826713650d962c08baf066e17c42b3848113324704245836483070cdc2f885670c7e1e1c83f89e1092e5232080c1831a0101762f58297020201721b2d2fb08e10d76a768c9c86af0a442fa876e86ab13dc36d843286a335ac7bb405f8b92172c02f4107845e0a4426385f50bfe18ac08386b30eb6118487a434d8dba0aea1a0c477066f0efc4ee432589b21e7489a431784ce28ca188cb0915550c3e5aa830f13420c5c59b831116a20c7e253930a862f2d5418b830f861e2d5a18bc31116a2197418f83170992450c5a7431f87a22d0c2e683cf16aa03142818b530be212145948b0d076e08bc58e8c4d0cd90c5e5a9860316aa2c3406287be86230efc594430f86220c3c58e431196522684440819516850c3e1db8b28819f033c13e427b819209ec8b59342861b1e343cd920082ef135428d406d8f2e15a423b403787ee0c240a7803706e2179c0bb806d07d611d2036c303060e01b425485ac80db05dc1839467228208fc0364177829e00dc1b883f706060c242f3830d095605dc99b430d86120fdc18385ac8607115c22a803683a7074c50942eb8f1a1d0c3c8848d0c06112c4db854e85d313f42f990b285a717c406288ca859b15d447f42c5802612c2160c199225506be0d78428856b12241f3427f8b1a09fa14fc5f5053d0ac62f98784816318bc05842af8812101a13fc58711d909b62ef842084b32de406d8ac6848b2bfc8254239a08e2f8c81b4233864a0f2207ec0fd1999087681590450c3e4132107c5d9101d08162e882cc83ff16142bf8afa83bf17fc17c886728a107765d8865e83ab096c84741bf81964d0a0dec5a3251106ce16382c906b106c68f790d10881068e0e78982831f159431f878d0da61e3c35f91750522073c11788c5116a1d5c40394f3054a1434287818e833b0dec1be86608023004499a418f855e06c20c5c121001d061e1df8c0e82f30efc60a41718cba45320a4c179156605c40a48abc82f305e45588ab90896180c55d8ab508fa12341e894db11121e44147854e82e305c455d418588fa06720bccabb02f22adc1df8aae82f305c455e81738c2a4e8a0b8c1710f3219a48468a1682e32ae44048aae829310644c2413b8b8a119209bc38904fd01ae112806a803f007c7be84b71f0104ce044823504661a9a094c1650ee9045e1178244821712548599269226903662c9851f03ce489206bc3551eee033c6f240cd88fa17c4298400b801624c2057c00b1789029600586fc80ff002c174406f80164fea034c00b01b1019e0058128801f002c00740658016207a031c00b12410176005891c80a3002c1f1404f8016244a026c00b08e5012e005890c8083002c48440378016241201ac00b07b900b6005802c805f002c03f401f8976178a00ec47d1469006e09d8f76803334447c640178aea03a2005c0350016006c00c801d003e1f5c0208c52801700dc0378017005e122c025800b00ca018c028806700d203340a480410fc6045c12982b50f621ed402e907d0fb20b543e885f50a0a2e6a020c06f02920334025800b00a206dc7cb80d5026606d435486850d2e045c15a929726c500de0378017005e122c025800b00a2013c02688eb0f8a16040db8877293a055c01b885715120b5446d85f5173613f428284f9119d00de17b87711e2a3e3411c8133015d00be028804b10de1f140db93fe802f00d4037804f1936005c0178037237a4dd4467882b10ae076c7f3403791aa005c01b808f00a201343e288c1036e2c448f04037894e1f12017c06f006a005c028804b022e002a00bcc9b00a2012c0338069008200dc2938017107a20e4282800b20ce0ebc415401780ce326c03480370a4e00bc2f8804b014a005c00582530199029664d801d009a24d4443858b05ea21843eb8a89274a0b4c9ba8cb912160a3424588f5014a235201bc7d9005e326c8a0893911b600dc47c402f805e238a00bcc9b002e14144674017809e012c00b402f92ba019c64d80690a4e0104031828b129e00bc41c880504e200fa017c05100961414017800a8083326c028806700d2427430a85270082253c4a088e311fa042c4ae404180ce326c034909d0a4e1854028804b009e098c137804101ae221c16e888b10f2042e28291b881af012c0278263213a18542fe826f2486326c06b893911f21f6401bc1bf006e244206bc10b0b12035a085c85d019a0ad40a440d78be21fa4430880b05261f5c22f81bf1215010646a88cf0aae236a01ac06f01ae00d402091770c2e05e442b882b05ea21da020c8eb0082083c415404185f221da01ac06f01ae167c028904106ae012c00580cb009e3f9c0268f150082) (ReplayFast.packedGroup 6 0x37c07d814b0152155c1df8b2a80b703a425283092282450c3208301060e0694201836900b6092c84e859d016e08cc08080df077a425407d812f03920472080c4030466037c08081c9811e052e5968b6116760b345a34101a68e040409bc5df0ba254d4205411da39e087417f86f30d5243141af87fc820318c419883350af604da07dc4770ad60fac5b28b4911fe2cba02dc30906020c1c07481a506d2450420180dd22864cac5438a61269a0a2c0f0805b03fa116432986bd0466037c06183f708ed030e3fe80c3239d03a61848307002a0fcc98591bd26ea03a4a2180fb150e0374a1340e9a2860fcc320826f0682113408080c793ca155c4f1401586120c1c2358014818700c4a6f4015a9aa0054870830906020c1c06185ad032207242d540c3925a3f2a020c11d03550056233830906020c1c0208015018e004c061904b01d211541de821a81d3115c063c309060e1d4a00ac309060e1d4c1438289050a0104233841106120c0418380150296423c40b82451e563ea473080c71ae5005600a908f10de1092020c309060e0104181875280830c1c236817f0356049408e830901d2119402040e98ea607dc22380130aa206bc40880c501d111b618383090b5911ae0bf85ac88cf0c1c184856e88cb11543a94461a786535207dd14126164dd454380fa88bf2e8c23e8bbe8187030c506445d8c2e0fd2226c3c91425112630d84f28887283c50984418bfe036a21ec3d329e60fea1c4c5810712220a21bc22f130110ce28589fc87930f341e44431a85e28121e6c59528ce0f32214c3bf084b26bc3e189df12ea42341d489d6809b1214026432f8b3a0f3214cd2b527e64acc0f88299047a0cba211c98f290626e2210c40d1491061639987930309105e5148a19144e065450e439d9f3e03542dc817f0322064c3c58ec31c1a04e41ce91f719890d7e0c985b8827b3a246f48e391f3e04f494481bd0d1e0edc6b8417786be05da20ac02303a1104e175925a821717cc280810a881b13dc3cc8e8f227a422a203c491092a30fa1ffc5c90b8a1d621fdc1cf0e0a1b4c9238b590b820a94108835f0ce90eae2cf865e801b0fec006833704561614138856b07fe46ac2038bbb075610262fc832107d5101e2b582a9190d0eae2b58bbb211a1e1c83f862b0456093c16e913527660eac5c343ff8d761afc1f3878f211a2eea1fdc00d07ee327c9f08c88801b2b4c0a4859f07ee2c0c58083410ad644140068ae711022b121fbc59f07f6052414883f687f70fec1fec3bf18650fee9f083bf183d0fde1a08ad30b062c042b585f90832141c1ca8ae70f1e4fa496a424f8f0e453c1fb824f077e30d41f38ad2849f41fc00583bf049e30d21fbc3bf170d0fae62c8a7507d6316c5c98c0515ba15d462385f7231647ac3c78b3d22ea0fb462786070fba30221f6d4d105a1013e0db804e87d70fac1f6865d08ee0efc60443ed98b230f423e8b931812450c1bc8c4f14ea15d43fb8787246d0fae20c89e687cf08d417c858f0c890f3601b865d03f30d040fc89a514160f349768bdd13f215b407443e1872a25f21e6c9b913e2282c23e87d513f2481c1d4897c83f30d040fc85f12a0e1e343a183bf13364f8c4eb42d986820b644d28a0b13b627c450089b9245e0a3c2f8845f12f90b661e6850507c20b641df899a87c314142bf84c9137a26a44ef89f306f20b7c3bf92c913010f361df89d882a319a4846897c806f450c32a8615006e0d040a883c9941607e61df89de82a304044f283bf13a50406225810113b6266c2b380e88203112c2f88101077e2802080d1e7117e27e201bc6550c2a04040a8826b2286071c90c935d271e05c418981f9017e08cc01b89a31336267419d8f1f250e3afa080c6590caa18542558101090a16e2080c6550bbe174408043c18526117a1dec04106250d365308a8708b216e20edc5052922076c3a6873d0efe12f446f405d851e423429b878d26960d32004c54d0a9615241688009256501360b483e1009a11bc02e81eb0476154c9fe43b987722dec5bc8b770bfe17c44d683c907820ef497d43c187722dec24583c109a6127c5b543c187822c1c84c8b6f07722dec5bc8b770bfe0f341e4864307c71e641eed1010cd206121e4c3b907922dea1e6c3b909222dea1e4c58d16d50f065b58b790bf20ee45bd860b0fba0ef62b68b7087730ee44d6415182a20c1c18a43b987722dbc252930b14a90ee65bc83b909a60f445b5847d02be1cc43c8920716e10eee23e83d102be1cb439080cd24e21fbc4fb43b9894e4c2c50f8b74863b1334a5781ec82472ef418e8bb8805300a401081230ba90ed653e847d15310dc625794d4863f0efc5c5431d962e0c742858baa863b2efc16cc2df0ef219a49d6415386e2054c01742d3976e0a4c5b040df85a6037c068831f12dd037e4b780df14620b64a318a3285b328f451781951475037e51e8a3b01be0c744b740df9466037c51740d181a20b4e16c8a3681a30b4c0688a3285a728c451d8a2f05a628e2068c0d1145a0edc51740d181a208a451d80c5225a055c51d86df14550c765178881076e28b216cc3bf145d0af6301844b0a9d05360a68c15091a302200dcd6b0035095e24d839e829b124c2478c3c81e7076c16e40c98ec24f440648b3d165e4f74a7e8b4908fa16fc51c40c98c520bd454986ed0dd6)) (q (ReplayFast.packedGroup 6 0x40b475d829d1f89034602380490fca139c3e7408d84f210b40be84b3003e0afc2008851233a0a742618fc680db16dc036405b903a016c42782f910d1016e40e82fb05ea2252025c5c1061d00c64df89830bf20e5200cc08d00b60064018828501d2122c02581a91601012e142848b0096289417c842080970a141378c0500962bc2046c0190bfe016c018828501d2122c137808d01a208bca4185ff050a122c07893cf0c8503c6142826f0f3a1afc8d58af281a3036c513408d811a034406282a881a317c42ff8a19018a1f72046c5f10bfe15d43ee8c0500962b3202dc019006203a424582850292163c043862b00b6128c0468bbb14962e245d080c7a3f60de43ce90871751023604685751486065451f408da7562e7c8828b86810f25c44dd946f1379016e14281490b1e122c46186430f3a1afc02d82850292163c24588c30c861e6433485f90ff1016e142814904de292c11591ab1751006602d8031050a006413788f30ff21e3c3c686bf011a031c0688983153e29e4281860305220acc09883cf15064fdc52d83b7010d0346137801900620a1402d88f30ff21e3c35f80c7011a0a440258c8913fe312c301813118ca021c1db888117d9031e5268bab27ce0522046c01900620a1402d88f301d209bc06389bf149a02340a440c78ff21e3c06280d1046a03c4063898281e31fe43c780f1046a031408b80c7034503c611a80c513fe031e25180872a2e031a068ca2900962bd2063ca8300963192043c08714d5023624584a317162e8c22f85be80b7006401880e9018e016c61b844d11020232063cbbf0c5e2a841428b05045611341378c5d094630dc63c859106f20ca464540918c3a29ea047cc37011b0edc5ff405b8032104425480e880630064018805b011a0efc61b408d8062016c00c826f077e29ac18f80878096308a018c0e90062122c1808307011e11dc0468091010e30bc09290ed102647ec5db828d08062a643cc941f034d024623b85f101d2023425185ff0032122c0638091032a2e12048c2670be217fc0488a8f018e11f40ca81df165a03260058ad0818f304c53e80c38aea1f72048d1350b0e1e6497d83dd1245023623b809101d2122c00c8477011a2a3c2f885ff0ff21e343c3874320fe47ec3218c07170a163c85982670e8e2b42046c4770be217fc0464091803203a4245808718aa2a645db83a70bea02442548c2f21ee1e6c3a190b309fa0b4464783b704da4fdc5fb408f81d200c4245830906020c1c13780c7011e004c06480c307fa145428b91cf077e0f2c46e88e10b72064416040c98b02159c9d585f9275a4bec30383bf049e309a047c5810916023c2b393ab0811023e1df8c3309160efc5c4826f011e034428283bf071a22ac56a82d11851031e245826f09fa031c06480d181a252343ce879b0eaa1d0c3e3856b038a29da068ca9d07120faa064c5810ace1d2420440c789fa122c13780130186156412640c381860efc53440c38ad61f1c3b1907f291a0ff2054c3c5077e2f32047c5c70c1618248d18b9501ca5392046c587018a4bea043cb6115320e7c5db404b8bee012a02dc01904de32742fc8a9b1772479408b403180620d02025c1cf022d00c600c80e9006214a45ef9245030500c60748019091609bc018844d130226f4505856b088652344c9879d0eaa503421887c6806300640188429141900c613780e90916006401885f10bfe0584074830906020c1c211828105061a0483e843519d62f741ce40318be200c45478a0d12fa18042c392fc806303c42b385572756281a00cc0e906120c041839143003200c41e6804b288e45e4530908f05b2425421c8369085610d42dc8a8b239e1af40c9813f05c2030a025c26f0612450c00c80310c82113418083cd060e031c025924328fa0d34243875e8097180c2258641089a17c4025862520661de45af815080972c8c16d8557134500c600c8031050a0d02018c0190612450c137803128ce26444d38a0304aa26ea018c34100330c248a180e906020c1c1379141094a00640b89467214200c41f58ad7009608cc088805b1776324c12a8b0080b715d402d814905ba2e7c2e98b8680b7148c0648ae715f2150c569404b96262d940648aa880630c248a0801901d212948d69467228600c4068804b162a2cc45a58291167e009c5ae404b8be215d4283878f22ea012ca36830e80972cac59c88ff168900c618491410032450c183830102e2519c85080e900620b6c8a190a10466069411f8e4d1f0a3f747a1902b0332094caa34031834208ca013c5f50725006618491410152016c8a18301060e012c1258281003201ec01882a7228616e4545808702fe06440c982ab034e1e2c2f0812b027a551c01381f51c8900c6223808f038e11dc16d8e4d011a299400b8c2e80330c248a1914100b602a4025824b06020c1c1de9095069e04bc69c80310402053c0d3823302fe433411c85410032130415683c2806310e42dc8a8b02fe06440c9878b0ece04f4aa3803129be0844731404b854e0c2421c8301060e2a1c53090a1069a012c22c834f02fe06440c986bd15161e2c04385e10ece0aac09e803129be08447fb40a98612016c21c80e9094a45048a18301060e09bc05483692486046c0d08a61009611641a786bd069a2a2c3c58191032604f42f280d5007a07f422e8b348153) (ReplayFast.packedGroup 6 0x315430b94e3185e11dc63885f50726323c83e82d1067213f49388781216500ae01582a706ba11da020c49f185d00ae5db862f054e0b4c5058c550c2225244a68c2f092600ac41084a508ee169c63883d106f206dc2fa82db136e1de43bb91010e3a1ac414a9309224a132c020815b02b20354a3988a0808334b44688d1a8057282c20c8c550b4e323c617849318e20f444738cae804b2e841c68ae8804717fc30483ea804300641894015827e050c7cd40058b1e021a000c02504f20014010852d018202fc03a9265058e1d4400a80010092130c7c98415011900860108025283207c400280d08043001413c8bf5000200840a3812700f201cc05d84c3002a10548ce4021800a09e45fa8025002a00040109389098643348ce40158002009400282790f9a00849c484c3060a1c1a000c005004a09e40248001058e0b0c00a8023005610b40e388730ea100ae0248ebb205a0124012829d0055008e07b81b3255e367200ac279004a000416482c7000a4a04029805500b2015c0248da720b6382c01193f1002a0b5c2009053073641a2011c02504f2000416190311d820a748668fc68003009400281d5250209e40008057009214b412580231902405c70580410eca3f1a020d0cd0049008e8078e09008e4b9200ac42d1b4e0afa002c05b004a09e401190cd000a00546408fc71d820a74818830520dd00560248ebb1f8a0a74816830520c9001602d802504f2008c02480f7000a367482d93c701fa0d62002c279028a009400a824b00aa01040218057004609dc8668053036a1aac380805b016a001402c8c81009a3f1c82982410656382c1c5927680b7010c0128279002a008c020824b00a6015402c80570092111c02d823f082251040da86ad0d5e1c9c365845304fa167c953865f20ca1c4c3cb405b80b6111c0218025002a0104130825f0496015402b8277219a05b493b8193055d016e020800300a601549bd404da1a2079c1b34043804a09e40cd801504b6008c024900f19020d42020c279004a4a9c13c819b004601247c98c811f36009400a825b1eee092c0cf805300b2015c7c0804300f601e402090ab217613747d3861f075a008c13c819b1f02010c0248f93004a067c02080152176096c199404384f2066c01180491f2632047cd8025002a096c05a805300b2015c7bb824b0086079c10c821321a23e9c1998f5d1f1e187c13e86cf02ed010e7bb88f706ce3e9c1998f8f0c3e09f436487030a3205dc26e90a51eb9008e00a80b5004a096c12582790336014c02a8049054e0b0c08d81e500463e4c7bb8f8119d623dc7cd8fa70666010a011c279004a005412d82c32832079408d80b50496008c67588f7054e014c02a8057036a1abc365804d1ffa405c07d901e809b01b40298057075609f2011c02304f200941618049219a06340784023804a005412d824b00aa015c02480231c12403c13b8047848200ae8668fc4804709e40cf8015016a0a9c01282c30236079412d802303e2049412591f719d623dc0238f3f005637ea023c2a700a6015c023802b1eae03ec7a7404780a601547058e111bea1684021c61f0dc500ae000805300aa011c02490c50d521aac35086f322b21c3417f87c1013e139c2bb84e3119a18dc49f402384f2014c02b8049207e409c67588f70086410c30f9048802b09e400a819f2656008c01281fb10424b34015805b1e8d00ae0298055036a1aac8ac805b1c023efc4ac80e920090056011932b04f2067c01280550092049400a934d03864d147a68e091f8a403c862867d12b1005601281e904f20b2416182c700464cac002800100a6015402c8049002a367470490c50d564564380809f07ea3f1407881cf05ae0cb4827401584f20494012819b022613bc00a802b00ee0d241918279024a09ac13c82c30626208432f827905860b2416382a70b661524866826909661004080402b84f204940cd80250586044c0f482a719d612cc866819102010056410801480474cac13c819b033e009402980491f263cbc6f2802b042a037405c8345017a33ac7d38f8100463e6c0f982a702360b941b386e11f1e45641c89382805709e4012819b00923e4c7c4802b124e208402d402b84f2066c7bb802500923e4c7c4932b1bca04949a681e9104207bc0158845105a20a442587eb0c12163412185f925f500ae7bb802b103209040e88f5c80573ddc17c87f3048243347ae402584f20094015819b24c900ae0238f6b004a01247f5827900561d4421681168057011c012932b1bda01247f5827900a601540cf8f351fc606d435591590056049402d882121a214cc7f4402b808e00949958ded00923fac00091f7270a3fa2012c04701d23f4c023824b004a09e40cd8f6b00a601540da86af0d9602547ec804d00923fac02b827704fa025c9c5802b023a4c6c7d6411d84820a746f6818d1d31025e2d08ff2812b011c1828ff4809b011c13c802500923fac2168fef0336130c7b540258092011c7f592811bda01349c48025012a025c18384831fa609943c485af09d23fa41d18ff30b42200a026c0471ed64a046f6800300a601540268f350fbe06d435486ab0d42456438687c108fe3fc49bd81911d31013613c91c706fe01cc86b804d24a1045e2618fee8203007c080829d1f8e130c7ae410180a6015c7428ec11d9603ee30f804281e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1665078059086611343158a0f0bfe1e6c03183570f3a024c06589f30132118c2b184370eb5032e212815702150266507805909fa025c05c8a050a0227f204bc019012d016602c8063898e27f202cc099140a055c212810b0f3a1d3403183d90f361d0c04980590c3a283c1e485f5095a4bba04cc099089a055c3ce8425019644b44e7837513f9032e04c8425089a1e7431589f306f227f48438980813301644c9842520fa0ce40ab879b0e86113450785ff13fa17cc2ed86210132032c085d12d076e273a065c0f50b9a050c212879d0e2a1e8404983c90fbe1f6c4f9837d06f2056c1ea83b306c206fc06586890cca19cc11b8209040619da04cca0f0f3611342ff862b06ad024e049844c80c7113403180938b1a1092031c44d13d2109487b879b0e861c8450780590896018c4f984ff0fde0ce450284290c36051417489fc80c7018c0ab83c906e1018e4f483c901261e64880806313e6074c04c406380b227a4049810b0c3626f43cc86e90f361d0c2268a0f0bfe17d414886b513260b440f8907d0b3613f424284f50c46188416a8447040a4514031410b940a283c226810b13f902660b89308812711344f490f70849018e20780630132024a0b9c497084905c61bc842482db2ff48668150803b05cc00e41238b3e048a004c009003905862cf81f882b3060400e415386f6007206cc0d9003905463c4801c829f1b3400e414b951a00720a3c9d5003905169d3801c82831a1c00e413fa6160072096c12d003904f61c1801c827713ec00e4139a2920072097c545003904ae1cc801c824f0c5400e411d9276007208bd17b003904562aa801c822752c400e4101a746007207ed4cf003903ee9ee801c81ef504c00e40f1a2360072074d46700390146028801c81bb167c96240d58e960072068c51f0039033628e801c819316a400e40c18b4a007205fc597003902ee2ca801c8173164c00e40b18af20072056c65d0039027e2da801c812f16cc00e40878b6e0072041d07f0c9901de23e864880db073c57a40678bf203143fc92fb0f1e16348ba8a19248e2b3202fc5c300bd0166238844c805318740144057844a054a026c5f3042d010e2dd818e80730b6c0a040338bb2019a008c033002100ae09c937a803b013403b8057005611dc2f8914f01065104021801d165a2e148c28ad0803b00ac23b85f12882016400e8a23154e2bdc0a4922f0781007604180590056007431c878f0f0e42445498039148d007602c802b003a037a02bc059005611dc02b809700da2d8c23e92210f1a1b4c54d831b190901b6015805900da11f492d406d80b21e1c83f8ba50056016423e894b0a562cb4133808680af00ac02c804d00ee11f402b8bb92442254c0368a9a80af00ac02c849107c6016423b84911296202489a858f00ad025e23b85ff245a2d8a04ac49124420f743c387990e5204ec321408780b205d4015407780ee26e4015805908fa18ec3ea897d075227e2041c0c5005501360418477010e025460383b700b2116c026409580560164046c47d0825022e2f8847d07a2180c066844b24e2144420e84c506b604fca3b408780b200ac5c883bb1709020e02c802b08fa020c62b8c8529b60bac23b408380b200ac23e80772a06020c8818c0681070164015847d00ee540c22d804d172101de2fc802a80b301640418077110226e202cc02b00ee020c896815707b611dc2f8805905260e549fb897c810702b40438083076e022a041c47701060162045c47700b230c41338b84810f106403b407b8f1a01ce3a1833e80db0ea4642405980b201cca31806c80e701645a3807b173a31cc4f880730f0e41fc1f38ae50016319ca658c1280f701645a389f1008706dc021405980b201de5ce8c13076e0132039c02b2316317a02cc05900db00ac23b85f1084a0edc4dc89cb052244b40ab83e080b716343c1405988ee00ac20c805918ae220460388d309a501660db802b0be2106432f802105aa2204288802b0ef219a402c91b117f101663bb907f0ef219a401590f723622f2202bc0c9151d015609284a3227d014e0ab8394809b00ac06285f900aa014c02640558c7200aa026c78f0056031414885f900ae08bc1ca805518be32144fc8c1d11fe545c0268c4480ab08bc3c686d30f1e1afc14885f9039e0ea412482a529e6015419e928880af00ac062850314fa0ed454d897d14ca23fc08a8a73009b510402640538056031402b805314fa441453240578056317c8828c1c80a700ac2fc8291072a08bc3c686d30f1e1afc0e783a904920a9402a81bc809b20ec51183a915dd01063c6922080572edc0158477141606dc020914f2882323c57e804316c20b6c4544043a882129c8a08125289a01d4182808a8083282c0db8477176e01040158c9d06ba197c01082d5290617d457e800b043e239c2f74041808231c42478c2e8083282ca31802b98aa00ac0208c9c805700ac5b08bb7008631c46178c550c5a11dc2d38617052217d41c98c8f0b3201242638c82809317d41e8862d0c061db4058871f09fa47f49384043941630bc1f289c4808301040218afd18aa320c5db860912860a443ce879b0bd20acc0ab83d118e244b49c094e717ed010e0218a0a808f131ca27404388ee17d40218c9d036e315432f849500420b54288877720fe47ec617404380562d845db82910c5e) (ReplayFast.packedGroup 6 0x3a4049801d027e010c255409b8ae6120426f408b821a040a021c071003202b408081b70c260c4c3458071015a006402140718252050c00280f3094a026c24580710ace17e43a7878d0f221c843a1866b21661414400808b015d050e00280f3094a026c09481890bea050c3a7878d0e421d0c3d190b309fa4adc19c9271030d050e00280f3094a01c2094c00501e6129404d84a700e20efc52e84e5180503ce5af80590966122400d40af877e3042038c3bf00e102a60d885d921d90296052810d015d02560ab9212804f0594002401b878a001e003801b17fe0ee43178095012602b40748be116422fec14980a909a6450c5e6802717e502a600d800717fe025400e40498522012204ac0a9000f025400281b7000e040400c80ad01d2184c189868b0087053c1128086800f001404a8419000a02540218547000e02342694007812a0014253945b229e450400e8043000e1944202878f06721d340b783bf178d02561dc801b04ba296c45d874f07522fb200dc0f3000a05340a1800b0252056c00d816108fa06545e58bc70bfe4824915858708c602520b0c01b0bf21f4c5e184d10fb9056e24894d6828703cc1dc8143000a053409281b705f2056c245849100a20594561415b80360ee40a182f9000a2b140a6815b0f32202455f415b87ba518c561414d803617e40a681558ffe1e620a6c4d3092a006c0798143077217e497f82f90216229489a853b0a561b7c0ab8abf178612148a38bc68287006c1dc840d0286134c1dc801b092e00140a68bc70a12443a0a6c0f30772006c0058bcb157e14244324143892a006c20683b881e70ee400d85b1003617e458c80f30fba04f62b6830e81e717fc58f401b8c6602a400c8bfb0bfe17d409e879b0e86050c00d80bf05322fcc002814d05aa204c0eb8a5901e62faa0a6c143003602a45fd85f5027a1e6c3a185ff003202fc14c8bf323ae2faa00dc3b9158e006c2208bfa8287006c5fd85ff09a609645fd85ff0bea112c09e879b0e86188427e82d117e60ac45f5413d80362fec8fd8bcc803f518c002401b892e2f3200ac019003e006c1068015239903865de8b871492182c2c680e080e32e240388c16826341fc61291130291042e011948e81f702c407840f383961daa068c061159d032e8ee93088177055492340718176026c00283d90c2a129c8a79441185207fc56a850500e21c2421f8339088e193c610407182220494598829300e102ee04d91ad1816112c60583d11816180c148834b1841026e002804382f2010ca20809a8087010c1fe856707d623fc1f583d10ace309c5c384c90c1a1efa021c3fd00862e7c53f890f0bf21fe41d48c608087453c0a683eb07fa159c1e8847d0bf218f497b8b8711b2299c14881310086307a04cc0d1019a00ba049c0fb0009018e1d2827c80b719fc0d34059836e0012029c3df032d01460d5800480832a14066952c801b003454e403181be292c1338a9c800b014c0188059000a27d423e89bf244200140298051130500c60188019008100c60298005137e055c018404180a6001401b89bf0082281c212805927020dcc2af92b3132a164411a88c913fd00c60298005052200c402c4041884a16240208053000a016403192210f1e26fc14884c9130600c4a4a815700b5018e0298005137e0a4402080590902274489681570061010602c800500a627d423e922100820f444f583cf142217e44ff85010f1a1d0c3c7874d006e18740298425095a16249774041800a014c508860100b227d423e84c90c5226fc1ab804080a7109401b83bf01d100de0298063066e02b405d803680c7016403189970f66037c84683a9061d018e02980590c0a02640318149012600740b081db29fd018e031805905ea1ebc4b6908d0752263204cc32f00a5024e02c85f10125018e1978062812725c44d8807b2119018e16d828f00b217c4031822309ee0d5437587790da626dc19f84e10541018e16d828f0c0a01640a48971211a1e3436e873f01e60ada02dd12d13a1014e002898300b242343c686d3000a26ac508831b13fd01463f28364800b001402c85f90c761e1c83f805100a6189c4c885ff0195014e03189ba80a3014400280590bf218ec3c3907f0f1e45d421284970b1a2214321805312fe0fb44fd40538c822eba002c05300b2016c4b88825211a4704896878f091626d40b3816922ea491c27e8093000a0522049c0510c8207b4257405b80a60164240805100b61eec4b9908d0752271a02dc29100b216c42fc91c1225a122c3fc80c502ae03943c7866d072a1d54114853b01be25b489d813c80a7016408589b30f9225dc84683a913d9014608580590bf2014c3038051012625da028c0590216014c303805b0902056c0a182910b0e17e404c805102ae0e544b991c112fe122c06293aa80a30164240805112e6024e2ba809282870a4493f8143131653244c3415b80b2016c02986070b0e042c2fc8971136620942ba95052381050e02c85f9052249fc1ca896c8133016430385f90131016e029805902e644d43cc86692441014e0b982dd0522042c4f780590bf2016c24089c907b64834029897a80b725ec02c814300b610920a1c5ff1405042e212819500b1032e32084251312523a04cc56701271f742124059889a283c02c80639012109202cc9bd0f321ba402c84372421)) (q (ReplayFast.packedGroup 6 0x66c0c3811501ee181402e81510401036e00c816103624234148878d0da60c4c16a80c78b8204a201ac48b00b2006c24b8491000a4a540fb8a5f1a1e2dfc0928575045e508c36f40098006002200dc00502e6011c09d919f013e000c0db801b00320c4c139813b02da073406384f1090602dc05a803500fe049c0a9875303e60662063c00301e1002600480f0813f015c02393cf013e2b545808a2715e60de4050c571020d027e14880e5008d015e023862b17122eec0a480c71495006e0b980470276467c02b81af040a036c54e80df04ce006a02bc1b700320c4ca5a868b000606dc00c8313017e04ec04f80870282120c02b82250a4a054c27587530b72066405083b082e704ec5d08291182e011c8cf81b7003231d48fd879b06261b4c16a8a810b82318a0b8cc3f089631d209dc0050006006409d81d882df0edc45540db808e05bc5dd8b650c16036a0b7c0470bfe17d41d39257162a2ea43cd82db051e073c36986dd0e860a8c15c833f269505ae1e885390a7a477c3734159808e0fac12b8b6482470b4463540ef973e29fc6028ae681db17c40769080819f2e7c8f58b4881472e1c8f58b2e8127348468788850b1a2e7c53f949b1691023e2c68587182102169fb8092808f023c0bc821d03a2000c023818102fe181416d85fb051e05c42b884c703a6072c18d874510b61b5436884fd0a26140435f86d9212205d407b81d705760adc0d781770246092c317822f231203bc358824929e6070413e8319010a198a047c1d1011e000c023818102e205fc18d86d121221b5435f828f05b6216c28985fb098e05dc091862f045e2a4c8c492f10492033c1e98085270e1b12047c047030217ec0b884c70c5a0f4497886d1063605fa023c17f014605e4047816f02ee0a4431785f5008e05d41c98172808f000c2fa80a302f2180c047816f07a205dc148862f008e056419c81d1098e173c3929270808f028c0bc860302ee17d4047816f052207c40be823507a218bc0b983790b2207440238170811f028c00e808e824705dc90981708147028c002410f8c0214041c740a3800605cc0b58123000e53640b78379016205dc3178171021e08bc0c780b903a2025c2b884fd0145063e0b994d902de0de40b5817702e208bc087817f0c5e05d40e885710cf251b20b5c5890b2205d4005817c82470edc0b9410f898e0742086c3b7000d03ae1d4810081cf0ea409440dd829e484c0e24053821e03aa015c02b032100f62678b7e8077002c61440218f72013a00dc491162a0524525819d1751003608f810d00a5000e10f803b000600140db803d1776006c4408c75001a2a742b592e3045e00845b28c33064a037464940818b7a017a01ec01b043e00ec00281b7091222042fa8019007e00f404094851735020610f803b000600140db848b058a101a01ec03b000613f40b5850b1752088413382d1061d00ee00183bf02e500ae0c3803b031d004e40d82dc800700140db8081043e000c01082d50b0217c42b3865127561e3424587430fea12e43834003843e02042f88005036e0064328803f0f1a1b4c3a1822905aa144409181b301ce1484457934b040e06fc09280131dce3c84069802b089e000c01e41bf829e09c40df41b382460204328878d0e8617c410f801904520b549fc85110f1e45d400281b30446053a0d9c00b077e06ca091c233043e048c00c82290d1652d40fd80810ca21e343a185f105aa4fe428886dd007e00140db8521269608dc1ca8275044e3b9c03590a6846f037c0a6814f0c0a0b7c17982ba8467048c2b3823301be00ec0b34233843e048c00c822905aa00fc04086510f1a1b4c457827100d908a68c98004810302041df81a0810308a40038481000a17e41db83ef07d6518c5848081182908a610f85810ace00140db85f909120c841f580130b71088e403813e803b00741c0408f803a023a070c01d01c1048e00e812280db0074036421f803a0eaa10ec01d2a55086e00e845e8433007420b4217803a259a10ac01d075d06e600e81b88427007418841dd803a0772106c01d11e5082600e8352840b007445b40e7803a039a101c01d10bd080600e8954835f00740d741ff803a154207fc01d01fd07f600e872283f700741f441f9803a2a5a0fbc01d125907d600e8a6c8143007405041f3803a1fc20f7c01d22c507a600e894483cf007447241e5803a23a20f0c01d12c1077e00e891883b7007440a41d5803a29320e9c01d12d1074600e8c8a839700744b241c9803a2d9a0e3c01d1559071600e8b968387007460641bf803a2b820dec01d120106d600e8b328367007461541b1803a2e2a0d4c01d1605068e00e8c888343007461a419f803a2ef20cdc01d18ed066600e84a8832f00745a04191803a2e8a0c7c01d15d5062600e8c40830f00745a64183803a30620c0c01d16d105fe00e8c9e82fb00745824179803a31720bbc01d177d05d600e8c9682e7007461b4171803a2a820b7c01d18f105a600e8a9e82cf00745144161803a29aa0adc01d1505053e00e8a78829b007454a4143803a206209fc01d189504a600e8c228203007463240f3803a31fa074c2d109fa491c34f8809170102be005907d27ca1a0488c8bb506860802056c1cf045e15c4148878f0f1a1afc21e82b2812700742574071890211ec5d04043a4a6436c87e401d80e2) (ReplayFast.packedGroup 6 0x4cc0628848805700bc009815b002600a42ba802a805f004c0178013235a11f42478379007a1bd4351810d008a17e40209221018a03fc2c492f70f1e1e1c1eb875b0e5211a401982ed01120572022c47d00824884079814d03d2017201ec03d0083000c00c92b501b2044c1bc848f08fa01540db92210f0e1ca42348157076e001c020845719a61a52020c48907b202942ec8041122e0484045404187b2062c66d403d802604341bc848f08fa00f423487310f22488201ec47d0496488401982fd05da1e1c0629449029a07a41d480f28067000c24481b7017e092c00c800920063e1c1fc83051d5e40940c680d1008900a600981b70822006415381250bf200a412587f9007a00cc23e83b70082001c17f84891e22400c7c380d31ae501062fc87f9007a0434001847d0df21b2c37b869b017e092c00485f9024a0a9c0db84110032122403087f90f0e00f4394848f21b20f5c08c8ee11e02034c18280628053000c092861d002606dc004803308fa48843c387290082001c0588489007a123c1bc846902ae069c9958305059e00a414b806e808311f491083b7007b05840d881e501cd00ce009802f8322077c0ad80eb2119004e00181b700b600cc00384810ae600bc03a80790c7a1e1c83f8013054e187409282e7053604740f1944d10260104245803d0c9a440c3e940138006120402680d91a42004c049404d8ae6120431e87870bf207fc0fe804d0bfe234c248837700be257c101404d916604c45854013a1e2440c89a8012805f014c0198007005e0edc30e82a70066001c2b984810c7a1e1c83f878d0e861e3c3a6805b07b200f40058065226a122c2488213009a303a032c8551836298c02ec3a905b900f62b984810c7a17e401e8491161e4bec2c7827f159a20a41d48218805f000c01980070ae61204029863d0f0e41fc394805b07b206dc00c8d2100ba024c03b913511a651c431a820302ae015403280b50026044c30c8145063a07b401784350e2e109c084820f0205019602a91d5034e04840f6405d80ca17dc06791030145014e029805c80cb0c3c17b8ba680a7014c27e8033000e016c0db807f024a002c0338929068e01940b180b280cf15cc2fc85d709160edc01e8b0f25f6163c033407f8ae6120431e878f0e1e17e46908093020a2c3c1bb80a309be51c42238203037602740c9818d072d014e001811309fa00cc00384810132014c16a807f0bf203b40498105014501760018009018200cc1ec80190a4a4a7c1b7836b03e6017409b83b1292d0176003848100120c1448a80910f0e348421d80828067000c2448019006604b40018033018a122402d83d9036e05ec02e80bf01725014868932b00ee1a540f94077800602fc2be8d21275607fa02ec0030162025a019c009018a1d3c3c3830500ba000c00480c109fa014c24480b1036e00642ee855b25420e84071832702621114187861d006643b202ec00300120304062874f0f0e41fc18280530bf2122400c818d014e03f404c8a851026348421d91350fba004a02dc05d00b6182c03b8d210c8e1e64334918b07e1017603b85f900ba002c3e9808f02aa43ba03bc49107c601da02ec5f900ba1e64334850714862874a4180ee80bb530460a88651595016e02c878720fe01dca608b2680b304f43a74055800608f405b8138807f0cec60b4035810a4c1200ecb8916620e7c534401b88fa48a2004c0030036006402c8035003a002418982d500b617c407c85ef0ef214ac9754009803617e40aa803f003a006c01a840d05f244d4004801f021601745694009807e007400d8035081a0be42fc805500ba0654067800918d1017601f801b003a17e48f58b2f0012309a02acad3032a2b9a01fc01d00b2006c01f8b87032a17e45248b9f0aea1f74305802316260154002403f80b200641898003003600d400e85f100320b5401f858d0bde016e27e8086807f000c00d8059006a007401f80070162000c2f88a3f0aea141ca38878d02921d0c06a84fd01f100fe00185ff0be2006401f84810ae646c4469830d0f1e1e1c3a186bf20fe0c4c43888750c8628fc16a853b0b1e1fd412380f0803b006c02e85f1003200fc01a8059003a06c40ea85070f1a1e1c3a18729000a03940a4831305aa14440e294630322086c1bc815f08d217340ab853700b602ac06d40e5803601742f885070f1e15d40d8822b2a2e06440b2912d02190076002801b00ba039407d86f102c203dc00e40fb8be21e4c3fc40f7800608d40b383b701f6001a00ec05900320c4c16a80e5052200fc17782f101ee03941488161003601742f8801d05421b4c3c687f8803b006401f803500b2036c1fc8411076e3ea40cc801d000d03de001825104f50396072805c81e3113c2288b7281cb000c00d85f10a0e1e1c848878d0e861b4c1178575003200fc01a805905221b7c967831305aa14dc28888af040e1c2c00280db87f23ea49a583f91dce069471c405d833e016400d80190bf20a440b485070f1a1b4c18982d50b82068a01ac48b00b2006c2fc803501b6123c002805d01ca04940d5816500d60a440c840e5800a122c94a81ee80bb006c02c803501b6001424784930bf2122c00c81fb00d60c4c02e8051035a52d423081ee80d7055c0b2815b072a064202ec00300b20064189868b296a0b54002801b00a2052c953806b02b6))) (q (q (ReplayFast.packedGroup 6 0x8c31587430ede0f3c004800f15d20f4456f400f8006004c08e801b003207c408b92b329e2033410a855d06da0082004cc6b07a23142000c0030016002401186430a6a14ac29d913500362024009811f0222005c00682a70e9e1b7c3df878d01ea0004161801103e2003c06480648023002c01186430a561d3c3c687430e4215f4a359135003617d4009801108964bfc20f8ae3067242cc27e84488023002c4168a1b07522b6a007c003002600643a1801b0bea002c02a81f1001e001c0a3844b1876310c477801114e1000600180170012002c01186430a561d3c3c686d312561d0c2be946b226a004c08d811f001a006c2fa81b70032007400f805504c606941828001001e49dc06b81dd028e33fc2278014803f006c2fa800b003e13f48598ad908fa2b6c4628a1a803f000c04b401d8006004c00c80090192120c08b8a21106e0ea457640178006003400580230036006400f854d0162001c0138111003a42043c3801720fe05240148150804f000c0068013003e02c400380710ac6006c153800b00120c1416580290f321e7c334874f172a0af45d0401f80060034013801f017e052400b809f1741007e00d85f50026002418282cb00521e6400f866907ba423452140298016008c00991350c860b742c781f10291007e001801b0016007c5ca4027801a006c00580230032044401380550051009e009811f0222003400580090046006c1828027000e003c014c1490b1e190c3cd8721002e009490d8b94802f002c011858f0c861e6400d94710aea0f74521400f8912004c0058017015e1dec00740278006003400d85f50016008c0098071003a42042b9830d0f0e51c497d87050e8641fc0a48587028e0b7407487aa803b006c0058b9523a22e82006c00b004618ac00d81d9110205942a583730aa60e1c1c28007001a00b400b8029003a0524a6280270c8604443cd87990e4219a48408a4b172a08ac2bb844b07fe106a013c00300120c1400980190baa04bc09b401d83b20e141c38165001a00b400b8881000e006c005801d2906009c56f4029800607641c2838702ca003401680170aa6152c0db800b003209ac09580bd0f59009e00d800b11a615cc1548ac8803b000c0ec8385070e0594006802d002e220400385530a96006c00580230896009c00e809a801b003400940278006006c0ec85530a9617d40058023279e190c00fc79b0e8642cc00ec4fd012d006e00e800b07d6006c24a8023003e00ac321401f803a24f400d401d8006002c1f5801b092a008c00980190bf2031497d874f0a761e3c00e801f22ea047416881f109fa03340a8869f0abe1b7c002815703b20664027401f8036002c1f584950bf2031401192fb0b1e1d3c512814910820ea4578401d8036002c1f584950bf2031401192fb0b0e1d3c16e8a91126e0ea463d401b808e067c0b481e1211a0ea40d140178006004c00c81eb04760542009c003006e004c245800b002e22040ec80070a96006c011801d01be15dc0b785f900b24bec3ee878d0b1e2cbc5518b250e86112c0a3401d8016007401788ab073e00a45ca8bbb0f3617d4039401d8016008c2fc84810ae616c418687dd16fa01cc5c3401b806e005c44080070016011c106848123621e34369801b00661e343a18047041a184419f80e103c205a405681a280370edc0da40178026002c0cc40138016004c0ab8017008e08340fd801b003a059410b401d801606e41ca81f48037005c0fd8047041a004c0ab800b000a01ac23e86ef24421da406e40178026055c0048305004e002c00b85f90036033c37d8317072a141c585807b1719006e00580230922006a00bc00b004618ac0178209080e005c148839f02b22cfc2fa83d102d614fa00bc0311629004e004830b00a20444a6a8013001608fc182801f003a011c0fd80170392061c0468196802f011c106800b002e11f40c292210dae04d4019c3eb029e0c6c09f4017808e002c0c4815b0336112c00b401d8016008c00e82f7006217e40198b7f0186290a019c00b08fa4bfc50a4031a35a002c1048b9500722eea00ec00b004600c400e8209167e2d9401483d10896480a018c00b004617e409e87dd1a1e4bfc592401f80323e247a3900507f23ac2009c1f70017007c0058004802311f402185cd0be20f1c1fd400ba35a004c00580470922002400c80110c3a04940198031000e122404f8055060a01a415a80a88063011c248847b010200c2019c0470b1a161c01d93ce806311ec01e8031085e24bc019822f175100f6023879d00fa252c6194033806210bc023849122ea24bc1178bbb0176015a018c3b714d100be01880468023011c24888ab0b1a0de4014879d0f361e6436987430056004416d8b1501be028418740118bea011c2ff87f508a200bc525888f162a2ea414788d7098e15c40e783d707aa1d6c1518231045a0042017c0470522099c02580de8057011c4ad8957153a321c6468bba8053011c2c691fb0c86182c5b2400b802608240098a81008e31d42ff8025182e002c4048c6b0f3a318c8ba946c8027004c0158183005600a4009816108fa48843c686d303f606d40d082db018d00ae0148013005e00ac23e92210f1a1b4c2fc8033038e06a40b3806d053d00ce23e848f0f0e1ca486c85cd0b8a16fc0ed814306f21e3c3c3887d0e5217241eb83d508d2) (ReplayFast.packedGroup 4 0xe00080470016000c0de81c5031211f4910813f0752053a001c01b0c060004023820d0006077c0c8815b211a02b408040038002011c046801a800300140058001091612542488497252a3002000c1b70016008c00680170002000c00786430f321ba400481f9012a29da004c00d002e000400180090eee00440058023001e190c3cc91010522006c2fa81b70c5605ac984815703f1004600d85f50026002c0118c3f02e2144416a82cb004a2a040f88c63021e31aa007c0090eee000c00080170522003400d85f5002606dc00580230c5614e429a857d0b1a163c2c3800f03f2055c00a90b3002213f409140158016302a008c3d1019500260018001001a006c0db800b20fe20240fc8157181652e460b4003802e006c0008291001a17d40db800b004603143fc92fb0f0e14ec84882f102ae06640284001803617d400087990cd21fe4000879b0e42044400b800d0036002c0118003004a520c90d8ade800700043ce91750f36044400b8291001a006c2fa800b004618ac1258003234a1dbc004801114ee51b462440118b0e006c225820b07a200fa000c017001a006c0058023101244d4321946b0a6a15f4000800f1852000e0018013003204740f882d1042a098c066837f009d003e00d801300162bec5748adf0c36112c02440098016)) (q (ReplayFast.packedGroup 1 0xf6c01a800721021e44335878d0e861204106800508960edc8598511098a07940f3821105c60d8c1e3912a800b0004005800307b600d400383b70385) (ReplayFast.packedGroup 0 0x2c001800109164a5410b40018002011c00d800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26218 : (runProg 6 (evenMask 217) (s26218,get4 s26218 0) p26218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h78 h90 h94 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26218 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4169 u86 86),(R Z7642 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z5047 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2181 106),(R Z5717 u103 103),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3001 57),(R Z6853 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z175,(R Z4401 u93 93),Z175,Z175⟩,⟨(R u96 Z1213 96),(R (R Z5170 u86 86) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2362 48),(R (R Z5857 u114 114) u124 124),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z430 65),Z4619,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R Z5310 u124 124) u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2668,Z6250,Z2668,Z2668⟩,⟨Z3633,Z7234,Z3633,Z3633⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4919 u15 15) u86 86) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1905 117),(R (R (R Z5536 u93 93) u103 103) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),Z6524,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3863,Z7441,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4199 u93 93),(R Z7686 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5068 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2215,(R (R (R Z5741 u103 103) u114 114) u126 126),Z2215,Z2215⟩,⟨(R Z3073 u64 64),Z6903,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4491 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z5192 u86 86) u126 126),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2439,Z5895,Z2439,Z2439⟩,⟨Z3441,Z7110,Z3441,Z3441⟩⟩,⟨⟨Z532,(R Z4678 u114 114),Z532,Z532⟩,⟨(R u65 Z1698 65),(R Z5452 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z6314 u95 95),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3719,(R Z7286 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z744,(R (R Z4960 u15 15) u114 114),Z744,Z744⟩,⟨(R Z1972 u104 104),(R (R Z5564 u93 93) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2878 40),(R Z6650 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩,⟨Z3886,Z7483,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4243 u124 124),(R (R Z7781 u64 64) u95 95),Z88⟩,⟨Z1088,(R (R Z5106 u86 86) u93 93),Z1088,Z1088⟩,⟨Z2239,Z5795,Z2239,Z2239⟩,⟨Z3211,Z6964,Z3211,Z3211⟩⟩,⟨⟨(R Z333 u103 103),(R Z4520 u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1370,Z5249,Z1370,Z1370⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6042,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3534,Z7164,Z3534,Z3534⟩⟩,⟨⟨(R u4 Z564 4),(R Z4704 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1789,Z5480,Z1789,Z1789⟩,⟨(R u53 Z2735 53),(R Z6348 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3776,Z7351,Z3776,Z3776⟩⟩,⟨⟨Z833,(R (R Z4991 u15 15) u103 103),Z833,Z833⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5654 u103 103),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R (R Z4078 u15 15) u103 103),(R (R Z7538 u64 64) u95 95),(R (R Z4078 u15 15) u103 103),(R (R Z4078 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4356,Z7828,(R u4 Z158 4)⟩,⟨Z1174,(R (R (R Z5142 u86 86) u103 103) u114 114),Z1174,Z1174⟩,⟨Z2308,(R (R Z5825 u114 114) u124 124),Z2308,Z2308⟩,⟨Z3317,(R Z7035 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4547 u103 103) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u26 Z1409 26),Z5284,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2634,Z6160,Z2634,Z2634⟩,⟨Z3582,Z7198,Z3582,Z3582⟩⟩,⟨⟨(R u78 Z626 78),(R Z4727 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5504 u126 126),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2752 117),Z6434,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3823,(R Z7410 u64 64),Z3823,Z3823⟩⟩,⟨⟨Z944,(R (R Z5011 u15 15) u103 103),Z944,Z944⟩,⟨(R u121 Z2121 121),(R Z5685 u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),Z6781,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4116 u15 15) u126 126),(R Z7601 u95 95),(R (R Z4116 u15 15) u126 126),(R (R Z4116 u15 15) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4175 u86 86),Z7663,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R Z5051 u15 15) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2185 106),(R (R Z5722 u103 103) u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3011 57),Z6866,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4410 u93 93) u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u96 Z1228 96),(R (R (R Z5180 u86 86) u114 114) u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z5861 u114 114) u124 124),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3385,(R Z7081 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z467 78),Z4634,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 (R u94 Z1647 94) 96),(R (R Z5420 u93 93) u103 103),(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2675,Z6284,Z2675,Z2675⟩,⟨Z3644,Z7243,Z3644,Z3644⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4926 u15 15) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1919 u103 103),(R (R (R Z5540 u93 93) u103 103) u126 126),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2818 53),(R Z6574 u95 95),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3874,(R Z7458 u95 95),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4211 u103 103),(R Z7703 u95 95),(R u65 Z32 65)⟩,⟨Z1023,(R Z5072 u86 86),Z1023,Z1023⟩,⟨Z2221,(R (R Z5745 u103 103) u126 126),Z2221,Z2221⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6914,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4498,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1344,(R Z5219 u124 124),Z1344,Z1344⟩,⟨(R (R Z2448 u103 103) u112 112),Z5970,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3469,Z7123,Z3469,Z3469⟩⟩,⟨⟨Z541,(R (R Z4683 u114 114) u124 124),Z541,Z541⟩,⟨Z1724,(R (R Z5458 u103 103) u114 114),Z1724,Z1724⟩,⟨(R (R Z2718 u114 114) u124 124),Z6322,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3733,Z7290,Z3733,Z3733⟩⟩,⟨⟨Z753,(R (R Z4964 u15 15) u126 126),Z753,Z753⟩,⟨(R Z1976 u104 104),(R (R (R Z5575 u93 93) u114 114) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2896,Z6682,Z2896,Z2896⟩,⟨Z3958,(R Z7487 u64 64),Z3958,Z3958⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4250,(R Z7794 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5112 u86 86) u93 93) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2247 48),(R (R Z5805 u114 114) u126 126),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3235 u64 64),(R Z6981 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4530 u103 103) u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1387,(R Z5259 u103 103),Z1387,Z1387⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6094,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R Z7169 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z580 68),(R Z4713 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1813 u103 103),(R Z5485 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2739 117),(R Z6366 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3786,(R Z7368 u95 95),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z851 65),(R Z4997 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5659 u103 103),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u57 Z2926 57),Z6744,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z4091 u15 15),(R Z7563 u64 64),(R Z4091 u15 15),(R Z4091 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4367,Z7843,(R u68 Z163 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z5146 u86 86) u103 103) u126 126),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2319,(R Z5829 u124 124),Z2319,Z2319⟩,⟨Z3331,Z7041,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z392 1),(R Z4551 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1426 96),(R Z5290 u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2645,Z6176,Z2645,Z2645⟩,⟨Z3591,Z7203,Z3591,Z3591⟩⟩,⟨⟨(R u78 Z634 78),(R Z4731 u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1853 68),(R Z5508 u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z6458 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3830,Z7418,Z3830,Z3830⟩⟩,⟨⟨Z952,(R (R Z5027 u15 15) u126 126),Z952,Z952⟩,⟨(R u106 Z2164 106),(R (R Z5695 u114 114) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),(R Z6792 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4122 u86 86),Z7609,(R Z4122 u86 86),(R Z4122 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4181 u86 86) u126 126),Z7671,(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R Z5055 u15 15) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2189,(R Z5727 u103 103),Z2189,Z2189⟩,⟨(R u57 Z3015 57),Z6881,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4416 u93 93) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5184 u86 86) u124 124),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2404 48),Z5865,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3413,Z7092,Z3413,Z3413⟩⟩,⟨⟨Z493,(R Z4640 u124 124),Z493,Z493⟩,⟨(R u96 Z1652 96),(R Z5427 u93 93),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2680,Z6296,Z2680,Z2680⟩,⟨Z3682,(R Z7261 u95 95),Z3682,Z3682⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z4934 u15 15) u124 124),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u40 Z1937 40),(R Z5555 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2822 53),Z6614,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3878,Z7466,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4224,Z7724,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1033 53),(R Z5093 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2228,(R Z5749 u103 103),Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6934,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4504 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1349,(R Z5226 u93 93),Z1349,Z1349⟩,⟨(R u48 Z2455 48),Z5986,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3483,(R Z7142 u95 95),Z3483,Z3483⟩⟩,⟨⟨(R u4 Z548 4),Z4694,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u106 Z1740 106),(R (R Z5462 u103 103) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2724 53),Z6332,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3739,Z7305,Z3739,Z3739⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4970 u15 15) u93 93),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u40 Z1986 40),(R (R Z5579 u93 93) u126 126),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2907,Z6694,Z2907,Z2907⟩,⟨(R Z4056 u15 15),Z7508,(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4322,Z7801,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z5129 u86 86),Z1137,Z1137⟩,⟨(R u48 Z2261 48),(R Z5809 u126 126),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3245,(R (R Z7008 u64 64) u95 95),Z3245,Z3245⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4538 u103 103),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨(R Z1392 u95 95),(R Z5264 u103 103),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6110,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,Z7186,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z590 68),Z4718,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1817 u103 103),(R Z5495 u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2743 117),Z6386,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3795,(R Z7391 u64 64),Z3795,Z3795⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5001 u15 15),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u57 Z2095 57),(R Z5674 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6749,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4104 u15 15),Z7574,(R Z4104 u15 15),(R Z4104 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4377 u93 93) u103 103),Z7849,(R u68 Z167 68)⟩,⟨Z1186,(R Z5160 u86 86),Z1186,Z1186⟩,⟨Z2344,(R Z5833 u126 126),Z2344,Z2344⟩,⟨Z3352,Z7051,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z401 1),Z4604,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1472 u30 30),(R (R Z5300 u114 114) u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2659,Z6202,Z2659,Z2659⟩,⟨Z3596,Z7213,Z3596,Z3596⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R (R Z4907 u15 15) u86 86) u93 93),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u68 Z1864 68),(R (R Z5526 u93 93) u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3839,Z7426,Z3839,Z3839⟩⟩,⟨⟨Z961,(R Z5032 u15 15),Z961,Z961⟩,⟨(R u106 Z2171 106),(R Z5699 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2947 57),Z6821,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4134 u86 86) u93 93),Z7627,(R (R Z4134 u86 86) u93 93),(R (R Z4134 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4187 u86 86),(R Z7681 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R Z5062 u86 86) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2210,(R Z5731 u103 103),Z2210,Z2210⟩,⟨(R u121 Z3039 121),Z6898,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4470 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1277 121),(R (R Z5188 u86 86) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2412,(R (R Z5869 u124 124) u126 126),Z2412,Z2412⟩,⟨Z3424,Z7104,Z3424,Z3424⟩⟩,⟨⟨(R Z519 u15 15),Z4647,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u1 Z1668 1),(R Z5443 u103 103),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2691,Z6304,Z2691,Z2691⟩,⟨Z3690,Z7270,Z3690,Z3690⟩⟩,⟨⟨Z735,(R Z4954 u15 15),Z735,Z735⟩,⟨Z1957,(R (R Z5560 u93 93) u114 114),Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3882,Z7479,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4236,(R Z7731 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5099 u86 86) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2235,(R Z5790 u114 114),Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6945 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z328,Z4510,Z328,Z328⟩,⟨Z1364,(R (R Z5232 u93 93) u124 124),Z1364,Z1364⟩,⟨(R u48 Z2461 48),Z6018,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3505,Z7150,Z3505,Z3505⟩⟩,⟨⟨(R u4 Z557 4),(R Z4700 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6340,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3759,Z7335,Z3759,Z3759⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4975 u15 15) u93 93),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u40 Z2033 40),(R Z5583 u93 93),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2911 u104 104),(R Z6706 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩,⟨(R Z4074 u15 15),Z7520,(R Z4074 u15 15),(R Z4074 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4340,(R Z7817 u64 64),(R u4 Z147 4)⟩,⟨Z1158,(R (R Z5136 u86 86) u126 126),Z1158,Z1158⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5814 u124 124) u126 126),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3261 u95 95),Z7028,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4543 u103 103) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u26 Z1397 26),Z5277,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩,⟨Z3572,Z7190,Z3572,Z3572⟩⟩,⟨⟨Z618,(R (R Z4722 u124 124) u126 126),Z618,Z618⟩,⟨(R u4 Z1827 4),Z5499,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z6414 u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3803,(R Z7397 u64 64),Z3803,Z3803⟩⟩,⟨⟨Z928,(R (R Z5007 u15 15) u103 103),Z928,Z928⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5679,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),Z6761,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4112 u15 15) u124 124),Z7585,(R (R Z4112 u15 15) u124 124),(R (R Z4112 u15 15) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4388 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1205,(R Z5164 u86 86),Z1205,Z1205⟩,⟨Z2348,(R Z5837 u126 126),Z2348,Z2348⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z421 65),(R Z4612 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1568,(R Z5304 u124 124),Z1568,Z1568⟩,⟨Z2663,Z6222,Z2663,Z2663⟩,⟨Z3610,(R Z7226 u64 64),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4915 u15 15) u86 86) u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u53 Z1885 53),(R (R Z5530 u93 93) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2782 117),Z6502,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3859,Z7432,Z3859,Z3859⟩⟩,⟨⟨Z968,(R (R Z5043 u15 15) u114 114),Z968,Z968⟩,⟨(R u106 Z2176 106),Z5704,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6835,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,⟨(R (R Z4146 u86 86) u103 103),Z7635,(R (R Z4146 u86 86) u103 103),(R (R Z4146 u86 86) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4171 u86 86),(R Z7656 u95 95),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z5048 u15 15) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2182 106),(R (R Z5719 u103 103) u114 114),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),(R (R Z6855 u64 64) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4403 u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1216 96),(R Z5171 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2379 106),(R (R Z5858 u114 114) u126 126),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3380,Z7078,Z3380,Z3380⟩⟩,⟨⟨Z436,Z4620,Z436,Z436⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5311 u124 124),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2670,Z6262,Z2670,Z2670⟩,⟨Z3635,Z7235,Z3635,Z3635⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R (R Z4920 u15 15) u86 86),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u117 Z1907 117),(R (R Z5537 u93 93) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z6526,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3866,Z7442,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4200 u93 93),(R Z7687 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5069 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2216,(R (R Z5742 u103 103) u114 114),Z2216,Z2216⟩,⟨(R Z3074 u64 64),Z6904,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4492 u114 114),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u26 Z1312 26),(R Z5211 u103 103),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2440,Z5958,Z2440,Z2440⟩,⟨Z3443,Z7114,Z3443,Z3443⟩⟩,⟨⟨Z535,(R Z4679 u114 114),Z535,Z535⟩,⟨(R u65 Z1700 65),Z5453,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6316 u95 95),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3721,Z7287,Z3721,Z3721⟩⟩,⟨⟨Z746,(R Z4961 u15 15),Z746,Z746⟩,⟨(R Z1973 u104 104),(R Z5565 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2881 u64 64),Z6674,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3907,Z7484,Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4246 u126 126),(R Z7788 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1092,(R (R Z5107 u86 86) u93 93),Z1092,Z1092⟩,⟨Z2240,(R Z5802 u114 114),Z2240,Z2240⟩,⟨(R Z3232 u64 64),Z6967,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,(R Z4521 u103 103),Z334,Z334⟩,⟨Z1375,Z5250,Z1375,Z1375⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6044,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3540,(R Z7166 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u4 Z566 4),Z4706,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1794,(R Z5482 u114 114),Z1794,Z1794⟩,⟨(R u53 Z2736 53),Z6350,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3778,(R Z7352 u64 64),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),(R Z4993 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z2042 40),(R Z5655 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2920 57),Z6733,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R Z4079 u15 15) u103 103),Z7544,(R (R Z4079 u15 15) u103 103),(R (R Z4079 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4364 u126 126),(R Z7829 u64 64),(R u68 Z160 68)⟩,⟨(R Z1176 u95 95),(R (R Z5143 u86 86) u103 103),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2313,(R (R Z5826 u114 114) u126 126),Z2313,Z2313⟩,⟨Z3319,(R Z7036 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4548 u103 103) u126 126),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u26 Z1410 26),Z5287,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2635,(R Z6166 u64 64),Z2635,Z2635⟩,⟨Z3583,Z7199,Z3583,Z3583⟩⟩,⟨⟨(R u78 Z627 78),(R Z4728 u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5505,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3826,Z7411,Z3826,Z3826⟩⟩,⟨⟨Z945,(R Z5024 u15 15),Z945,Z945⟩,⟨(R u121 Z2126 121),Z5686,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z6782,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4118 u15 15),(R Z7602 u95 95),(R Z4118 u15 15),(R Z4118 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4176 u86 86),Z7665,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5052 u15 15) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2186 106),(R (R Z5723 u103 103) u126 126),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3012 57),Z6875,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4412 u93 93) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u86 86),(R (R (R Z5181 u86 86) u114 114) u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2401,(R (R Z5862 u114 114) u126 126),Z2401,Z2401⟩,⟨Z3386,Z7083,Z3386,Z3386⟩⟩,⟨⟨(R u106 Z470 106),Z4636,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 (R u94 Z1648 94) 96),(R Z5423 u93 93),(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨Z2677,(R Z6290 u64 64),Z2677,Z2677⟩,⟨Z3649,Z7244,Z3649,Z3649⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4929 u15 15),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1924,(R (R Z5541 u93 93) u103 103),Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R Z6594 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3875,(R Z7459 u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4212 u103 103),(R (R Z7704 u64 64) u95 95),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z5088 u86 86) u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2222,(R Z5746 u103 103),Z2222,Z2222⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6915,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z281,Z4499,Z281,Z281⟩,⟨Z1346,(R Z5220 u126 126),Z1346,Z1346⟩,⟨(R (R Z2449 u103 103) u112 112),Z5972,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3470,Z7126,Z3470,Z3470⟩⟩,⟨⟨Z543,(R (R Z4686 u114 114) u126 126),Z543,Z543⟩,⟨(R Z1734 u42 42),(R Z5459 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2721 53),Z6324,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3735,(R Z7291 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R Z754 u95 95),(R Z4965 u15 15),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u40 Z1979 40),(R (R Z5576 u93 93) u114 114),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨Z2898,(R Z6686 u64 64),Z2898,Z2898⟩,⟨(R Z3963 u124 124),(R Z7488 u64 64),(R Z3963 u124 124),(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4251,(R (R Z7795 u64 64) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R (R Z5113 u86 86) u93 93) u126 126),Z1129,Z1129⟩,⟨(R u48 Z2248 48),(R Z5806 u114 114),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3237,Z6990,Z3237,Z3237⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4534 u103 103),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R Z1388 u95 95),(R Z5260 u103 103),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6098 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3548,Z7170,Z3548,Z3548⟩⟩,⟨⟨(R u68 Z581 68),(R Z4714 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1814 u103 103),(R Z5486 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2740 117),Z6370,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3787,Z7375,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z854 65),(R Z4998 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5660 u103 103) u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u57 Z2927 57),Z6745,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z4092 u15 15),(R Z7565 u64 64),(R Z4092 u15 15),(R Z4092 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4368,Z7844,(R u68 Z164 68)⟩,⟨(R Z1180 u95 95),(R (R Z5147 u86 86) u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2321,(R Z5830 u126 126),Z2321,Z2321⟩,⟨Z3337,Z7042,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z395 1),(R Z4552 u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5291,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2648,Z6178,Z2648,Z2648⟩,⟨Z3593,Z7204,Z3593,Z3593⟩⟩,⟨⟨(R Z651 u93 93),(R Z4732 u126 126),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u68 Z1854 68),(R (R Z5521 u93 93) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6462,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3833,Z7420,Z3833,Z3833⟩⟩,⟨⟨Z954,(R Z5028 u15 15),Z954,Z954⟩,⟨(R u106 Z2166 106),(R (R Z5696 u114 114) u126 126),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2944 121),Z6798,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4123 u86 86),Z7615,(R Z4123 u86 86),(R Z4123 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4182 u86 86) u126 126),(R Z7672 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5056 u15 15) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2196,(R Z5728 u103 103),Z2196,Z2196⟩,⟨(R u121 Z3036 121),(R Z6882 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4418 u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R (R Z5185 u86 86) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2406 48),(R (R Z5866 u124 124) u126 126),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3417,Z7093,Z3417,Z3417⟩⟩,⟨⟨(R Z514 u15 15),(R Z4642 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 (R Z1657 u95 95) 96),(R (R Z5428 u93 93) u124 124),(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2681,Z6298,Z2681,Z2681⟩,⟨Z3683,(R Z7262 u95 95),Z3683,Z3683⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R Z4935 u15 15) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u40 Z1939 40),(R (R Z5556 u93 93) u124 124),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u117 Z2833 117),Z6620,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3879,Z7471,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4230 u114 114),(R Z7726 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5094 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2230,(R (R (R Z5750 u103 103) u124 124) u126 126),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6935,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z309,(R Z4505 u126 126),Z309,Z309⟩,⟨Z1353,(R Z5227 u93 93),Z1353,Z1353⟩,⟨(R u48 (R u40 Z2456 40) 48),Z5998,(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨Z3486,(R Z7143 u95 95),Z3486,Z3486⟩⟩,⟨⟨(R u4 Z551 4),Z4695,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u106 Z1743 106),(R Z5463 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2725 53),Z6334,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3741,(R Z7306 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z758,(R (R Z4971 u15 15) u93 93),Z758,Z758⟩,⟨Z2003,(R Z5580 u93 93),Z2003,Z2003⟩,⟨(R Z2908 u104 104),(R Z6698 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,⟨(R Z4063 u15 15),Z7510,(R Z4063 u15 15),(R Z4063 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4326 u103 103),Z7809,(R u4 Z144 4)⟩,⟨Z1146,(R Z5130 u86 86),Z1146,Z1146⟩,⟨(R Z2266 u42 42),(R Z5811 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3258,(R Z7015 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u4 Z351 4),(R Z4539 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1393 u95 95),(R (R Z5265 u103 103) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6112,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7187 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z592 68),Z4719,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,(R (R Z5496 u114 114) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z6394,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,Z7393,Z3799,Z3799⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z5003 u15 15) u103 103),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u57 Z2099 57),Z5676,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2931 121),Z6750,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4106 u15 15),Z7575,(R Z4106 u15 15),(R Z4106 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4378 u93 93) u103 103),(R Z7850 u64 64),(R u68 Z168 68)⟩,⟨Z1189,(R Z5161 u86 86),Z1189,Z1189⟩,⟨Z2345,Z5834,Z2345,Z2345⟩,⟨Z3353,(R Z7052 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z402 1),Z4606,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1473,(R (R Z5301 u114 114) u126 126),Z1473,Z1473⟩,⟨Z2660,Z6206,Z2660,Z2660⟩,⟨Z3606,Z7220,Z3606,Z3606⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4909 u15 15) u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1871,(R Z5527 u93 93),Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z6490 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3840,Z7429,Z3840,Z3840⟩⟩,⟨⟨Z964,(R (R Z5034 u15 15) u126 126),Z964,Z964⟩,⟨(R u106 Z2173 106),(R Z5700 u126 126),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2948 57),Z6825,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R (R Z4135 u86 86) u93 93),Z7630,(R (R Z4135 u86 86) u93 93),(R (R Z4135 u86 86) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,Z7682,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R Z5064 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2212,(R (R Z5738 u103 103) u114 114),Z2212,Z2212⟩,⟨(R u121 Z3040 121),Z6899,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z225,(R Z4472 u103 103),Z225,Z225⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5189 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2413,(R Z5870 u124 124),Z2413,Z2413⟩,⟨Z3425,Z7105,Z3425,Z3425⟩⟩,⟨⟨Z525,Z4648,Z525,Z525⟩,⟨(R u1 Z1672 1),Z5445,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2692,Z6305,Z2692,Z2692⟩,⟨Z3691,(R Z7271 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z736,(R (R Z4955 u15 15) u103 103),Z736,Z736⟩,⟨Z1968,(R Z5561 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z6638,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3883,Z7480,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4239,(R Z7732 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5100 u86 86) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2236,Z5791,Z2236,Z2236⟩,⟨(R (R Z3181 u30 30) u64 64),Z6948,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z329 u103 103),Z4511,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1365,(R (R Z5233 u93 93) u126 126),Z1365,Z1365⟩,⟨(R u48 (R u40 Z2463 40) 48),Z6020,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3527,Z7155,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z560 4),(R Z4701 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1782,Z5477,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z6342,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3762,Z7341,Z3762,Z3762⟩⟩,⟨⟨(R u96 Z792 96),(R (R (R Z4976 u15 15) u93 93) u124 124),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R (R Z5584 u93 93) u124 124) u126 126),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u57 Z2914 57),(R Z6708 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4075 u15 15),(R Z7521 u64 64),(R Z4075 u15 15),(R Z4075 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4346 u114 114),Z7824,(R u4 Z153 4)⟩,⟨Z1161,(R Z5137 u86 86),Z1161,Z1161⟩,⟨Z2295,(R Z5815 u124 124),Z2295,Z2295⟩,⟨(R Z3263 u95 95),(R Z7030 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4544 u103 103) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1398 26),(R Z5279 u114 114),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2585,Z6142,Z2585,Z2585⟩,⟨Z3574,Z7191,Z3574,Z3574⟩⟩,⟨⟨Z619,(R (R Z4723 u124 124) u126 126),Z619,Z619⟩,⟨(R u4 Z1828 4),(R Z5500 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z6418,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3805,Z7399,Z3805,Z3805⟩⟩,⟨⟨Z935,(R (R Z5008 u15 15) u103 103),Z935,Z935⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5681 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2935 121),Z6762,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4113 u15 15) u126 126),Z7586,(R (R Z4113 u15 15) u126 126),(R (R Z4113 u15 15) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4392 u93 93),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1206 u32 32),(R (R Z5166 u86 86) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u48 Z2350 48),(R (R Z5854 u114 114) u124 124),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,Z7071,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),(R Z4614 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1571,(R Z5305 u126 126),Z1571,Z1571⟩,⟨Z2665,Z6224,Z2665,Z2665⟩,⟨Z3613,Z7227,Z3613,Z3613⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4916 u15 15) u86 86),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u53 Z1888 53),(R Z5531 u93 93),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u126 126),Z6514,(R (R (R Z2805 u86 86) u114 114) u126 126),(R (R (R Z2805 u86 86) u114 114) u126 126)⟩,⟨Z3860,(R Z7433 u64 64),Z3860,Z3860⟩⟩,⟨⟨Z969,(R (R (R Z5044 u15 15) u114 114) u124 124),Z969,Z969⟩,⟨(R u106 Z2177 106),(R (R Z5705 u124 124) u126 126),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6836,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩,⟨(R Z4158 u86 86),Z7639,(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4172 u86 86),(R Z7657 u95 95),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R (R Z5049 u15 15) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2183 106),(R Z5720 u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3003 57),Z6860,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4407 u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1217 96),(R (R Z5178 u86 86) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5859 u114 114),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩,⟨⟨Z440,(R Z4626 u114 114),Z440,Z440⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5312 u126 126),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2671,Z6274,Z2671,Z2671⟩,⟨Z3641,Z7236,Z3641,Z3641⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4923 u15 15) u93 93),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u117 Z1914 117),(R (R Z5538 u93 93) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R Z6530 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3868,(R Z7443 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R Z7701 u95 95),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z5070 u86 86) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2219,(R Z5743 u103 103),Z2219,Z2219⟩,⟨(R Z3075 u64 64),Z6906,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4494,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R u26 Z1313 26) u30 30),Z5214,(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨Z2443,Z5962,Z2443,Z2443⟩,⟨Z3445,Z7116,Z3445,Z3445⟩⟩,⟨⟨Z538,(R Z4680 u114 114),Z538,Z538⟩,⟨Z1706,(R Z5455 u103 103),Z1706,Z1706⟩,⟨(R (R Z2716 u114 114) u124 124),Z6318,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3722,Z7288,Z3722,Z3722⟩⟩,⟨⟨Z749,(R Z4962 u15 15),Z749,Z749⟩,⟨(R Z1974 u104 104),(R (R Z5572 u93 93) u114 114),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2890,Z6678,Z2890,Z2890⟩,⟨Z3914,(R Z7485 u64 64),Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4247 u126 126),(R (R Z7790 u64 64) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5110 u86 86) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2241,(R Z5803 u114 114),Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z6970 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4522 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,(R Z5255 u124 124),Z1377,Z1377⟩,⟨(R (R u48 Z2477 48) u64 64),Z6070,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3545,Z7167,Z3545,Z3545⟩⟩,⟨⟨(R u68 Z574 68),Z4707,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1799,Z5483,Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6354,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3780,(R Z7363 u95 95),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R Z4994 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5657 u103 103) u114 114),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u57 Z2921 57),Z6734,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4080 u15 15) u103 103),Z7549,(R (R Z4080 u15 15) u103 103),(R (R Z4080 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4365,(R Z7831 u64 64),(R u68 Z161 68)⟩,⟨(R Z1177 u95 95),(R (R Z5144 u86 86) u103 103),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2316,(R Z5827 u114 114),Z2316,Z2316⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩,⟨⟨Z387,(R Z4549 u103 103),Z387,Z387⟩,⟨(R Z1419 u32 32),Z5288,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2637,(R Z6168 u64 64),Z2637,Z2637⟩,⟨Z3585,Z7200,Z3585,Z3585⟩⟩,⟨⟨(R u78 Z629 78),(R Z4729 u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u4 Z1838 4),(R (R Z5506 u124 124) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6446 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3827,Z7412,Z3827,Z3827⟩⟩,⟨⟨Z948,(R Z5025 u15 15),Z948,Z948⟩,⟨(R u121 Z2128 121),(R Z5693 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z6790,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4119 u15 15),(R Z7603 u95 95),(R Z4119 u15 15),(R Z4119 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4178 u86 86) u124 124),(R Z7666 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R Z5053 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2187 106),(R Z5724 u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3013 57),(R Z6877 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4414 u93 93) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z5182 u86 86) u114 114),Z1235,Z1235⟩,⟨(R u48 Z2402 48),(R Z5863 u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3388,Z7084,Z3388,Z3388⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4638 u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u96 Z1650 96),(R (R Z5425 u93 93) u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2678,(R Z6292 u64 64),Z2678,Z2678⟩,⟨Z3651,Z7246,Z3651,Z3651⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z4931 u15 15) u114 114),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1931,(R Z5551 u93 93),Z1931,Z1931⟩,⟨(R u53 Z2820 53),(R (R Z6598 u64 64) u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3876,(R (R Z7460 u64 64) u95 95),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4219,Z7715,(R u65 Z34 65)⟩,⟨(R u53 Z1030 53),(R Z5090 u86 86),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2224,(R (R Z5747 u103 103) u124 124),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4500,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1347,Z5221,Z1347,Z1347⟩,⟨(R (R Z2451 u103 103) u112 112),Z5974,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3471,(R Z7127 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z544,(R Z4690 u114 114),Z544,Z544⟩,⟨(R Z1736 u42 42),(R Z5460 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2722 53),Z6329,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3737,(R Z7292 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4967 u15 15) u93 93),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u40 Z1982 40),(R Z5577 u93 93),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2903,Z6690,Z2903,Z2903⟩,⟨(R (R Z4049 u15 15) u86 86),Z7498,(R (R Z4049 u15 15) u86 86),(R (R Z4049 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4252,(R (R Z7796 u64 64) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z5114 u86 86) u93 93),Z1134,Z1134⟩,⟨(R u48 Z2249 48),Z5807,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3242,(R Z6991 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z345 4),(R Z4535 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1389 u95 95),(R (R Z5262 u103 103) u114 114),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3550,(R Z7171 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z586 68),(R Z4715 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,⟨(R u117 Z2741 117),Z6374,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3789,Z7380,Z3789,Z3789⟩⟩,⟨⟨Z859,(R (R Z4999 u15 15) u124 124),Z859,Z859⟩,⟨(R u40 Z2053 40),(R (R Z5661 u103 103) u126 126),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2928 57),Z6746,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4100 u15 15) u114 114),(R Z7566 u64 64),(R (R Z4100 u15 15) u114 114),(R (R Z4100 u15 15) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4374 u93 93),(R Z7845 u64 64),(R u68 Z165 68)⟩,⟨(R Z1181 u95 95),(R Z5157 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2325,Z5831,Z2325,Z2325⟩,⟨Z3341,(R Z7044 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R Z4598 u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1461,(R Z5298 u114 114),Z1461,Z1461⟩,⟨Z2649,Z6182,Z2649,Z2649⟩,⟨Z3594,Z7211,Z3594,Z3594⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4904 u15 15) u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u68 Z1859 68),(R Z5523 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6478,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3835,Z7421,Z3835,Z3835⟩⟩,⟨⟨Z956,(R (R Z5030 u15 15) u114 114),Z956,Z956⟩,⟨(R u106 Z2167 106),(R Z5697 u114 114),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2945 121),Z6815,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4124 u86 86),(R Z7617 u64 64),(R Z4124 u86 86),(R Z4124 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4185 u86 86),Z7678,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z5058 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2198,(R (R Z5729 u103 103) u124 124),Z2198,Z2198⟩,⟨(R u121 Z3037 121),(R Z6883 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4419 u93 93),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1250 57),(R Z5186 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2407 48),(R Z5867 u124 124),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3420,Z7095,Z3420,Z3420⟩⟩,⟨⟨(R Z515 u15 15),(R Z4644 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1659,(R (R Z5429 u93 93) u126 126),Z1659,Z1659⟩,⟨Z2683,Z6300,Z2683,Z2683⟩,⟨Z3684,(R (R Z7264 u64 64) u95 95),Z3684,Z3684⟩⟩,⟨⟨(R u78 Z700 78),(R Z4936 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1942,(R (R Z5557 u93 93) u126 126),Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z6622,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3880,Z7472,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4234,Z7728,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5096 u86 86) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2233,(R (R Z5751 u103 103) u124 124),Z2233,Z2233⟩,⟨Z3175,Z6941,Z3175,Z3175⟩⟩,⟨⟨Z315,(R Z4506 u126 126),Z315,Z315⟩,⟨Z1358,(R (R Z5229 u93 93) u114 114),Z1358,Z1358⟩,⟨(R u48 Z2458 48),Z6010,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R (R Z7144 u64 64) u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z554 4),Z4696,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u106 Z1749 106),Z5473,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2726 53),Z6336,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3756,Z7329,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4973 u15 15) u93 93) u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u40 Z2031 40),(R (R Z5581 u93 93) u124 124),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z2909 u104 104),(R Z6700 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩,⟨(R Z4064 u15 15),(R Z7511 u64 64),(R Z4064 u15 15),(R Z4064 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4327 u103 103),(R Z7811 u64 64),(R u4 Z145 4)⟩,⟨Z1151,(R (R Z5132 u86 86) u114 114),Z1151,Z1151⟩,⟨(R u106 Z2270 106),(R Z5812 u126 126),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3259 u95 95),Z7018,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z4540 u103 103),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1394,(R (R Z5266 u103 103) u126 126),Z1394,Z1394⟩,⟨Z2576,Z6114,Z2576,Z2576⟩,⟨Z3568,Z7188,Z3568,Z3568⟩⟩,⟨⟨Z595,Z4720,Z595,Z595⟩,⟨(R u4 Z1822 4),(R (R Z5497 u114 114) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z6398 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3800,(R Z7394 u64 64),Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R (R Z5004 u15 15) u103 103),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u57 Z2100 57),(R Z5677 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z6752,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4107 u15 15),Z7576,(R Z4107 u15 15),(R Z4107 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4379 u93 93) u103 103),(R Z7851 u64 64),(R u68 Z169 68)⟩,⟨Z1198,(R (R Z5162 u86 86) u124 124),Z1198,Z1198⟩,⟨Z2346,(R (R Z5835 u124 124) u126 126),Z2346,Z2346⟩,⟨Z3355,Z7056,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z405 1),Z4608,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1564,(R Z5302 u114 114),Z1564,Z1564⟩,⟨Z2661,Z6214,Z2661,Z2661⟩,⟨Z3608,Z7224,Z3608,Z3608⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u53 Z1874 53),(R Z5528 u93 93),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R Z6492 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3854,Z7430,Z3854,Z3854⟩⟩,⟨⟨Z966,(R Z5035 u15 15),Z966,Z966⟩,⟨(R u106 Z2174 106),(R Z5702 u124 124),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6826,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩,⟨(R Z4142 u86 86),(R Z7631 u64 64),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4195,(R Z7684 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z5065 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2213,(R (R Z5739 u103 103) u114 114),Z2213,Z2213⟩,⟨(R u121 Z3041 121),(R Z6900 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z228,Z4484,Z228,Z228⟩,⟨(R u26 Z1302 26),(R (R (R Z5190 u86 86) u124 124) u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2415,(R Z5871 u126 126),Z2415,Z2415⟩,⟨Z3427,Z7107,Z3427,Z3427⟩⟩,⟨⟨Z526,(R Z4674 u114 114),Z526,Z526⟩,⟨(R u1 Z1677 1),(R Z5448 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2698,Z6306,Z2698,Z2698⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩,⟨⟨Z740,(R Z4957 u15 15),Z740,Z740⟩,⟨Z1969,(R Z5562 u93 93),Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z6644,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3884,Z7481,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4240,(R (R Z7775 u64 64) u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5101 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2237,(R Z5793 u124 124),Z2237,Z2237⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6958 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z330 u103 103),Z4512,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1367,(R Z5234 u93 93),Z1367,Z1367⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6026 u64 64),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3530,Z7156,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z561 4),(R Z4702 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1787,(R Z5478 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2731 53),Z6344,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3763,(R Z7342 u64 64),Z3763,Z3763⟩⟩,⟨⟨Z811,(R (R (R Z4977 u15 15) u93 93) u126 126),Z811,Z811⟩,⟨(R u40 Z2036 40),(R (R Z5585 u93 93) u124 124),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z2916 57),(R Z6710 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4076 u15 15),(R Z7535 u95 95),(R Z4076 u15 15),(R Z4076 u15 15)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4352,Z7825,(R u4 Z155 4)⟩,⟨Z1165,(R (R Z5139 u86 86) u103 103),Z1165,Z1165⟩,⟨Z2299,(R Z5816 u126 126),Z2299,Z2299⟩,⟨(R u96 Z3299 96),Z7031,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4545 u103 103) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1403,(R Z5282 u124 124),Z1403,Z1403⟩,⟨Z2613,Z6150,Z2613,Z2613⟩,⟨Z3575,Z7195,Z3575,Z3575⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4724 u124 124) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5501 u126 126),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3806,Z7408,Z3806,Z3806⟩⟩,⟨⟨Z938,(R (R (R Z5009 u15 15) u103 103) u124 124),Z938,Z938⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5682,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),(R Z6763 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4114 u15 15) u126 126),(R Z7587 u64 64),(R (R Z4114 u15 15) u126 126),(R (R Z4114 u15 15) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4398 u93 93) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R Z5168 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u48 Z2351 48),(R (R Z5855 u114 114) u126 126),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3373,(R Z7073 u95 95),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z427 65),(R Z4616 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5308 u126 126),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2666,Z6234,Z2666,Z2666⟩,⟨Z3620,Z7230,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4917 u15 15) u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u53 Z1891 53),(R (R Z5533 u93 93) u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6518,Z2806,Z2806⟩,⟨Z3861,Z7439,Z3861,Z3861⟩⟩,⟨⟨Z970,(R (R (R Z5045 u15 15) u114 114) u126 126),Z970,Z970⟩,⟨(R u106 Z2178 106),(R Z5706 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R Z6838 u64 64),Z2999,Z2999⟩,⟨(R (R Z4166 u86 86) u114 114),Z7640,(R (R Z4166 u86 86) u114 114),(R (R Z4166 u86 86) u114 114)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4174 u86 86),(R (R Z7659 u64 64) u95 95),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z5050 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2184 106),(R Z5721 u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3010 57),(R Z6862 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4408 u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),(R (R Z5179 u86 86) u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u78 Z2383 78),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3384,Z7080,Z3384,Z3384⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4632,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5419 u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2673,Z6278,Z2673,Z2673⟩,⟨Z3642,(R Z7237 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4925 u15 15),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u117 Z1917 117),(R (R (R Z5539 u93 93) u103 103) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6570 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3873,(R Z7457 u95 95),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4210 u103 103),(R Z7702 u95 95),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z5071 u86 86) u126 126),Z1018,Z1018⟩,⟨Z2220,(R (R Z5744 u103 103) u124 124),Z2220,Z2220⟩,⟨(R Z3077 u64 64),Z6910,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4496,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨Z2446,Z5966,Z2446,Z2446⟩,⟨Z3446,(R Z7117 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z540,(R (R Z4682 u114 114) u124 124),Z540,Z540⟩,⟨Z1712,(R Z5456 u103 103),Z1712,Z1712⟩,⟨(R Z2717 u124 124),Z6320,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3727,(R Z7289 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4963 u15 15) u124 124),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1975,(R (R (R Z5574 u93 93) u114 114) u124 124),Z1975,Z1975⟩,⟨Z2892,Z6680,Z2892,Z2892⟩,⟨(R Z3930 u103 103),Z7486,(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4248 u126 126),(R (R Z7793 u64 64) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5111 u86 86) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2242,(R (R Z5804 u114 114) u124 124),Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z6978,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4524 u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1381,(R Z5256 u126 126),Z1381,Z1381⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6086,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,Z7168,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z577 68),Z4708,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1805,Z5484,Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z6358,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3784,(R Z7367 u95 95),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4996 u15 15) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5658 u103 103),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u57 Z2922 57),Z6736,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4088 u15 15),Z7558,(R Z4088 u15 15),(R Z4088 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4366,(R Z7832 u64 64),(R u68 Z162 68)⟩,⟨Z1178,(R (R (R Z5145 u86 86) u103 103) u124 124),Z1178,Z1178⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R Z4550 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1425 96),(R Z5289 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2639,Z6174,Z2639,Z2639⟩,⟨Z3589,(R Z7201 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z632 78),(R Z4730 u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1848 68),(R Z5507 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6450,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3829,Z7416,Z3829,Z3829⟩⟩,⟨⟨Z950,(R (R Z5026 u15 15) u124 124),Z950,Z950⟩,⟨(R u106 Z2163 106),(R Z5694 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2942 121),Z6791,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4120 u15 15),(R (R Z7604 u64 64) u95 95),(R Z4120 u15 15),(R Z4120 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4179 u86 86) u124 124),Z7670,(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5054 u15 15) u124 124) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2188 106),(R (R Z5726 u103 103) u114 114),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3014 57),(R Z6880 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4415 u93 93) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5183 u86 86),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u48 Z2403 48),(R Z5864 u126 126),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z7087,Z3412,Z3412⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4639 u124 124),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1651 96),(R Z5426 u93 93),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2679,Z6294,Z2679,Z2679⟩,⟨Z3675,(R Z7247 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R u78 Z696 78),(R Z4933 u15 15),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u40 Z1935 40),(R Z5554 u93 93),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3877,Z7465,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z35,Z4220,(R Z7717 u64 64),Z35⟩,⟨(R u53 Z1032 53),(R (R Z5091 u86 86) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2225,(R (R Z5748 u103 103) u126 126),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4502 u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1348,(R (R Z5224 u93 93) u103 103),Z1348,Z1348⟩,⟨(R (R Z2452 u103 103) u112 112),Z5982,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3472,(R Z7141 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z546,(R Z4692 u114 114),Z546,Z546⟩,⟨(R Z1738 u42 42),(R (R Z5461 u103 103) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2723 53),Z6330,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3738,Z7304,Z3738,Z3738⟩⟩,⟨⟨(R Z756 u95 95),(R (R (R Z4968 u15 15) u93 93) u103 103),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u40 Z1984 40),(R (R Z5578 u93 93) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2906 u104 104),Z6692,(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨(R Z4055 u15 15),Z7501,(R Z4055 u15 15),(R Z4055 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4315 u93 93),Z7800,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5127 u86 86) u103 103),Z1135,Z1135⟩,⟨(R u48 Z2259 48),(R Z5808 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3243,(R Z7005 u95 95),Z3243,Z3243⟩⟩,⟨⟨(R u4 Z346 4),(R Z4536 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1390 u95 95),(R Z5263 u103 103),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6106,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3551,(R Z7172 u64 64),Z3551,Z3551⟩⟩,⟨⟨(R u68 Z587 68),(R Z4716 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1816 u103 103),(R Z5494 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2742 117),Z6382,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3792,Z7389,Z3792,Z3792⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5000 u15 15) u126 126),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z2083,Z5672,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z6747 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4103 u15 15),Z7567,(R Z4103 u15 15),(R Z4103 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4376 u93 93),(R Z7847 u64 64),(R u68 Z166 68)⟩,⟨Z1182,(R (R Z5159 u86 86) u114 114),Z1182,Z1182⟩,⟨Z2342,(R Z5832 u124 124),Z2342,Z2342⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z4603,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u30 30),(R Z5299 u114 114),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2658,Z6190,Z2658,Z2658⟩,⟨Z3595,Z7212,Z3595,Z3595⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4906 u15 15) u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u68 Z1860 68),(R Z5524 u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),Z6484,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3837,Z7423,Z3837,Z3837⟩⟩,⟨⟨Z958,(R Z5031 u15 15),Z958,Z958⟩,⟨(R u106 Z2169 106),Z5698,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,Z6818,Z2946,Z2946⟩,⟨(R Z4130 u86 86),Z7624,(R Z4130 u86 86),(R Z4130 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4186 u86 86),Z7679,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),(R (R Z5059 u86 86) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2204,(R (R Z5730 u103 103) u126 126),Z2204,Z2204⟩,⟨(R u121 Z3038 121),Z6886,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4420 u93 93),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1276 121),(R (R Z5187 u86 86) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2409 48),(R Z5868 u126 126),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3422,Z7103,Z3422,Z3422⟩⟩,⟨⟨(R Z518 u15 15),Z4646,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5430 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,Z6302,Z2684,Z2684⟩,⟨Z3689,Z7269,Z3689,Z3689⟩⟩,⟨⟨Z733,(R (R Z4952 u15 15) u93 93),Z733,Z733⟩,⟨Z1949,(R Z5558 u93 93),Z1949,Z1949⟩,⟨(R u117 Z2836 117),(R Z6626 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3881,(R Z7473 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4235,(R Z7729 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5098 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2234,(R (R Z5752 u103 103) u126 126),Z2234,Z2234⟩,⟨(R Z3179 u64 64),Z6944,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z321,(R Z4508 u126 126),Z321,Z321⟩,⟨Z1363,(R Z5231 u93 93),Z1363,Z1363⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6014,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3501,Z7147,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z555 4),(R Z4699 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1761 u114 114),(R Z5475 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2727 53),Z6338,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3758,Z7332,Z3758,Z3758⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4974 u15 15) u93 93),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5582 u93 93) u126 126),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R Z2910 u104 104),Z6704,(R Z2910 u104 104),(R Z2910 u104 104)⟩,⟨(R (R Z4068 u15 15) u93 93),Z7518,(R (R Z4068 u15 15) u93 93),(R (R Z4068 u15 15) u93 93)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4328 u103 103),(R Z7814 u64 64),(R u4 Z146 4)⟩,⟨Z1155,(R (R Z5135 u86 86) u124 124),Z1155,Z1155⟩,⟨(R u106 Z2272 106),Z5813,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3260 u95 95),(R Z7021 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R (R Z4542 u103 103) u124 124),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u26 Z1396 26),(R Z5267 u103 103),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2581,Z6126,Z2581,Z2581⟩,⟨Z3570,Z7189,Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R Z4721 u124 124) u126 126),Z599,Z599⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z5498 u114 114),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2747 117),Z6402,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3801,Z7395,Z3801,Z3801⟩⟩,⟨⟨Z917,(R (R (R Z5006 u15 15) u103 103) u114 114),Z917,Z917⟩,⟨(R u57 Z2102 57),(R Z5678 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z6753,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4108 u15 15),(R Z7577 u64 64),(R Z4108 u15 15),(R Z4108 u15 15)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4380 u93 93) u103 103),(R Z7852 u64 64),(R u68 Z170 68)⟩,⟨(R Z1203 u32 32),(R (R Z5163 u86 86) u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2347,(R Z5836 u124 124),Z2347,Z2347⟩,⟨Z3357,Z7066,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R Z4610 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,Z5303,Z1566,Z1566⟩,⟨Z2662,Z6218,Z2662,Z2662⟩,⟨Z3609,Z7225,Z3609,Z3609⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4913 u15 15) u86 86),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u53 Z1879 53),(R (R Z5529 u93 93) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),(R Z6498 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3858,Z7431,Z3858,Z3858⟩⟩,⟨⟨Z967,(R (R Z5042 u15 15) u114 114),Z967,Z967⟩,⟨(R u106 Z2175 106),(R Z5703 u126 126),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2951 57),(R Z6828 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4143 u86 86),(R Z7632 u64 64),(R Z4143 u86 86),(R Z4143 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4198 u93 93),Z7685,(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z5067 u86 86) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2214,(R (R (R Z5740 u103 103) u114 114) u124 124),Z2214,Z2214⟩,⟨Z3072,Z6902,Z3072,Z3072⟩⟩,⟨⟨(R Z249 u14 14),(R Z4490 u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R u26 Z1310 26) u30 30),(R (R Z5191 u86 86) u124 124),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2418,(R (R Z5872 u124 124) u126 126),Z2418,Z2418⟩,⟨Z3430,(R Z7109 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z531,(R Z4676 u114 114),Z531,Z531⟩,⟨(R u65 Z1689 65),(R Z5451 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2699,Z6308,Z2699,Z2699⟩,⟨Z3718,(R Z7277 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z742,(R Z4958 u15 15),Z742,Z742⟩,⟨(R Z1971 u104 104),(R (R Z5563 u93 93) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,Z6646,Z2859,Z2859⟩,⟨Z3885,(R Z7482 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4242 u124 124),(R Z7779 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5104 u86 86) u93 93) u103 103),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2238,(R Z5794 u126 126),Z2238,Z2238⟩,⟨(R Z3183 u30 30),(R Z6962 u95 95),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4518 u103 103),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1369,(R Z5247 u103 103),Z1369,Z1369⟩,⟨(R u48 Z2467 48),(R Z6028 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3531,(R Z7157 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z563 4),(R Z4703 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1788,(R Z5479 u126 126),Z1788,Z1788⟩,⟨(R u53 Z2732 53),(R Z6346 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3775,Z7350,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4978 u15 15) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5586 u93 93) u126 126),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u57 Z2917 57),Z6716,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R (R Z4077 u15 15) u103 103),(R Z7536 u95 95),(R (R Z4077 u15 15) u103 103),(R (R Z4077 u15 15) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4355,Z7827,(R u4 Z156 4)⟩,⟨Z1167,(R (R Z5140 u86 86) u103 103),Z1167,Z1167⟩,⟨Z2302,(R Z5824 u114 114),Z2302,Z2302⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z7033 u64 64),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4546 u103 103) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1404,(R Z5283 u126 126),Z1404,Z1404⟩,⟨Z2623,Z6154,Z2623,Z2623⟩,⟨Z3579,Z7197,Z3579,Z3579⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4726 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1834 4),Z5502,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6430,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3808,Z7409,Z3808,Z3808⟩⟩,⟨⟨Z940,(R (R (R Z5010 u15 15) u103 103) u126 126),Z940,Z940⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5684 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),Z6777,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4115 u15 15) u126 126),(R Z7598 u95 95),(R (R Z4115 u15 15) u126 126),(R (R Z4115 u15 15) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4400 u93 93) u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R (R Z5169 u86 86) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2356,(R Z5856 u114 114),Z2356,Z2356⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),Z4618,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5309,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2667,Z6238,Z2667,Z2667⟩,⟨Z3632,Z7231,Z3632,Z3632⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R (R Z4918 u15 15) u86 86) u124 124),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u117 Z1903 117),(R (R Z5534 u93 93) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),Z6521,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3862,Z7440,Z3862,Z3862⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5046 u15 15) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2180 106),(R Z5707 u126 126),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),(R Z6852 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R (R Z4167 u86 86) u114 114),Z7641,(R (R Z4167 u86 86) u114 114),(R (R Z4167 u86 86) u114 114)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26218 ok26218)
