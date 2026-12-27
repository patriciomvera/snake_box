import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s32998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 1144052852273938508) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 8191210130727875624974) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 12685025451) (lf 981897979068366926) (lf 12685025451) (lf 12685025451)) (node (lf 13893165199) (lf 1022413881831981068) (lf 13893165199) (lf 13893165199)) (node (lf 7449927727) (lf 6936804522011184791584) (lf 7449927727) (lf 7449927727))) (node (node (lf 3556941843) (lf 100064484048942) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025317) (lf 1144034160575987758) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1022408385615937568) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 8191246178216592326704) (lf 2007221) (lf 2007221))) (node (node (lf 120407194820747) (lf 1008908580172857402) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224218816401005428890) (lf 8855446061760190873654) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 140754334220348) (lf 140202699579599) (lf 140202699579599)) (lf 141304358953151))) (node (node (node (lf 1204363) (lf 3473717) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 100066161770542) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 8265123247394833252438) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145161) (lf 7231862348601457147924) (lf 16175145161) (lf 16175145161))) (node (node (lf 1207006482449645572) (lf 3457393) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1062946280492531852) (lf 1135026963469008986) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1080987069697294480) (lf 1022408384407977998) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 141303419363561) (lf 6789149506826970382372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532435) (lf 138547391594542) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 9371765743541136310324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 1022424878559035428) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783959) (lf 7305766440476973973564) (lf 17114783959) (lf 17114783959))) (node (node (lf 87971266199692) (lf 125353251864652) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228341815) (lf 1035930175722324026) (lf 4228341815) (lf 4228341815)) (node (lf 123710025179297) (lf 1044959922616074328) (lf 123710025179297) (lf 123710025179297)) (lf 17248952545))) (node (node (node (lf 122887) (lf 3408193) (lf 122887) (lf 122887)) (node (lf 1035927981061849222) (lf 1026919681690992692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 9371954915616207143002) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 1153025968144105492) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1144013269854748718) (lf 16174686353) (lf 16174686353)) (node (lf 729109) (lf 1022420479438716948) (lf 729109) (lf 729109)) (node (lf 958547) (lf 6936768496512700645414) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 1026919677798285319) (lf 3825475609) (lf 3825475609)) (node (lf 9076626847213796245654) (lf 9298185932829023305780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402701) (lf 1044959919260631078) (lf 8389402701) (lf 8389402701)) (node (lf 17248887001) (lf 1153030369009254462) (lf 17248887001) (lf 17248887001))) (node (node (lf 105014032031895) (lf 981902375571374166) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196298398) (lf 9371972912422530613306) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 59930430971941) (lf 6936714439023520940044) (lf 59930430971941) (lf 59930430971941)) (lf 3293449))) (node (node (node (lf 1187975) (lf 3424599) (lf 1187975) (lf 1187975)) (node (lf 11879653541) (lf 1008908581716361274) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 9298194966416557129828) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 1153025968278323222) (lf 8389501029) (lf 8389501029))) (node (node (lf 1450129) (lf 98966650789940) (lf 1450129) (lf 1450129)) (node (lf 1482805) (lf 119852807847982) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1022424877619511318) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 7010591507102250238000) (lf 2023603) (lf 2023603))) (node (node (lf 1270046982567772170) (lf 1035927978779656246) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 833265998702641304) (lf 1080963973643862070) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025195735) (lf 1022421581366280248) (lf 123710025195735) (lf 123710025195735)) (lf 2089211)) (node (node (lf 6509830169) (lf 1135026961925505114) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969377509408) (lf 1008926169741606988) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 1153002877996924942) (lf 57731273252903) (lf 57731273252903)) (lf 3293461)))) (node (node (node (node (lf 548875) (lf 3162407) (lf 548875) (lf 548875)) (node (lf 10773132748219717271556) (lf 1144040758115811430) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125357748953220) (lf 9371909873022863589454) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789404901) (lf 1153040261392826382) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9597722763) (lf 3457383) (lf 9597722763) (lf 9597722763)) (node (lf 12684976269) (lf 1135020366399242318) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092016033906830) (lf 1022424876948422668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 7010609512704666730528) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147957909) (lf 113258623778862) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 1144037459110920238) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 1022424878290599968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023543) (lf 1153043562209460272) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 1035930177937129530) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8389107771) (lf 8855464076158700388406) (lf 8389107771) (lf 8389107771)) (node (lf 9371954918371161194702) (lf 1022425980218163268) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106334))) (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 117658348077102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 8486511197877514797142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893027) (lf 7010555462912068419604) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3424627) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 1035953269224816740) (lf 26941189349391) (lf 26941189349391)) (node (lf 745555) (lf 1022425976594284558) (lf 745555) (lf 745555)) (node (lf 141303419363505) (lf 1153018272636338212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7895918115861830975622) (lf 819754097153851444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 9371783757939645825076) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868826) (lf 1044959919126413348) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577650871) (lf 1153025970828460092) (lf 16577650871) (lf 16577650871))) (node (node (lf 103364831641740) (lf 138546787221509) (lf 103364831641740) (lf 103364831641740)) (node (lf 8523341879) (lf 8043744288718243676218) (lf 8523341879) (lf 8523341879)) (node (lf 17248821465) (lf 140753059471464) (lf 17248821465) (lf 17248821465)) (lf 3227907))) (node (node (node (lf 1171591) (lf 3195205) (lf 1171591) (lf 1171591)) (node (lf 3825541159) (lf 837769596852715574) (lf 3825541159) (lf 3825541159)) (node (lf 1646789) (lf 8855473103149164445786) (lf 1646789) (lf 1646789)) (node (lf 2056431) (lf 1153040261795479572) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3408255) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 981884780365135918) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063285182484) (lf 1022425976996937748) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 974899) (lf 7010591501604692099110) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 9372026952319524274228) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034767) (lf 1022420481317765168) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153056760913527000) (lf 1153049060707205182) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 122608365592731) (lf 1035945571099918422) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228358193) (lf 9372080998813587701818) (lf 4228358193) (lf 4228358193)) (node (lf 107598678076773038304280612) (lf 1153011673955860492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260685))) (node (node (node (lf 1187973) (lf 3277145) (lf 1187973) (lf 1187973)) (node (lf 15637815465) (lf 1135009371282964538) (lf 15637815465) (lf 15637815465)) (node (lf 5167996997) (lf 9372081021903331885156) (lf 5167996997) (lf 5167996997)) (node (lf 16980517101) (lf 1153018271965249562) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 10604306508) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 1008919572671741998) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1044959918186889238) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 8560118009296671146032) (lf 1859763) (lf 1859763))) (node (node (lf 10671579283) (lf 1135007170716205110) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487963) (lf 9298086854736732602422) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025162959) (lf 1044959920468590648) (lf 123710025162959) (lf 123710025162959)) (lf 14020088513050675347516)) (node (node (lf 10805829777) (lf 1035951068523839584) (lf 10805829777) (lf 10805829777)) (node (lf 13624713411) (lf 1135026961187029068) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 7231844330904412749838) (lf 131407277777063) (lf 131407277777063)) (lf 3277079)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 1135039055815114759) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 9371927887421373104206) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789404841) (lf 7010438369321756573716) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 12685025421) (lf 1035945572643422294) (lf 12685025421) (lf 12685025421)) (node (lf 15101190289) (lf 1022439170599796748) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 8191201133424225517600) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 119855827861550) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 1135033558256893998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 1044959918857977888) (lf 14564384921) (lf 14564384921)) (node (lf 7986798679) (lf 8191201146618365050936) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094669) (lf 1135009369739460666) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 9371981917422762115126) (lf 12685107381) (lf 12685107381)) (node (lf 9371950412022486253726) (lf 140752723673156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9408965512754617893054))) (node (node (node (lf 106501) (lf 3359035) (lf 106501) (lf 106501)) (node (lf 100616656707747) (lf 138549069316142) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466157489704943750) (lf 8486529212276024311894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 7010591491709087449108) (lf 909411) (lf 909411))) (node (node (lf 9961593105863934074886) (lf 3449251) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637770711055) (lf 1144040759793533030) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 140752723230734) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 7010609514903689986084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 98961147199493) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 1080962874132234292) (lf 135802102669463) (lf 135802102669463)) (node (lf 794715) (lf 1022418281623388198) (lf 794715) (lf 794715)) (node (lf 16577798361) (lf 8191246184813662093372) (lf 16577798361) (lf 16577798361))) (node (node (lf 122606352326811) (lf 139646903238732) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705583) (lf 8855419042361449857082) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909216) (lf 6051198665889813790732) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3449251))) (node (node (node (lf 139271) (lf 3293511) (lf 139271) (lf 139271)) (node (lf 7046766629) (lf 981884784928833590) (lf 7046766629) (lf 7046766629)) (node (lf 1908937) (lf 9372081016405773746266) (lf 1908937) (lf 1908937)) (node (lf 1859755) (lf 6936696430122569564182) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 3539327) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 1144014369366392878) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1044916485665652756) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1153024869840420902) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 837769595174993974) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 8412553067204515938358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 1022435874480783408) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153056760108089528) (lf 1153043563551637572) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 122608365592719) (lf 1144031962157006934) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228259873) (lf 1135020364117164108) (lf 4228259873) (lf 4228259873)) (node (lf 130307766132933) (lf 1153022669072302092) (lf 130307766132933) (lf 130307766132933)) (lf 3211535))) (node (node (node (lf 1253521) (lf 3162463) (lf 1253521) (lf 1253521)) (node (lf 3154468875) (lf 119857371365452) (lf 3154468875) (lf 3154468875)) (node (lf 52232104501263) (lf 1022395190134030348) (lf 52232104501263) (lf 52232104501263)) (node (lf 2072813) (lf 7231862355198526914592) (lf 2072813) (lf 2072813))) (node (node (lf 14161191059) (lf 125354929856612) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 981902372551442478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 1022408385213284378) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 1153024870511509552) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627475) (lf 102263507484730) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 9371909859828724056118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025097375) (lf 1022424880169648188) (lf 123710025097375) (lf 123710025097375)) (lf 1153060609606910140)) (node (node (lf 1008894837821472912) (lf 1135030260460388448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 1080987063388209228) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 8191102044336818536462) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195163)))) (node (node (node (node (lf 1138823) (lf 3522863) (lf 1138823) (lf 1138823)) (node (lf 15369314469) (lf 1144052852273938437) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 9371954909019137376334) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 1153009475469443092) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906152589) (lf 1008926173902405722) (lf 15906152589) (lf 15906152589)) (node (lf 131956429406408) (lf 1022399588314824718) (lf 131956429406408) (lf 131956429406408)) (node (lf 13577312605488510992432) (lf 1153025968949411872) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100615985504407) (lf 126452763508782) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930775) (lf 1144052852273938478) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 1022413883442593828) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 1153029269094957112) (lf 2023655) (lf 2023655))) (node (node (lf 12684894357) (lf 119852807847941) (lf 12684894357) (lf 12684894357)) (node (lf 16980091061) (lf 927843783054819386) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 1044959921408114758) (lf 53332690018337) (lf 53332690018337)) (lf 141304358904033))) (node (node (node (lf 1155205) (lf 3506491) (lf 1155205) (lf 1155205)) (node (lf 819747502366670982) (lf 98966650322996) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7047028807) (lf 8412724223781565628506) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8560136008302017871892) (lf 614443) (lf 614443))) (node (node (lf 7600770206283894702214) (lf 3391869) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 98961147199534) (lf 1450033) (lf 1450033)) (node (lf 679957) (lf 1022407285298987028) (lf 679957) (lf 679957)) (node (lf 16175145137) (lf 1153029267752779812) (lf 16175145137) (lf 16175145137))) (node (node (lf 5972893719) (lf 981883683873701940) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 8855446060660679245876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024091) (lf 1022424878693253158) (lf 1024091) (lf 1024091)) (node (lf 17248985273) (lf 1153043563014766652) (lf 17248985273) (lf 17248985273))) (node (node (lf 105014166282383) (lf 1135020364117164037) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 9298167921729048674362) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 6493947545257412608012) (lf 1892579) (lf 1892579)) (lf 3178761))) (node (node (node (lf 598041) (lf 3440975) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 102265185206330) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 9371981940512506298464) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 7305757412386998288406) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 138547525812229) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1135009369000722478) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038389123694614) (lf 1022407285433204758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 7305793449980110340134) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 981884783251111990) (lf 14564139161) (lf 14564139161)) (node (lf 12416639145) (lf 981884780365316150) (lf 12416639145) (lf 12416639145)) (node (lf 69825364418639) (lf 140752723509296) (lf 69825364418639) (lf 69825364418639)) (node (lf 1040507) (lf 1153043563685855302) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104910) (lf 1035947769988956250) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 3825606689) (lf 1035945568885194828) (lf 3825606689) (lf 3825606689)) (node (lf 9003056068993060733092) (lf 1153025967607234572) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178773))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 1400971) (lf 131951999451212) (lf 1400971) (lf 1400971)) (node (lf 14966972619) (lf 1022405085738827788) (lf 14966972619) (lf 14966972619)) (node (lf 7584211023) (lf 6936768493214165762080) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 138549069316101) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 1144031961552699438) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 1022425977399590938) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564533) (lf 1153025970023153712) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 963872583764852794) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 8855419040162426601526) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 1022435875286089788) (lf 122610245099679) (lf 122610245099679)) (lf 14093884496544902529086)) (node (node (lf 12013838499) (lf 1135032458745249797) (lf 12013838499) (lf 12013838499)) (node (lf 5167980613) (lf 1135032458745249868) (lf 5167980613) (lf 5167980613)) (node (lf 9076870067985174806694) (lf 1153018271159943182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1135033558256893957) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 8043744299713359953998) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282128667113555558440) (lf 1153025967741452302) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812045835) (lf 3359079) (lf 1812045835) (lf 1812045835)) (node (lf 11879669901) (lf 1008919576832639054) (lf 11879669901) (lf 11879669901)) (node (lf 14966972559) (lf 1022418279878557708) (lf 14966972559) (lf 14966972559)) (node (lf 8523735119) (lf 7010591498306157215776) (lf 8523735119) (lf 8523735119))) (node (node (lf 3556974613) (lf 100064618266670) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 1035951066443415598) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 1022413883174158368) (lf 6510288983) (lf 6510288983)) (node (lf 16980549861) (lf 1153030368069730352) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073901723) (lf 1026922978548154426) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 9298167919530025418806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122609976598687) (lf 1022424880303865918) (lf 122609976598687) (lf 122609976598687)) (lf 141304358887615))) (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 30239724199971) (lf 102265185058862) (lf 30239724199971) (lf 30239724199971)) (node (lf 118211393151171) (lf 8855419057754612645974) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175145129) (lf 7305649324896429572116) (lf 16175145129) (lf 16175145129))) (node (node (lf 1207006482650996740) (lf 3482023) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062952877965000844) (lf 1144034162723766362) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131956429357200) (lf 1022413881966198798) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 7010510435711887654948) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145171) (lf 138547525812270) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 837768491838160948) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1022425978070679588) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783927) (lf 7969849227131725791292) (lf 17114783927) (lf 17114783927))) (node (node (lf 103364831690900) (lf 126450682920965) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228341807) (lf 1080966172667117626) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 140752723837016) (lf 17248821471) (lf 17248821471)) (lf 1157564759124345056))) (node (node (node (lf 188423) (lf 3473729) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 1080962877219536948) (lf 1384489) (lf 1384489)) (node (lf 1646791) (lf 8486529214475047567450) (lf 1646791) (lf 1646791)) (node (lf 1941707) (lf 8560172037099036901396) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 131953274978448) (lf 837769590141796398) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973254165) (lf 1022421578950361108) (lf 5973254165) (lf 5973254165)) (node (lf 958515) (lf 8191147093527231856678) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 1035926879268028468) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651826838) (lf 9371972909123995729972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1024077) (lf 140752723427366) (lf 1024077) (lf 1024077)) (node (lf 17248886969) (lf 8191327250706466537534) (lf 17248886969) (lf 17248886969))) (node (node (lf 122606218076311) (lf 1008923973335646294) (lf 122606218076311) (lf 122606218076311)) (node (lf 139650796044446) (lf 9298194943326812946490) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 7231862344203410636812) (lf 57731139018789) (lf 57731139018789)) (lf 3178765))) (node (node (node (lf 1253511) (lf 3473751) (lf 1253511) (lf 1253511)) (node (lf 12416524453) (lf 1026922980225876026) (lf 12416524453) (lf 12416524453)) (node (lf 14698504387) (lf 9371981942711529554020) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1153030366324899862) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 98966650806324) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 123151745384494) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 1022425977131155478) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 7231952435987167510576) (lf 2056419) (lf 2056419))) (node (node (lf 1270064574753816586) (lf 1035927978913873974) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 1135007169977614390) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1022424879901212728) (lf 123710025195727) (lf 123710025195727)) (lf 2056411)) (node (node (lf 6509830161) (lf 1144034161180262490) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 1026940568519524428) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 7305586271203111387150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 1144040758250029158) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8265123242996786741326) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 1153049057485979662) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403029131) (lf 3539303) (lf 10403029131) (lf 10403029131)) (node (lf 12685025445) (lf 1144027565653999694) (lf 12685025445) (lf 12685025445)) (node (lf 15101190345) (lf 882782501033508876) (lf 15101190345) (lf 15101190345)) (node (lf 17114734831) (lf 7231970441589584003104) (lf 17114734831) (lf 17114734831))) (node (node (lf 810731505810817156) (lf 117656670355502) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 1035953265466703918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 1022425977802244128) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 1153049059767681072) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805797013) (lf 1080966174076698682) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860085) (lf 9298185933928534933558) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 1022435875822960708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106302))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 119857371365422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 8855446079352376918102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007725) (lf 7231916391796985692180) (lf 1007725) (lf 1007725))) (node (node (lf 43433863536651) (lf 3473779) (lf 43433863536651) (lf 43433863536651)) (node (lf 34637904994343) (lf 1135032461027147876) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1022435872199081998) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 7010591500505180471332) (lf 16175194289) (lf 16175194289))) (node (node (lf 7896026202252887867526) (lf 837768490630152197) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 963869282075770932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331803290) (lf 140752723410980) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249001705) (lf 7969876248729490063420) (lf 17249001705) (lf 17249001705))) (node (node (lf 88521357615255) (lf 138547391594572) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 8855401027962940342330) (lf 8523341871) (lf 8523341871)) (node (lf 15101272225) (lf 140754334580840) (lf 15101272225) (lf 15101272225)) (lf 3260675))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 100066161950774) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 9298194960918998990938) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1153043560330412052) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1026920777309929518) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1022435872601735188) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 7231952430489609371686) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1135006071204577332) (lf 12416393367) (lf 12416393367)) (node (lf 3825655849) (lf 9372080995515052818484) (lf 3825655849) (lf 3825655849)) (node (lf 69825498701915) (lf 1022421580829409328) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153056760913526968) (lf 1153030369411907652) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 105014031999119) (lf 1135024762163740677) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228358177) (lf 963883575726948428) (lf 4228358177) (lf 4228358177)) (node (lf 107598382910851810972958756) (lf 1153018271025725452) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3293453))) (node (node (node (lf 1253509) (lf 3342681) (lf 1253509) (lf 1253509)) (node (lf 15637881001) (lf 1144016570537721914) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 9298240003512342544486) (lf 5167947789) (lf 5167947789)) (node (lf 1974509) (lf 7010609509406131847194) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 113260301967438) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1035941170838618158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 140754333909014) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1153022671488221232) (lf 1728691) (lf 1728691))) (node (node (lf 10671579275) (lf 1144014369836744758) (lf 10671579275) (lf 10671579275)) (node (lf 94902964506261946789871642) (lf 8265105215404137693238) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 140202833862871) (lf 140752723574840) (lf 140202833862871) (lf 140202833862871)) (lf 1153060609606975724)) (node (node (lf 15100813471) (lf 1035951068658057312) (lf 15100813471) (lf 15100813471)) (node (lf 14161584323) (lf 1144034160575987788) (lf 14161584323) (lf 14161584323)) (node (lf 128108608413863) (lf 1153009475066789902) (lf 128108608413863) (lf 128108608413863)) (lf 3293463)))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 1135039056553410672) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 8412724217184495861838) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 6789122476433113088020) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 15906250893) (lf 1080981568917209174) (lf 15906250893) (lf 15906250893)) (node (lf 16174932113) (lf 1044959917515800588) (lf 16174932113) (lf 16174932113)) (node (lf 17114718415) (lf 1153024869437767712) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777027746147745798) (lf 123154228576302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1499191) (lf 1144040757645852718) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 140752723378208) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 1153024871048380472) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845205) (lf 1144016568860000314) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 9298239977124063477814) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (lf 17249067261))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 139648580960302) (lf 127004935774371) (lf 127004935774371)) (node (lf 1646665) (lf 9371981935014948159574) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7010609506107596963860) (lf 909387) (lf 909387))) (node (node (lf 9961593105863866925062) (lf 3187075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957943850287122169894) (lf 1135039058096914544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 140754333843470) (lf 14698569923) (lf 14698569923)) (node (lf 17248952557) (lf 1153024869706203172) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910037) (lf 98964972601396) (lf 1677910037) (lf 1677910037)) (node (lf 100617327796375) (lf 1135006070465986612) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510305357) (lf 1022420480646676518) (lf 6510305357) (lf 6510305357)) (node (lf 16577667257) (lf 1153030368875036732) (lf 16577667257) (lf 16577667257))) (node (node (lf 88521357582479) (lf 139647037456460) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672815) (lf 9298140900131284402234) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 7231790286609372577804) (lf 827491) (lf 827491)) (lf 3514795))) (node (node (node (lf 204817) (lf 3342663) (lf 204817) (lf 204817)) (node (lf 3825606697) (lf 1026920781202620470) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 9298185957018279116896) (lf 15638143177) (lf 15638143177)) (node (lf 2056395) (lf 1153009475603660822) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 98965106622469) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 102259682132014) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 140752723279892) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 7231979452087373643814) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 100060658843653) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974313) (lf 9371783759039157452854) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232909938767) (lf 1022439173015715888) (lf 52232909938767) (lf 52232909938767)) (node (lf 1153055660596461752) (lf 1153049061109858372) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 7010483411371519295630) (lf 1008926172358901850) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094107697) (lf 981902372551442508) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 7231970430594467725324) (lf 128108474179749) (lf 128108474179749)) (lf 3244303))) (node (node (node (lf 1384593) (lf 3318163) (lf 1384593) (lf 1384593)) (node (lf 3959775267) (lf 123155906297932) (lf 3959775267) (lf 3959775267)) (node (lf 12322920488879339946054) (lf 1022398488668962828) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 1153011675298037792) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 125354929872996) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 1008923970718318638) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1022413882771505178) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024117) (lf 7231979457584931782704) (lf 1024117) (lf 1024117))) (node (node (lf 14698111123) (lf 102263641702458) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 8265123229802647207990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862815) (lf 882808889312575548) (lf 140202833862815) (lf 140202833862815)) (lf 1139548161054703804)) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1135030259721961548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1153012773601722382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1144052852743716988) (lf 15369412773) (lf 15369412773)) (node (lf 98531217821735768226848774) (lf 8486529207877977800782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789388457) (lf 6125057704176870785044) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 15906349197) (lf 1026940572411920474) (lf 15906349197) (lf 15906349197)) (node (lf 123159128375440) (lf 1022401787338113038) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657386792662171696) (lf 1153029267484344352) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 118208171548823) (lf 126452897726510) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 819754093328646196) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087579) (lf 1022418281489170468) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 1153043562746331192) (lf 2023639) (lf 2023639))) (node (node (lf 12684894349) (lf 119855827861580) (lf 12684894349) (lf 12684894349)) (node (lf 16980091061) (lf 963872580610654266) (lf 16980091061) (lf 16980091061)) (node (lf 6510288929) (lf 140752723689542) (lf 6510288929) (lf 6510288929)) (lf 17249050865))) (node (node (node (lf 1220741) (lf 3522875) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 927840489888661556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 8486511200076538052698) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1153024868632461332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927820697673220230) (lf 3416479) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719401) (lf 927840484519739438) (lf 3288719401) (lf 3288719401)) (node (lf 5570600981) (lf 1022408384810631188) (lf 5570600981) (lf 5570600981)) (node (lf 17248952497) (lf 8560262117887677497380) (lf 17248952497) (lf 17248952497))) (node (node (lf 2214797333) (lf 1008905281503756340) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 9298167918430513791028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389353549) (lf 1022425978204897318) (lf 8389353549) (lf 8389353549)) (node (lf 16443580633) (lf 1153049060572987452) (lf 16443580633) (lf 16443580633))) (node (node (lf 122606352326799) (lf 1135020364721520718) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200551833759) (lf 9371954898024021098554) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859779) (lf 7231844329804901122060) (lf 1859779) (lf 1859779)) (lf 3211529))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 927843788423544890) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 9298240000213807661152) (lf 6107553867) (lf 6107553867)) (node (lf 7584194661) (lf 7969840199041750106134) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187981) (lf 138547391594503) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 1144016568389681198) (lf 12550824099) (lf 12550824099)) (node (lf 122610110882003) (lf 1022408384944848918) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 1153030367398641702) (lf 2056439) (lf 2056439))) (node (node (lf 7969822190145161576596) (lf 1008906381015384118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 1008906378532192310) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393756520526) (lf 140749300523056) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1007707) (lf 1153049061244076102) (lf 1007707) (lf 1007707))) (node (node (lf 8191210140627843072142) (lf 1035947770123173978) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441185969646010416) (lf 1080981565829988428) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9003074083391570215076) (lf 7305793435686459179020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195157))) (node (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 12550758563) (lf 138549069316172) (lf 12550758563) (lf 12550758563)) (node (lf 13893197967) (lf 1022407284762116108) (lf 13893197967) (lf 13893197967)) (node (lf 7584210991) (lf 7010555469509138186272) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 138549069389948) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 1008926169741606958) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1022439171539320858) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958517) (lf 7969876242132420296752) (lf 958517) (lf 958517))) (node (node (lf 102815008776339) (lf 963872583899070522) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 9298140897932261146678) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612367) (lf 1044959920737026108) (lf 140202699612367) (lf 140202699612367)) (lf 14093884496544902398014)) (node (node (lf 11476983971) (lf 1135032459349426276) (lf 11476983971) (lf 11476983971)) (node (lf 6778593349) (lf 1135033558256894028) (lf 6778593349) (lf 6778593349)) (node (lf 1908841) (lf 1153022669206519822) (lf 1908841) (lf 1908841)) (lf 3244321))))) (node (node (node (node (node (lf 155659) (lf 3260709) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 1135033558861054054) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 8265105228598277226574) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960348811304) (lf 1153029266276384782) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5033271307) (lf 3408231) (lf 5033271307) (lf 5033271307)) (node (lf 12684976293) (lf 1026933975342153806) (lf 12684976293) (lf 12684976293)) (node (lf 16040714383) (lf 1022420478901846028) (lf 16040714383) (lf 16040714383)) (node (lf 8523735087) (lf 8191183119025716002848) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 102263507337262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1080987063388209198) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 1022418281220735008) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 8191327243009885143088) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073868947) (lf 1026922978682372154) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 1022435875420307518) (lf 140202699579551) (lf 140202699579551)) (lf 141304358756543))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 56628003266595) (lf 10603823150) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486173379) (lf 9298140915524447191126) (lf 127007486173379) (lf 127007486173379)) (node (lf 8855486620552901755048) (lf 8560027921910960783380) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 1062952877562298508) (lf 1135030262003892320) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1728595) (lf 1022418280012775438) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 7305658340891777351716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782210711) (lf 139646903238702) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 8264979113515059462196) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1022435873675477028) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781975) (lf 8191210156016643063868) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364831690892) (lf 131948912148485) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341883) (lf 1135009369000869946) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 140754334449752) (lf 15101321377) (lf 15101321377)) (lf 3162371))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 1135006072748081204) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 9298185953719744233562) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 1153029266679037972) (lf 1941675) (lf 1941675))) (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 100060658843694) (lf 1466419) (lf 1466419)) (node (lf 565269) (lf 1022424877485293588) (lf 565269) (lf 565269)) (node (lf 974947) (lf 8560081975002093977638) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1080962875541815348) (lf 5973155865) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 9371981916323250487348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 140754334040102) (lf 1826911) (lf 1826911)) (node (lf 17248755897) (lf 1153040264614051902) (lf 17248755897) (lf 17248755897))) (node (node (lf 105014032031887) (lf 1026938371845161046) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796011678) (lf 9298239979323086733370) (lf 139650796011678) (lf 139650796011678)) (node (lf 59930162274341) (lf 7305649320498383061004) (lf 59930162274341) (lf 59930162274341)) (lf 3195149))) (node (node (node (lf 1384583) (lf 3178841) (lf 1384583) (lf 1384583)) (node (lf 15637749925) (lf 1035930179480633402) (lf 15637749925) (lf 15637749925)) (node (lf 14698504331) (lf 9298240002412830916708) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1153043560464629782) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 102265185689658) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 138546787221550) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 1022435872735952918) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 7969822198936891752496) (lf 2056371) (lf 2056371))) (node (node (lf 1270064576834265106) (lf 1135007169977434117) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638710399003) (lf 1144014369366573110) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862875) (lf 1022425979412856888) (lf 140202833862875) (lf 140202833862875)) (lf 2056379)) (node (node (lf 1297089471455625232) (lf 1026943869269082208) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1035947767908483148) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 1153003977508569102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211543)))) (node (node (node (node (lf 548899) (lf 3260711) (lf 548899) (lf 548899)) (node (lf 88255274414891845003001860) (lf 1135039055815114757) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 8855419053356566134862) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145191) (lf 5903633724897170210836) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 11879620749) (lf 981902377114878038) (lf 11879620749) (lf 11879620749)) (node (lf 16174932169) (lf 1022425976460066828) (lf 16174932169) (lf 16174932169)) (node (lf 16175194319) (lf 7305757417884556427296) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 117656804573230) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1135032458745249838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 1022435873407041568) (lf 15101272279) (lf 15101272279)) (node (lf 8523800663) (lf 7010609525898806263864) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797005) (lf 1135009369000722437) (lf 10805797005) (lf 10805797005)) (node (lf 8389107765) (lf 9371972910223507357750) (lf 8389107765) (lf 8389107765)) (node (lf 9371954918371161194654) (lf 1022439174357893188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099733975230))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 126454441230382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 7969786154746709934100) (lf 893003) (lf 893003))) (node (node (lf 9961448974183116652550) (lf 3539315) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1080990365010231398) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1022439170734014478) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 8560118002699601379364) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026205551489900678) (lf 837768495663366196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 981883680853688372) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 140754334023716) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249001689) (lf 1153029269363392572) (lf 17249001689) (lf 17249001689))) (node (node (lf 88521357615247) (lf 138547525812300) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148527) (lf 8265123232001670463546) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441441) (lf 7231763265011608305676) (lf 141302345441441) (lf 141302345441441)) (lf 3326211))) (node (node (node (lf 1368199) (lf 3211591) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 927841589400289334) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 9371981937213971415130) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 1153049057888632852) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3473791) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1035927976698888238) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 1022439171136667668) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 8560118003799113007142) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 837769591349788726) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001999) (lf 1022424879364341808) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153056760913395896) (lf 8191327254005001420868) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 122606218043535) (lf 1135024762768031830) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228325425) (lf 981897974504865868) (lf 4228325425) (lf 4228325425)) (node (lf 107598678058756990325784612) (lf 7231952416195958210572) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3326221))) (node (node (node (lf 1384581) (lf 3391835) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 113260301500492) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 9372081023002843512934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 1153024869035114522) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 117658348478550) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 1080977167783411758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1022405086678351898) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 7969840213335401267248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550660251) (lf 1144014369970962486) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665770) (lf 8412679167994082541622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162911) (lf 140754334187576) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513900345131196)) (node (node (lf 15100813465) (lf 1080987064931844192) (lf 15100813465) (lf 15100813465)) (node (lf 13624729795) (lf 1026943867054456908) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1153011674090078222) (lf 131407143297191) (lf 131407143297191)) (lf 3326231)))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 1144046255673950320) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 8855446074954330406990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 7231844334202947633172) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 3391851) (lf 13624270987) (lf 13624270987)) (node (lf 12684927117) (lf 1135024764445753430) (lf 12684927117) (lf 12684927117)) (node (lf 16175079625) (lf 140752723214348) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 7969849211738563002400) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 123154362794030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796951) (lf 1135039055815114798) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272217) (lf 140754333990944) (lf 15101272217) (lf 15101272217)) (node (lf 7986667575) (lf 7231979461982978293816) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845197) (lf 1144016568994218042) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 9372026953419035902006) (lf 16980091067) (lf 16980091067)) (node (lf 6510338137) (lf 1022435875957178438) (lf 6510338137) (lf 6510338137)) (lf 17249067249))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 819754098831573044) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 9298239994716249522262) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7231970434992514236436) (lf 909355) (lf 909355))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943850287122169870) (lf 1144046257351671920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1022399588717477908) (lf 14698569875) (lf 14698569875)) (node (lf 17248952553) (lf 1153025969217847332) (lf 17248952553) (lf 17248952553))) (node (node (lf 2214797335) (lf 927840488210939956) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 8265123228703135580212) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402715) (lf 1130506871703568422) (lf 8389402715) (lf 8389402715)) (node (lf 17248985321) (lf 8191327249606954909756) (lf 17248985321) (lf 17248985321))) (node (node (lf 105014166282391) (lf 981897977524863054) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911309471) (lf 8486511182484352008250) (lf 105015911309471) (lf 105015911309471)) (node (lf 843875) (lf 8559955859918876213260) (lf 843875) (lf 843875)) (lf 3547567))) (node (node (node (lf 335889) (lf 3440973) (lf 335889) (lf 335889)) (node (lf 7046832169) (lf 1135007172259708982) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9371972933313251541088) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 1153018271696814102) (lf 2056363) (lf 2056363))) (node (node (lf 1187983) (lf 9060319237) (lf 1187983) (lf 1187983)) (node (lf 12550856883) (lf 963872580610506798) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 1022401787874983958) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 8191210143922015158310) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 100064484229174) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974297) (lf 927841584031563830) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451415) (lf 1044959919931719728) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056315) (lf 8191327255104513048646) (lf 2056315) (lf 2056315))) (node (node (lf 8191075032088930599054) (lf 1026940570734198874) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094107681) (lf 1008923970718318668) (lf 4094107681) (lf 4094107681)) (node (lf 9003074085041039229124) (lf 1153024868095590412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260687))) (node (node (node (lf 1646737) (lf 3342687) (lf 1646737) (lf 1646737)) (node (lf 1400995) (lf 125354929586252) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339945998) (lf 1022399588180606988) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211047) (lf 1153012774809681952) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 126454441500774) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 1080981565829988398) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 1022421579353014298) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 7969849220534656024624) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 927843786745823290) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 8412697182392592056374) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245099727) (lf 1022425979681292348) (lf 122610245099727) (lf 122610245099727)) (lf 2089087)) (node (node (lf 2617548835) (lf 1035953267547095140) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1144037459110920268) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 6936768483318561112078) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 1144052852877934716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497987) (lf 9298239990318203011150) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638241481) (lf 6936714443421567451156) (lf 15638241481) (lf 15638241481))) (node (node (lf 1206973497100812292) (lf 3408241) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498378748044) (lf 1035947771666677850) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 131955221397648) (lf 1022405085873045518) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657386792662138928) (lf 1153040262600785952) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118209782161559) (lf 131950321729582) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 1022420480512458788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2023607) (lf 1153049060304551992) (lf 2023607) (lf 2023607))) (node (node (lf 12684796045) (lf 123154362794060) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 981886979388571706) (lf 2072765) (lf 2072765)) (node (lf 1585320401457315872) (lf 140754334302278) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 17249050849))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 963869286907691060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 8855446081551400173658) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 7231979442191768993812) (lf 1958125) (lf 1958125))) (node (node (lf 927828394321764486) (lf 3441021) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7583703087) (lf 981883680853491758) (lf 7583703087) (lf 7583703087)) (node (lf 729157) (lf 1022413882368851988) (lf 729157) (lf 729157)) (node (lf 9445818464107210014896) (lf 1153040262869221412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410069) (lf 1008905281637974068) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 9371954894725486215220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794701) (lf 1022435873809694758) (lf 794701) (lf 794701)) (node (lf 16443580601) (lf 7969876249829001691198) (lf 16443580601) (lf 16443580601))) (node (node (lf 122608365609119) (lf 1135020364855738446) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015844192414) (lf 8486529196882861523002) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859747) (lf 8560009903114404757516) (lf 1859747) (lf 1859747)) (lf 3227913))) (node (node (node (lf 79791760605869320014184452) (lf 3490127) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 963872585442574394) (lf 12416524455) (lf 12416524455)) (node (lf 13893198019) (lf 9372026976508780085344) (lf 13893198019) (lf 13893198019)) (node (lf 8389533805) (lf 8191201127926667378710) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879587985) (lf 10604290094) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 113254932774958) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1022413882503069718) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023651) (lf 1153040263003439142) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1008906381149601846) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 1026920777310109750) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932669026382) (lf 140754334122032) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1007675) (lf 1153043564893814872) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140077751713934) (lf 1135026961187028997) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441185969646010400) (lf 1135024762163740748) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1892455) (lf 8560262104693537964044) (lf 1892455) (lf 1892455)) (lf 3227925))) (node (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 139648580960332) (lf 12550758539) (lf 12550758539)) (node (lf 14966972615) (lf 738667312957390860) (lf 14966972615) (lf 14966972615)) (node (lf 8523735143) (lf 8191147090228696973344) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 138549069406332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1080983764853276718) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 1044959918455324698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072821) (lf 8191237171017337569328) (lf 2072821) (lf 2072821))) (node (node (lf 120407194820755) (lf 981886982408585274) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150620029082) (lf 9371927874227233570870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245034143) (lf 1130531062436134972) (lf 122610245034143) (lf 122610245034143)) (lf 14093884496544365527102)) (node (node (lf 12013854883) (lf 1135032459483644004) (lf 12013854883) (lf 12013854883)) (node (lf 6778626117) (lf 1135039055815114828) (lf 6778626117) (lf 6778626117)) (node (lf 62129454243941) (lf 7010609502809062080526) (lf 62129454243941) (lf 62129454243941)) (lf 3277089))))) (node (node (node (node (node (lf 286731) (lf 3309861) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 1135033558995271782) (lf 55528894308389) (lf 55528894308389)) (node (lf 125357547602052) (lf 8855401038958056620110) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960214593576) (lf 1153030365788028942) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1812062219) (lf 3424615) (lf 1812062219) (lf 1812062219)) (node (lf 11476967565) (lf 1080977170870698062) (lf 11476967565) (lf 11476967565)) (node (lf 122609439662223) (lf 1022421578413490188) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449731119) (lf 1153022670414479392) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925139) (lf 8926101550) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 1135030259721961518) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 1022420480244023328) (lf 6510288969) (lf 6510288969)) (node (lf 16443547829) (lf 1153040263674527792) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868939) (lf 1035930177802911802) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094124085) (lf 8486529194683838267446) (lf 4094124085) (lf 4094124085)) (node (lf 140202699514015) (lf 140752723623998) (lf 140202699514015) (lf 140202699514015)) (lf 140204310257855))) (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 113260301500462) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 9371927891819419615318) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 1153011674492731412) (lf 909421) (lf 909421))) (node (node (lf 1187981) (lf 3391859) (lf 1187981) (lf 1187981)) (node (lf 1062952877964951692) (lf 1144037461258649696) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 712787) (lf 1022424877082640398) (lf 712787) (lf 712787)) (node (lf 17248952559) (lf 7969741127546529169444) (lf 17248952559) (lf 17248952559))) (node (node (lf 6715326495144419672198) (lf 139647037456430) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 8412553066105004310580) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868874) (lf 1022439172210409508) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577781943) (lf 8560145037491505184828) (lf 16577781943) (lf 16577781943))) (node (node (lf 103364428988556) (lf 131950321729612) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228309039) (lf 1144016568389828666) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490593) (lf 1044959923018727518) (lf 141302345490593) (lf 141302345490593)) (lf 3195139))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 3288670247) (lf 1144013272002838580) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9371972930014716657754) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 1153030366190682132) (lf 1958115) (lf 1958115))) (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 927841584031383598) (lf 3691421747) (lf 3691421747)) (node (lf 958485) (lf 882786899080019988) (lf 958485) (lf 958485)) (node (lf 974931) (lf 1153018272770555942) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9298239976024551850036) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1022418282294476848) (lf 53332690034775) (lf 53332690034775)) (node (lf 15638143161) (lf 1153043563148984382) (lf 15638143161) (lf 15638143161))) (node (node (lf 122606218076303) (lf 1035945570965700694) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228358201) (lf 9372026955618059157562) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 8560027917512914272268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244301))) (node (node (node (lf 1646727) (lf 3227993) (lf 1646727) (lf 1646727)) (node (lf 12416589993) (lf 1080966175754420282) (lf 12416589993) (lf 12416589993)) (node (lf 981897982089117834) (lf 9372026978707803340900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177957) (lf 6936696432321592819738) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 10604290124) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 139646433067054) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 1022439171270885398) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8191183127821809025072) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265098) (lf 1135007170581987382) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064487979) (lf 8412643139197063512118) (lf 33539064487979) (lf 33539064487979)) (node (lf 123710025195679) (lf 1022439173552586808) (lf 123710025195679) (lf 123710025195679)) (lf 2072701)) (node (node (lf 10805829785) (lf 1026943869403299936) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1080983764853276748) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 6936696425724523053070) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227927)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342749859) (lf 1135039056419192944) (lf 11342749859) (lf 11342749859)) (node (lf 56630687899719) (lf 9298140911126400680014) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 6789077440436839301140) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 15906250917) (lf 1008923974879150166) (lf 15906250917) (lf 15906250917)) (node (lf 16175079631) (lf 1022435872064864268) (lf 16175079631) (lf 16175079631)) (node (lf 17114718439) (lf 7969840204539308245024) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447000599) (lf 119855693643822) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 1144039658134208558) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 1022439171941974048) (lf 14564384969) (lf 14564384969)) (node (lf 8523800631) (lf 7969840217733447778360) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894363) (lf 1135009369605242938) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 9298194941127789690934) (lf 12685107381) (lf 12685107381)) (node (lf 9371954918370892693662) (lf 1044959921273897028) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099197104318))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 131951999451182) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489772093574) (lf 9371954913417183887446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 1153018271562596372) (lf 892971) (lf 892971))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994319) (lf 1135033560538775654) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 16175177961) (lf 1153022670682914852) (lf 16175177961) (lf 16175177961))) (node (node (lf 7896026205551422750854) (lf 837768495797583924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 1008905279020564532) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1022413883576811558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249001657) (lf 7969885255928744820796) (lf 17249001657) (lf 17249001657))) (node (node (lf 105014166282395) (lf 139646433067013) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705591) (lf 8486484160886587736122) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821409) (lf 1152999579327774732) (lf 17248821409) (lf 17248821409)) (lf 3416479))) (node (node (node (lf 1630343) (lf 3260743) (lf 1630343) (lf 1630343)) (node (lf 3825541157) (lf 963870386419318838) (lf 3825541157) (lf 3825541157)) (node (lf 1777865) (lf 9298239996915272777818) (lf 1777865) (lf 1777865)) (node (lf 1859787) (lf 6789122477532624715798) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 1135007169977434158) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 1044959918052671508) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 1153022670817132582) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 1144013270459334708) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 7600896327959819272246) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701911) (lf 1022425978875985968) (lf 69825498701911) (lf 69825498701911)) (node (lf 1108019664322756792) (lf 1153040265016705092) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 122608365592727) (lf 1135024762902249558) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228325409) (lf 1008919572671742028) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 8560117989505461846028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162383))) (node (node (node (lf 1646725) (lf 3490139) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 117658348077132) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 1153025968546758682) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 119857371734106) (lf 12013707411) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 1135020364117164078) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 1022407285701640218) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 8191201142220318539824) (lf 2007157) (lf 2007157))) (node (node (lf 14698143899) (lf 102259682131973) (lf 14698143899) (lf 14698143899)) (node (lf 94905178124558541550665754) (lf 8486466144289054965814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862863) (lf 1022421581634715708) (lf 140202833862863) (lf 140202833862863)) (lf 1153060609606975676)) (node (node (lf 15100813457) (lf 1135030260326170720) (lf 15100813457) (lf 15100813457)) (node (lf 14161600707) (lf 1035951066443415628) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 6936723447322287325198) (lf 135805189808295) (lf 135805189808295)) (lf 3162395)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 12148088997) (lf 1144046255808168048) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 9298167932724164952142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145189) (lf 8560009907512451268628) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 15906349221) (lf 1144031963700510806) (lf 15906349221) (lf 15906349221)) (node (lf 16175079569) (lf 1022398488803180558) (lf 16175079569) (lf 16175079569)) (node (lf 1657386792662171752) (lf 8191210140623480274976) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10256777044238889312262) (lf 125353251864622) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930791) (lf 1144046255204073518) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 1022408385884373028) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089207) (lf 1153025970560024632) (lf 2089207) (lf 2089207))) (node (node (lf 10805747853) (lf 117656804573260) (lf 10805747853) (lf 10805747853)) (node (lf 1548469) (lf 9372080996614564446262) (lf 1548469) (lf 1548469)) (node (lf 6510338081) (lf 1022439174492110918) (lf 6510338081) (lf 6510338081)) (lf 17249067233))) (node (node (node (lf 565253) (lf 3473723) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 837768497341087796) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 9372081014206750490710) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 7969840197942238478356) (lf 811051) (lf 811051))) (node (node (lf 711647915559436422) (lf 3375485) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943849737030778894) (lf 1144052854421438588) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 1022405086275698708) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419314353) (lf 8560172045895129923620) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410071) (lf 963869285229969460) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322647) (lf 9298140896832749518900) (lf 135802505322647) (lf 135802505322647)) (node (lf 745549) (lf 1022421580158320678) (lf 745549) (lf 745549)) (node (lf 17248985305) (lf 1153040264479834172) (lf 17248985305) (lf 17248985305))) (node (node (lf 122606352326807) (lf 1008919575289135182) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866551) (lf 8855446063959214129210) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 7231799293808627335180) (lf 1876195) (lf 1876195)) (lf 3383707))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 7046897705) (lf 1144014371514466358) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 9298194964217533874272) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 7010609507207108591638) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 126452897726469) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1008908577555300398) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1022405086409916438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 1153025969352065062) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 100064618446902) (lf 14563942553) (lf 14563942553)) (node (lf 12416639157) (lf 963870381587398710) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 140749300326448) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024123) (lf 1153040265150922822) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140627843104918) (lf 1026940570868416602) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094042145) (lf 1026938369496236108) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229092) (lf 7231979437793722482700) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326223))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 1532075) (lf 126454441230412) (lf 1532075) (lf 1532075)) (node (lf 13893198023) (lf 1022401787203895308) (lf 13893198023) (lf 13893198023)) (node (lf 8523751535) (lf 6789194540624220913696) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161207443) (lf 131951999639664) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 1135024762163740718) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 1022424877887946778) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958565) (lf 8191210149419573297200) (lf 958565) (lf 958565))) (node (node (lf 14698111115) (lf 927843786880041018) (lf 14698111115) (lf 14698111115)) (node (lf 105015911276699) (lf 8486484158687564480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202699612375) (lf 1130512370738184252) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902529118)) (node (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 6778560579) (lf 1080989262411497548) (lf 6778560579) (lf 6778560579)) (node (lf 9076843046387410583718) (lf 8191147080333092323342) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 98966650126382) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 9372081009808703979598) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241449) (lf 7010501419716539875348) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877965000868) (lf 1080983767940464730) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131956429406352) (lf 1022407284896333838) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657386792527921200) (lf 1153043561135718432) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 100615985488019) (lf 138546786975749) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 8486322028001467220020) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066955) (lf 1022421580024102948) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783975) (lf 7231979464182001549372) (lf 17114783975) (lf 17114783975))) (node (node (lf 846764701211852940) (lf 125351037075461) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1564735) (lf 1008908577555447866) (lf 1564735) (lf 1564735)) (node (lf 15101321433) (lf 1022439175700070488) (lf 15101321433) (lf 15101321433)) (lf 141304224686305))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 1035927981128999046) (lf 981883685417205812) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7047159881) (lf 9298167939321234718810) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 7969849205141493235732) (lf 1941731) (lf 1941731))) (node (node (lf 927828394254614662) (lf 3473789) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16174686377) (lf 1135006070465789998) (lf 16174686377) (lf 16174686377)) (node (lf 958553) (lf 1022418280415428628) (lf 958553) (lf 958553)) (node (lf 974965) (lf 6789194543922755797030) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 8486529193584326639668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024097) (lf 1022439172344627238) (lf 1024097) (lf 1024097)) (node (lf 16443449529) (lf 1153029269497610302) (lf 16443449529) (lf 16443449529))) (node (node (lf 87421577519247) (lf 1144027563976278094) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650796044470) (lf 9298185936127558189114) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069)) (lf 3260681))) (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 15637749927) (lf 981886983952089146) (lf 15637749927) (lf 15637749927)) (node (lf 14698537163) (lf 9372081019704308629600) (lf 14698537163) (lf 14698537163)) (node (lf 7584194637) (lf 1153024868766679062) (lf 7584194637) (lf 7584194637))) (node (node (lf 1319057) (lf 10604306478) (lf 1319057) (lf 1319057)) (node (lf 6863008549520194945170) (lf 117653516156974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881991) (lf 1022420479572934678) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023635) (lf 1153049059096592422) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 1026920779524898870) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622745) (lf 1035927976699068470) (lf 12416622745) (lf 12416622745)) (node (lf 12913288357932668993614) (lf 1022420481854636088) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 2072827) (lf 1153049062452035672) (lf 2072827) (lf 2072827))) (node (node (lf 1318945) (lf 1135026961791287386) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 1144031961552699468) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 65427989127207) (lf 6051198666989325418510) (lf 65427989127207) (lf 65427989127207)) (lf 3277077))) (node (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 11879669925) (lf 963883580558852174) (lf 11879669925) (lf 11879669925)) (node (lf 16040714439) (lf 1022408384273760268) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 1153018272367902752) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 98964972404782) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1135026961187029038) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1022407286104293408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 1153029268558086192) (lf 2007269) (lf 2007269))) (node (node (lf 102815008776331) (lf 1008908580038639674) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150619963546) (lf 8412724203990356328502) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612319) (lf 140752723607612) (lf 140202699612319) (lf 140202699612319)) (lf 115457101795695841518534718)) (node (node (lf 12013887651) (lf 1144039658604183652) (lf 12013887651) (lf 12013887651)) (node (lf 97926681079912863791333380) (lf 1144046255204073548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1153024868229808142) (lf 57731273498697) (lf 57731273498697)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p32998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5607086d30db61d2c13382b9212a01f47e286490dc61b6c2f9804f0de21984369874b068e1d843aa8765168226245058389074a0f6c8208768968336ac6a285e11b39261684386e30db6192436990851682261430b86bd0baa1d2c2eb826701c200fc03e8fc51a6a1d946c0838d0712086c4974d358c921b8c36d85f3009e1d9450389911a6a0e1c10d894a9a6b35f469a85e11aed261684386492116261484cc2670c461af2843c6db0da618844fec44f0e9126165a090850caa421c4c289fb13fa2efc03e49858eca36046ae838907ae26144c18d15212f037c03e5087968242143b290971b020e244c28983210d425e5a089fb13fa421a845d0850db61b4c3a58d811ada0f4c8454bbf814e0a8a5a0d0850db61d9436990951b022d043a68d6d02ae0f5468a4b418c2e0d7c84b8bbf070e2d0284bc35f0c2e2c9e1c68389164d425636d86d30e9205643a549d78f8a22d43f249d593ae275403e509393ca279c03e509190021eea845c6b91ab9421684590850ec614e42a18be2a11f00fc2044803915e200a846c9ff140201f2845c6e30c921b4c30b86bd0516175a844c0d500f942163b190851889421e160807ca10b14dc5fc50839ee20f6a840c15900f941fe25683ef085141f61a2833d01e6052c094507b849a082282ec7630a5614a4325905ca0f3415c2968659096a12cc13c8275005941de0b68f7787263dda83ac7610e3e1a3c3c550738eba0ebc43b427384e60822838c0dd03e141be4588860a0db056413380e100f941ae423883aa0d3209c833c8a311113fd631d8ff5106d3fce3ae83af1fe5419621385f0a0c7231441890618eb21de4364836ca0bf3e9445b505d8dbe1e4282dc75d07423fca7fdc5b51ff54166385867d0eed415e32786e70a59415620985e2a04317f434c4f6b889a01f27b4c7651ed20e047b582db05ba4082829c7f70fdf22cc3f747bf8f7e01727b4c7650cae09ec13e8f68905b22bc41644d78956135a44bc8970c7541463458788a09f19ac826c45f2065412e3908788a03f1d9437582db05ba407c29750498eca05e429585290cae1bac1c147af8f5e22e2823c6f10f6f1edc45b87689f4305b481e41878eca061c2328fa1208d1df63ac877ca08f1d9413e818707014116341877ca0871a2c3c75041917222ec42048778e1e1dea3d9c7b310ed40fe28184d6a07b1d9416a83b506f940ee3b283b90f2140e605481d4a06f1d940c1901889fb1ca4092834489ef13f436f84f6a06b1a143ac870f07661de2819c68d0cb140c6230845d005940be803902d8eb21c2c33e8778a05716d42f350298b721a4421387250bf1409e12f82590bad224e3db88930c7540962dc85bd047521be3d9886ea04722ec436502188ca407e231802c893f127c436501da002232a80dc5bb0b7a00b280cc4ad0af214ba80bc70d0ab21dda42bc8a310ad40560bd817f0059404e45c88bb113940467b7889aa01f19dc806c7590ef1402e1c9829ea01316dc3378fc8a00f3fa446248198dd613fa3dac7b510311ec63ac877f11961ec441288c90f5e20cc13782cb1fca0db4802c3d3063d400e40a90019162221a7ffc26f05653ff61c9837a9ff7104c2f34ff99112228c4314ff781b20b0a7f2c77f1fca0aca7fac8a3112d3fce165836c9fe309bc16583729fdf129c26a4fed895a1ca42bc812509fd1dde3ac87769fd709bc15e82b29fd3231c45b4fe79146205a15bc75904de0ec415b877f1fcb205c45188cc9fc703ac0854fe1809a08e23dfc8990f7d3f7e1f3842a8bd301342f4823a9fbb00f412c81f704390c461958360860f0c1c36c83109fb722d43fc4167895a14a20b2c167000a0592078c0f101de1bb27ecc2cf06f53f5e093872902513f56166833e88ff110c23f849c9fa7136c27086ec9fa300ec0a8807c9f8717ac2238fc28bdb16e42f686589f9f1c041854fcd84b6096414f4fcb888611f42174fc98eca09dc32c4fc3809a3f0a7e3c32907793f16026825d00f93f0e11e802b08593f062dc87610e3e1bb27dfc3611f7b1c041874fbb8316063c1874fb985f60d82400c8b510013ed612c8fb48003001c00082089f6f05540f84fb5809a07dc11e4fb3809a096c11f484b9166212a7d8c1eb0ae616c27d7c75f0cda1c0c3b64fad88a201f27d5c8b70f6e20c4452836d0c6e1b3a314c6290c5e1b3c1b68fa9915222c441a4fa780e2145a0c0c4a70a0613520bec17d030200b27bac4ad0ec63dd4297846308553e9646388309f471d64165870f06e63e043bc449f8f5e232224cc49900ea127a7d0c6eb0a5d3d9e7b3852e9f3f108c0164f9d8eb20ec4342826f0efa3e041b84f9b86920f727ccc12509f13e5e7c9853f18d53e56167830e9f271bf47c8c6711f1f1d7c1ce87729f1b1d7c338839d0dfa1db27c5c5b70ba93e263f388af0fa521163da88449f0f112c3a44f858ec612b42ba845f0a4d3e0e3b184ad0aea117c2974f7d8eb23e0a7bcc7591efa1edc45b8f7910661ebc4648f838ef61df435f86270ed13de61b786c31ef13e064648f7f917620ca7bec759106223141b786c90ef53dee164836c9ef30dc431787689eef09dc1bf4f7588be12b42974f7387ce110437f84049ee320fc7b7c8c711893db63d988ce9ed714b437583809ed314b47b3c4b3096a00b27b2c3ed08613d8e39187909ec3153422b841308e5) (ReplayFast.packedGroup 6 0x1c044a486ef0da216cc46d8039005e00f420487e302061f3c02e87bb1b6622d415c87c5056a205445888a901560ff425d80a31b8e36fc63e85df0d9d02ae01e803f1d71021610380a1007e1d544fd85e71d5e0fec502870112921b4420484111b660ae449086810f9e09c405582b5102622ec4198895044a0ba404282051b5902163808949044a0ba408182e711b600e4017805d0f7622d43e2808507fa130c2e180a31b61021601c803f010a322c6e9836d06d70e4c4c740858b6600bc01f80850106028c1b58663131e18ec1c98d72844b16cc01d85ff010a08942e185c519a218ea112c5b3007600fc6638e430b8218ea055c921015621e2103ceaf140a179c3808949007e1d544fd803b007a18041038e251d6e130c75d873f069a3ab2050c5e70e02252405083f7044910464a483f78592263c1a7c039007a09dc32a40a1807e1d544fd80a102030404102c3fd1355040601c803d007e39c40648dc28143179c3808949007e1d544fd88db007200bc2048205069e1044173810105d236b41fe83f70986170c00787a9115e1f1c0508db19b9e1cfc6ee4dad9b661aac6d980690072004402f803f1b62078c06489ef1b5a123c05d4db180d2004402f803f1d1637a414080bb08f61962208c03b007e17fc0648db4869f00e401f80c5018636ec2e18dbc844b36c401f875513f6179c75783fb1c461c0437786d1081210441a789211d5e28142f38701129200fc3aa89fb11b600bc3f18103020201743dc87bb116622d43d287c5013a00e4017803d007e370c6df83f7044a003a3f1c0690076004402f803d1bbe386c24080ba869f24843e789211292081446d806b007200bc01f806d069e0b9c081810100ba1ee43dd88b3116a1e943f187c5001e02741fb8dd71b9a0c440888db6882310444904db59c2a170c70b47cf873e0eac50d87bd8d161e2a208cdb1007e1d544fd85e71d5e0fec38089490dde102447d87bd08220e7c1d19077131d1ef650288db007200bc02f8017007a01bc3de80af08de10ac70d810300ba1eec45a87c5013a371c6e285e11b7d104650288db007200bc02f8017007e01bc102834f0206040402e87b90f7622cc45a87cf0f4a1f14057800f013a11bc20883f70856376a1a7c8db007600e4017803d007e17fc04e87c5116a1eec02e834f1b6a0a9413b898f070e38d42e18e389b6b0e141c982ed131e206c3ae826f118e20c41b64db3807200f435e864d054117fe01d8039007e36d42e18db287f7281401f85ff07f63d4a6d8ceaf00be0054036823a8f7b00ec01c802f007a00fc3e987cf115e22cc3de87c300ba040c6d88e2107fa027a757c5e70da200fc3aa89fb00d601bc20486890be23abc23e848f084e41444d589ef139a145c50d83fd0a9e140c7a64eaf9c46259c2f386d11d4a1a242f886d700d2017c00b806f0852126c2868751065e13e42b688fa9c47179c01f87551c4627ea750c03d007e3a8476685c31d953a9634485f29c470c4c380894900d600f401f806d06920d8478e8eaf0b863c62444c58520a1179e01f875513f610242f38a1b0e2e414434587490f16140444488fa93bf3e9441f48898a8a16cc02f8015002e00f401f806d00de15fc2c285870776277c4e689bb0852248411c896709561a1c2f88a050826089c6be8ea50b863b622f3c5e710f326ec2478861935614f44f745e78bce15442ac89ef139a1c2638d850d0e91179e71189ef0d061d6401f875513f616cc3848689140a248438583ab0efe233446588a31162222443085e70e92143485b90bc8bcf1c7485d8967044e179a384ce2313de1a0c3ac89ab08ae42e4239885910ba22c443c8861119e42f43a487090e3a1dfc1d48966a17b140428689cd0e1a3fba85cc40b21761d242f8850d217142ee38c871b2173281485bc4131399388e2c9846f00d201bc24d4e1b807600f47128e230bc2386a3aac5b70ea9221e44388b110b11d5637f86170ba919561c982a48813102401c803d0eaa195435c82a0a16b228c44050b38cfa178a858c8af0f7a0172848c05d21220822857c6f10cc216cc186830b04060e14856c5c90ed2421e43f88b1117942160a5807c9b57137c27381da9b4b42142844d9386b601f26b6c8b30fc5351628a807c931305544c448a79176229c367498583ca1f6e6d587e68db722d43ed4409a10e26143aa86db0811345629d8bf4881316fc2048da499d7017404e8d350f75102620484bd1b251b6e35c87470db6037c6b68ceb1ab91b6e3a386b90c4635b46ae86db00fa055c675c3d91a2930662a18be08db70124026804b0db61b941a08d6d1aba33ac6598d4506360ab44814c0981ca044a602cc050a8e15242a58c08980b301460c8553185d30162aa85571809309e605855918413046613854d1821300e2a78551180542ae85585310a6e2fca855cc3f0a7a2fa2854c14d024d3f6e7ed87c4a14f1454852c49700f9428e3858713172d4286190909f919620964588824a13b1be484dc8b111521b3a40ec8bb1039219e4578866a12b1fdc845c8b30f9d42164338dab915e1fea6ced067106d35f638884d51ff2178a6bbc537180134d645a87c49a5b04941a04b4182ae262606e807c8eab261484386e30db6192436986bd0e96425413380e10eaa262403e8fc5009e17cc5a08a068eab1d544c4c03d007e36ac69685c31b25)) (q (ReplayFast.packedGroup 6 0xc36e85b9007e1d5401e840904721ef42348a0913260e8c68f8d8313fe170c20844698756361a11cc0030ca200f401c834f010a0e3415082b90dea1d5c01f875500760e7c6698d2b05ce0f6c42088bb117220cc3b4834d0cc2260a103c039007a0a92001c085007e1d542048003040e0d3c3ba805f002a01b432a87c5015608e41df82811dae11a448b89051232198437883890b8111a62348389130e089c4a844698d0a1d5c234870f044e1de44fa88c50cc2411a3e2c6550eae24fc47f892d0cc21bc434283890f891f8e1c7803b007a12ee3808f9488d3257c3788468840f081c02f806d002a12ec11c8281007e1d542ff871720a21ef41de88890ae6161c0e4857f037a1f8c40ac90f0a6a244a3f1c05f00de005c216806d002a08e43e787e31027276429a89e88fc7205411388130fc5205601d8039070a067a409c3971da11f8e49b893508263b6a3e7c9590a6a256a2ffc05f00da005411c803d007e25ac49289ff14120efc4c983a70b661a0438982271da63a8c1c4826f0b86416c6ce85e4840f17fc38b87bd007600f410383b911c1180601d803d040e24a22ffc03b007a2534103c701040d12ee38e80ab04e325343de83bb11c1000e042803f0eaa017c00a806d000608e414082710976179a1eecf7107b9179e3ba806b05c201b41b083bf0dea0e3432a846906923c5a25dc06b05c201b41b086f5071a12ec48b8901123219841d485c089770e3437a83ab08d20d241c98f1288d3257c4b086610b8109c602f806d002a000c11c8281007e1d540358069081209c425d871708d112ee03582e100da0d8402f8015047225ac49289ff14120e9c16383490b661a0438982271d420c7c2fd88290bca211c445427180be01b400a800304720a0403582e106c210241a7847912d60efc4928a09074e09c223cc71720a21ef41de81c9007600e40d0445584de416a1a6c26f1ef50a0630687191d49000e17080850eae00fc3aa871d00060d341a78281122e260c593865508a90a060ef80850cc21bd43ab8039007a0e3432a87a90ed222dc45c88c7117620c442083df05720a84140826d1ef6261a1a6c4090e3a000c23c803f0eaa27fc20480030e3a0d3423cc06b00d211a682887bd037a16940f8434d810a0e341a786610dea1d5c492899304de0b241d185fe80071c740428757007e1d542048003122e0e341a689ff075611541a7898288ab1a1401f875504de0b241b688371076228c423881711a240b44fa860d1d4a0a0410f82b905650d363de83bb11e10a06306802f8d121af2001c08508aa0d3c14086550cc216cc37a8757007600e4017803d007e1a541c687a91ce63ae47138dc90ed204ec06488bf1172228c45d8881108217242fd843d1b660ae41ed834d0c0a223c44888af10e61f1c3e0809d00060172140c409010a11541a7871d05021ef44928993071a0e8c2f34281873e10240428455069e1c741c685e720a20e3433085b30dea1d5c14085fb21590a06234868b00d201bc6d982810cb211e425d849a8bcf19842d986f50eae24944c9826f05920db441888c70b8b21ec40d85cf098a0bc222ac0850812179c38e87bd0cc21bd43ab838d08aa18042e2860d141224644c383ab0d0a1f16137863b8ed23fa483145c5871a1d5c01f85c50caa1f122e2cdb305721ef401f892513260e8c2e282810c763c9a3e2cf490b863cfa3dbc8a310b511561c6871d0f7a198437a86010f5224944c98455074636cc2fd84108f53170432ac3ab074a241222ac38d0cc216cc3ab803f124a264c1d1845508220a0431dc5c31e3d180616a82771ff917b62aa87768bcf021433086f50eae0e7c2f3860d0bda24641c6834f0c02261a2f6c5e70bf60e7c04286610e3a1bd401d803908120e342e0834f082241441dd81a100d2004c008806f031215942bd849a88d300ec01c81a8882319842d986f50eae264c208892504de0b241b68831118e21ec2e384691361179e04285ed0b8636cc15c839f0cc200ec1c686f50eae179c726460184de0b242ffc36d0f6e20c22f6cdb305720e7c330803b007e0e3437a87571c8a179e3b482e70bbf230c42283da8b8b264c504892504de0b241b686890be23a942f6883708ee087c45189bf102e1a1c15945c18eae40bc3b44455882211543558658897711e400880170aca119a208c993124a09bc164836d0d023fd21fdc2df0dd902ae38080aa87ef0b3c1c282c5131e1d7413783ad06d909c611383491d9108968348204840f0b3c1c8830e840b0b1c1a4831e82073f9c41b4085810a00fc3aa820513f504067d486ce815700ec01e80aa810b00fc3aa89fb0dee0212055c2cd020502162048921044a02142fd803f0eaa27ec35c81010156081a112c3ab0f9e1c5c50d4207807600e401e82a1054e09b413b8385131e1d7482d836d12ce0b14164894902070d5c18640ab8b6602aa080c0850d7224842fd803f0eaa27ec2d98039007a102436887010f9e252415082a704da09dc1c2898f0eba0b241b680ab9062231c43d85c70cc626aa042c085007a34ac042803f0eaa27ec6c885c31b5102861228d40810b021447d81eb10c102162f38701129200fc3aa89fb010a04041fb8085040e028401f875513f600e401e80ab010208146e140ab840e028449082711d5e2814340806d00be005411d8085007e1d544fd85e707f6) (ReplayFast.packedGroup 6 0x417c1b74ed98e3e184c3a4868f0e3e111422985f09daf097c7f04ed382a20d82725c4c31c953b2e3a4870106c13b2633687030ed5175630e85d49d77229c4644eb9812202da75bc0f30296049a757c26b0c493ab613b83809d4b0e441c04ea384ce0d82750c05d101e08a2745c24b216102fe04880be9ce7086c1844e719cc213447a24e4d872a0ef2721cd6d0f5938e604880b89c4f190c3b54e258e2e1e22711c45f0a4d02f606a80bc9c431a4c6db4e1b8d2615bc3c44e1784d2189270ac029024d37a60798126896313dc27a84b1024d377e2b08ddd895a149a6edc7171baf1a4c3c4485990b241bc26a4dd39dba17847ab4dcf87ce10b26bec757215d30263b1907893131d647f247b187621ec2430c5b710c120c60318830918f16d46be48c5892a429a45dc63b20f918ae3b18f668c5318ac31445d58b6e175245ac71120a90ade34282b69167013c7e548b1809e3dd2457c3af1f4522b633f8f60915716d4462485b8e52216a23cc6df08f10d363ae834c914b010c60448a38b6a42ca444c76111112286133898884e700d41394899806a41ea188c14b0621225e1d68ff090ef1d6443b488384c63ee21b8c75d06e1171e2d985c6820b00cc08245e38b6a178a105c0350415083601a820c841300d410443ff806e0ffa04ec0310139027e018809e814700c4051411580860452089c0430225045e02181168223010c08840ad808202b2057c041015d02ce02080b281630104058422b808a08aa116c045045908a60228228845f01141174417808e105a20cc0470831105602384148837011c20d477b8eb21dea2f2c5b50bc921f645d887c8f77231c3dd484f918e220a3d5c8990f55203644c880c900b226440247c991321f223eac8990fa9211e44c884e901722bc40547e7915e1f9a3eec8af0fb920a642388289123228c44b487f9146228240fc8b1103d217e458885e90eb22c443f483d907a21d2435c83d10d5214e41e885290e721cc448480f90e6203a403c873100d1e9e45a87a6909322d442447f1916a1fc23d2c8b30f4921c64598870901322cc40446cf915a1b3a3e0c8ab0d9d1eee45286ce80bb1f0402e47b98f7601723d6c7b900b9003e3d6800e8f571eac00747a78f4e003a436c8c9117621b428e4dcd8eb241121b6c75d06d90dce3ae837286df1d741b7477f8eb21dfa28ec75b0a3917262d985c88b9b16cc2e645cb8b66172a2e7c5b30b9d230e02788c288ef013c23b48a9809222a26e3c04b215102163b080848f7b1d843de475f8b723a92204c75f08113716027907e9b871d947bb4dbf8eca41da6dec761208536ee3b090509b6f1d848254db580963f5a2f4c25b0bd136ce12c8fe09b6316dc8134dad80763f8a6cec04f1fbd35ce34190169a8b1d8c80c41678ec6059a668c7651fb1331e12f8fc28477013411d423d809a08f2120c04d048110b6027842c8863013c218442b809e10aa214c04f085110be027842e9917013c7b2478d8ec21e323c5c7610f151e3e3b0878e8f131d843c447918ec21e4263ec7611ec508fe026823e8a571d8c29545298ec614a21c1c765070514be3b1852e8a4f1d8c293452d8ec614b23b7c75f0edd08062de820087e716ec1f940bb809202ea05fc049017d17e62dc85f88253012c094412b809604aa097c04b025d04b6025812c817b012405e40b7809202da05cc0490171042e01d810a824f012c09345d78b6e175a2ecc5b70bb117de2dc85f68beb16e42fa45f38b7217ca2f8c5b90be1087601e821c880700fc2014407807e101a202c03f08090dee3b2837a86fb1d941be437f8eca0dfa1c0c7650701176e2db85da8ee71d7c3b947718ebe1dc23b6c75f0ed91dae3af876a8ed300f43b447558cce1d52593c76320ad27a6026902493b300fc7b947a58f4a003a04ac0950cb126fe21685bb07de1bb24d5c6ed01fa24da4c7c65104fa09ec3768983895e12c401649378ca224da4adcd851b0625662618cc2926f193c487c099203523c619e81cf0681237674988db9e260f6477848c58cfa179242ec7590d0611d43bf8f6d10b911de23b88c387da10aa45cc6d50dba1d22454c09501711f3e37f85b70bae1d2c13187ce912b2a242ac8a94911f1bfc30b874891031c6c34685b90c1a419243cc04f09ed21862de8651043a0a8242dc56d1f3120ee70182ad1dad1ea61ad87a88bab1bfc7c385d4903704743e2475390361d4a419c71b09f21b5c3a648318236144438d84f709f2110c1f7842a903715442a58c0e8ea7305c2ab8c3e8ea31d443688752902f118405a8098902b144c6a24813829a052c3a647cf8e921d2c0ac83608f8b144427b47a986b201f23bcc71d0c460d643a5476980ca007410e463b809601341a245ff8b6a1a0438982270bc9179e3ab863a8b8b150c4b844798dae13743a64469a0060aca208c6f10cc216cc2e242818de21984138c7570ed108e62dc8280810b1c5c3de405f9d6638ec1738f128007021401f87550812000c1a782390dba16e4138805f0f7a17fc32a8d8680bf1b741df83bd20a215fc2b9805f00da40942dc8d43102a1f3c113881284e302ac3e2827084730d3c00186dd0b72021401f8755081208e42f385ff20a21ef423c81bd077908e604286f5069e000c36e85b9007e1d54204838d0472245c48c86610f5224943de83bb11b908e6042838d069e))) (q (q (ReplayFast.packedGroup 6 0x3ac6f080471c0e27642618e049283011c70380451be6331c7058333029a04ac075870113b21cfc37f8de11c0a37ec7ee85ef9bda0b9c2e18940866701146f980471c0e32cc65891bb029a139c2228333025600a48a685ef08590cce025833906660cbc3a585eb137d46ee8dd8deb008a37cc0238e07237a46dc0228df3008e381c6598cb1238600a401380f5047a471403d842ca38705240228df3008e381c6598cb10256049c8e281b503fa380c11e825b04ba37e41e68dfaa37b01148de8df2a377011c7038cb31962470c8e291bb008e381c02291b71be5471627684f30dd9470e0228df32386011c703833303fa46dc11e51c384b609746fc83d91bf547063fc86db020946ee0228df3008e381c8de8cc7237646fe0a58750a37b0ce4197874ca37704ac66380270ea246e612e823ca36f17ac2f787489b5b051c6d64ec185623b022fbc25b04d217da76bc5f91dae17c28dac72f0e721bb28d9d1b10701407e375901ea363195c13d827d0c5546be255851ca35b0edc63e51ab8e1e40328d4c38103920f128d3c027043946963ea87f4a3471c7419f48cf8a3a21bc4678d72a3433c7c3bb48b58b6a22d28cfc1490251467634985872075466e0138fe0a333052c096501f8a5e119480f5197895a13d28cac4270e4a13d22f6c70d0bd9464e2908f68a32319bc1514f5188ae11ca725cf511c963d728c7d06b11a240328c6c56102cd462e1d4900ca313403431a836ca30f1a2c6db518591221f028c1cf3f08060f9c27a4f87a11e11347c351818aca1e228bfc44d211d45f6305874ea2f7104c6b98559119a1edc23951798af612628bbc413118d277e4ef83daa2eb1d843919173859a1bb28b8c5fb05721a628b7c21b0cde0a7a8b6c87d113945ae0ab916981be07c28b3c2d3020e0c2a8b2c5fd0b8d458e36f874ea2c31c741ab8fd4a2bf1bd41c58270a2bb054c28b4ff18cde3fc2817c765205d456e311800300f9456624c84a301aa12228abc0f501ee1cc639d87310dd945561588228a2a70b9c104515182961d1c39f87330be60cbc8a7c12b229b03dc07a86ec8faf105442987d6a29705342738128a2933ff4312514785a20b5c1b0514585b609ec1c051438bc208aa408c5e10456106c4298810a28335b408846af8ba21012351c6af0d46196289fc2ff021544f638385daa277214c3f6513987560e8c1d38b52a26f01ec03a91358d2a0b0a765c451089e01ec03c8ecaa26703842514dd39ba63d7a898c44f1f46145a897c0db094144b603d80770a2d429e03b90a6a25704440058228a2531f44893cd35013944961c38160a2470b0c13382690ea1448613382c2a23f111c21751179bb6445a88ec6950931446e0cd82a0a23301ec03984a0a22f1a542c98498a22b10e48585113888613da888c0e10942410603d82c29f373e6c820910f8cba1bd41c6827090330b3486d44fd8e52049440c84fca21b190c32b829ea21719c4382c7050ee50d0e1278035008604dc3df433b86861b8419d5109a0ce1f02883c0f90dd91f8606a848101751f2e0fc821c80b7016402b805b0412201c3f087cb020a4416002809ca2071bfc2eb510186620c9c3764093812602ea87fc51b21e543f6002809ea1f70c6c0fa822ca1f30f9c6e7860b080943d604090f4a1ef34d43e850b7820a42dc08950f5815e43c43e850f381d2058c08987e70fe543c669a809ea1df022406780b8a0c33dbc7d29060a1db210441f8f7f1ede4182875c6e90dba0d02874c6c50d96439e80690e59f020db2871c45f0afa14ba7cfc983218e13d40908f9ea1c309dc7568393059e0b6c15182a521bf098410e50dd858e0d2417550db8e3a0cf286cc135219a03a43e987e702253dae01f8f6aa1af174c84750d5895a13e2869c54f0aaa30e2080c10106994346364836ca19f03a408850cd810e02ba865cd951a7a17846d04607865604b202ec05d10e6181a864c83d0fd9431e4c184f8a18b1c2c816901d1145430e37086eb09f1430607e802c856b09bc15a4dcf8882373a85fc1f5041142f61948fb8a17709dc1bf50b9820a42de36d87e4a1671a143bf50af84a21efa856c37d06fe1b84326878aa08b198c82250a985920e1c1b750a780e20b0a83fc6fd0e91412e38e904aa0fb03cc094432186920b1c190507b86ae415283cc27707260dea83bc64d070541a61de878aa0971c0482549898d0a2622832c6910e4a109c2f846398c720dca831c38b0699415e342877ca0ab0b347e750518e0a1db2825c3570e99411e16683570611028e06480a2a08b0ff42e7504384360c3a81fc39119a140be167898f19a13e6e1c68f9aa04f40c432c4e738e0e39ca812c98f07013c7637f8f1ca0331c5c3c65017811200b27fec7190bf13fd60a381269fe3086c2eb4fe98e26089c2ff8fe5a0d20c7a7f1c5fb0be53f7e3dd88b69fb342c43e94fd7894e40fa7e5c65705453f0e0a6812c9f73097411f4fa98da21b643c5864d06f53e8e03884a29f330b3c1854ead87263ab27bdc149024d3dde10d8f758cde176a7b9c1791ed13dc613b837a9edb0b3c3764f6784ee33427b2c211053d3d8e0aa807c9e3b1c6478e4f618d221b5c36884270be21cec27a4f4d8c161d2279fc3eb08053c9e38f868f0f113c763058db18be217dc31e8db11e3a3f8278fd00704e13c760fb85d69e330f9c2144edd84e2) (ReplayFast.packedGroup 6 0x185c6f2508184ce4202981c4e902554c068a28fe09047229c411831ea5ff0cbc26e812a822b13440748114a5fb073405e420b8496170c04ac1f50415024e06980bb0126025297dc58309ed4be638c85f0a5ef01340168237024d4bd62f5842a9c73035424181c71c714bce28684f6a1af113486b52f184ae051485852ef8c9a195c24452ed88d643d2975c2ad1f994ba631e864d053d4b9e01f80db00fa007c20245d18ba2423a972c15302ae06a2971c0d501753eb61348faca5c3037c25152df85a200b296ec0db03514b6e24192d981aa126a0c2c62b030a00b284bc149212d4b5e3ca8dba9edb1d947b652d59d5a3f24969c17502e2406a809d0130d354b4615e8698a59f1b5c36f874c88f313dc38d847909e94b362dd85b90dce1b7427a92cb888610aa964ca971516154c551529ba19a03a494d52c791a21df2962c21304014b0e80d89d907ce1bb416d802ca2cb196c8b252c1895a15dc29352bf8db20cfa95ec65d22bd22be13788aea57715fc3c652b982c61fbc3ec52b79b6a48bc376429982960cac093428785320a1a95ac6670bad45061a891411055441e214808f085903ee07d9106a563020495852b3810643fa958c0c3013d4abe04390fea55b146c0b152ab83ea08a286cc087018a04d486c90f30a924a0a954c01b0026054c227807ca54f111403e52a58e661cfc0784fdb9fb6027a8f3c1cd23cd4a8e221848108514a66277929890d31efc4348508a54300a491047378f7e1ff40f2472d8e6e1cb48a6529f889e4a7a153c45324950a7614e8645054d0a1e143865887f3020402b8d3507f2027a94fc15701be498a94ed13b08314a6e7c48110a497055c92551c1a382079294cc44308fa10a294bc44d08054a562268404a527250410e529181020272947c3e70882100a946c44f0a2d4a2e2258516a513020c04f52878e42160492152858a362a62941c135130a044a940c26b00f949fe197927d84ba0d8293dc643091149e60d5907ca4ef06c40f85275810249ce06180aea4e3185c937c6670d7949b68a68128810b1e54042526b888a10a2934c3e509a61052196c0eb039604a2191c32d06461bb2933c7230f194996349878ea22b011c88a52638026006c03e526183f20b7a180c011003201f2179c30105e61bb292ac1c324a9497e235809ea4bb113c06f849aa4b70fa4202525985e60872181c10b05ea0c0c376525789222052047c6910be50236046808f0cb14956271924ca4a7113c0a684e30a2d494615880ac882f0f942f08416a49f071475c524d829a41f2925c03901ae01f2924c47b090a1962923c44f0b52128a922d0f302c6014c3fa87c9013d490e3498790a4830e1c1d1834c9c43160471050838e1e0ea41a490832019442e1cc910aa1570fac2034c19a48230626bbcd7718a13066855853f1831490629c90aaa47f070c83e523d89a2044a91dc0e705ce041291cc14d09c604a291bc07700f61014014810aa46b00ac10e5233806a04e4021843f215d48c609a80e9130a0442917c4eb01ee04a2916c0f31b8d48ae217843100ea009405d5229890e10a27d3c0751f4d083612281f50419489e13582630bad3eb60708faca44b08ec911c0230175488622484029f9b021c056487d90fa22126a4cfcd0475351e6a38d4907b2357a6a3c3d507ae351a90fc0912035487606290d8a42f194490b521b86ae471a90cc04b009a43aa68ecd1d14d60e8452b4d1d874a0ea45244d1b80ce01842514cbf9a3a346c6af82e9197d3e3e33886d51f1d485e15290df0545485665b813f1a19484e172813d0209484609980e50221481636e86e9037206cc1a240a1a40a0284694520f85d242fa906c1430276332a905c0cf011202da904c0c9240f020c04e50df8b6e16f486f4d1d9a3a33041718cb89a3b0b941738d1ca40b09441258d16a40700dc01a8d20a12307d48485201806600dc66251ff85fe471a8fec089017535568fe8d55048e35028fec255049634ba8f0c44523c147ee06187bea3f3032404191f7813a3f6e7ed81e4a38f16dc2de91c6a3eb120421551f38b8634228f8c135022547be023804319c547b636e86e70b7216ec27d84f908fa10aa8f5c5b70b7a099410e51e99b22130c6d151e7890643ba8f2c5b70b761012430c06900e6036c0708860a3c716dc2dc8eaf1c2e35aa8efd1df1a0147862dc85bb09be10b28efc5e11a15089638983a70bfe089c11251dd8bfa36a28edc31b19ad46f601d91bca3971b7437485b90b7a472a8eccd29199e0b9c6b451d78892473a8eac1b3067d474e6b483d91aa9474668d85c31ac5473e06d84a2a39b036c24d51cb84760d024fec6dd0daa11444fe51c98ab22a0a8e3c2630439309e3ba8c05184d35ae6898d6b07b235626cfcd971b3e134467351c384b608ea8dfc26b06c146f6076808b203546ee2db85b91fe301e403b86249c1305dc0b9802c9c0b1a4c2c38c7c9bcb1c1c7f8433380860ccc6f24de183fa0b7a4a0c66f1f1517be0a684e702550cce1998701008a37cc4a0832f1bf60ccc0238e071b5a37848dd8e0913b21bfc39d8e051fba17bc70551bb9b5a37842618e050666011c4ec8e0692830ccc0238e07128227647024941a37637840238e071282139c2618e08a3770ccc6f6c7011b5932ce1f384049283250470480471c0e01146f98cc7196646fc0954cb38666)) (q (ReplayFast.packedGroup 6 0x39ca9dbc54308d14ed616986ec8d9718dc365836ca767117c29553b1874628ca9d7c543275b14e45f550d58a1a1c6c86a53a98bf64ea29d5c71d0e020d5c3a753a9868e1d3a1ffc5c307fd2c065be83a71601458e36b91629d4b0b3c75250a38b46428a9d3c79715cd4e9610190dca74722fc9d0c87f273b0af433d869aa7374cc478253698db21b843a750a388d21e5c37985430a72428c5f5867b057a19749b450a39602428c5d35369a0260e1478a8ba6a027404c138534588ae2242995c687112147060b7905c85db0d241765185809a013c2fc50b98cae0a82855c229101b20343f450a387263c5284ac1792659411e1c98f72a00707dc11d4fdb82f2463278ac17926d93bce0578ee3a12a0792770c08301923f6a714d0b9022135de0738104983f039c09d91c088d31e843cb8469183d352e2da9002983f1e7463744698f3a11a46bb879727362d2c60f8c00986f117c2b1852a87f700a401583fa983f197c58c82bd0cf649049b4883688d31e743cb8d7727364e74600853718a20e5c3808a1d14362c641d18469068e459c60f932b0ace2ada60fc46508c60b4c0168211061111a658c867b072e11a46f2821b0c163f946368b9721464d1a234cb19072e300450e8a1b18d20ff46a590a708d20d5c7f2821704220b0c99e80750786423c78a44698cf609bc5cb846918da1c6460f8c370a1a12b48c6856109f205bc0b98126983f09bc33d846918da0b2c37b85b30cbe1d7425387151de646143488457183d352e3b18d4b077e3b841ab83e91dc5352e6a58e289fcb1c048234ef38b6619ec3ae82cb1fca1c54636882321361c6410f889f268a17ca770c397077e0f0c1ab8567265538a67148ef31dc2041c855939f8e5e0c0a9cec797057a1e7458c539b8f3a2f221b8c3a304de0dc258bc9df162d4e662b381d4a72f05bc2b38528a72b12b437653938ac2465a821c3970e0e3c646f2821b208639cc913844d053a029c7e8539185b200b29c7c6790d2d45b68b68696a0071c4484d45e58566400c2f24fe39fce21fc1598699043e3f8a9c6c5fb1bc94cce1689332a7171a3c38f85f2a71303b40855387948a4c5451853859b5a06829c1c44b08054e0605281a4a66709d4999537f87d64df294bc03d00720a721b3c3672135210642083daa27b44f494b85d6a6fb3c6494b8de4a6f7197c32d8bf8a6f329a41d18a30a6ef00a40c450438e0e410a6bbc7971aed4dd60c882ff05394dce0798298a6e32acc15e8a309ecf0b5483c4f05871e3d9a77ecf05097a3bf29b7c6790d354db6294852b0dd6195c1c04e3f898a38fa9b5caaf14aa089c51853658b6a1c4c11388229aef1e749b28d76a6d321fc34d4d7787261e7450e8a1b1ed235da9b3c71b09f13a0e7868ee107ae3a0a9b2c16d156d0fa61f48406a6c719ec34c53618c164d7e38c85f2842b08540164ef587d2100a714ce291dc213043a28ef48bb34a3c2ec481d903a21029aec15302154d6e12e823aa6b317f46365357909e226a9aac14d02514d4e025804903b54d4652a83a714614d3e3ad84a9114d4d2e0b6934aa363060c2b391b1203e0e0a9a6d06720554d2e16a83b5070546ae1d491aaa693224c44d534784de0b2c1138827863e0acc7f388269ecb09d47b253458bf61a628d9c18323654d0e0758128a6830a0445b8fa51ede1bc43308edd06e21b2431a900ca67f198437885c8a67b159c99d52d18cf64b4299dd3351c124ce6294852b096a4cde232802ca66b12cc2318526a5ff00ac1f792fea66708441005331878a0efc997c16d265b0b3c756532ba6561bac293532b8a56149c36b84b30612084470453298cd64c9e13b829e88d3089c2349318a64b0e24137828120be416a991c38904e222dc7d283a50e1e416c31a8f1ea61b22dc31a930ca6431434256885aa63f111c2145021857a408298ec2d507013c7e78f900ca14b12548524fe58e26089c7f29318a637457c82f9062a63317f42ff531785aa3ab28adc62122b53e7e2c18f9ea04b1d9481253138cba4c4a8a0c13722810c0e0a88302902310e440851518b7245424c7c765131d26fe02789be8f631a143d84ff38e1e3fca4efc38713bd4bc621f92f0a5db030c97652d18cba4b4286cc0e921b14a0e0749282a2f704d40f250e98d0645ea318c63121d14bfe3479316a35719dc8d552e7829a4bfa08ac139022948f622492e6a12f012c84b523b827a48ea20bc43d082d489609c923ca41f091490751f9826a47e2069c0d3244942663359098a1eb030c87a51438496450a8a9c24f22a543e622690f8a607053498152fd89064bf297ac44725e9174622885d08d5f1144357525984c64962196c1470659494e2cf9252a4bb16ac92e50bf848a42fa430c63f10c1485e31f9216a27f054489f481986ae206245ac67f1169181e0a5860691571c2c45548a582662292451c70b114522263908888912f1d7444b433380820cca659c4411965463e06791fc9c0b0eec7024f778896479278cc7071eed19062208f1888ef110c23b44098c8210226d9c1f71b6536762208d9c9fe70ebc8c78ff2a62f1c7c76b5315870e0af44ef52df871a0af42ef910e85a70b4c96f53139e3e46aa4efc3a313be4902988c39d0ee14b5e38b92d6a61f07a40f3807ca61b3e941b6505187324142985d28f0be14c26313862f21cd4c1e39385f8a60b) (q (ReplayFast.packedGroup 6 0x1b1e3b193948d831b3436386c1071252561d2930da612509c9868270a92722dc13850438e0200f401d830c9e5705b47524c11980a304210ac4650429176638f868f278a17642f94dbb8cde410a3ccc7991b7538de71b84c51e555246022909089af043426b548f8d123b5aa46c447085548b63ae922ca9173bfc2e18ea8a7ff096c1614fed8ad611a43c448b1a7fe3fb422288b0a913150c5af548787120e9478f498987622622a42c457286926261378988a9070ea443b5007a00e1df2868c77d0ef618d4868548184de4caa711c7991c4551fe2ab8dcc905f20144174863821a087c43184d88d931b2476e5341874a4d02a3ec6770ef951ee0ae851ca8f34104070849ca8ef196c1c493a3050151962bd9464a8eb1c3c991546588be14ba358c6b10cb1388e34591808ac7158c71147778d06155c3bb5281877215cc3c6506d8ae651a2713c6ff0d161c5c2ea4ba18cba4e72532cba114c92f0e222842c977f1c6c3a745d58cce185c938888f0baa41b43a54bb58cd62efa5d7c45125012e865d09465176a2f0c3ce8baf28ca2ed47138bc2a8e715fc96b54718cd21e6c9884dd78e2e1e4c6eb546f8b0e376aa36c58725ad51ae0b790e2a8d30eec93354678ae64b5aa32c53d1741518e16386fb114d2ebe29b8baea8c305bc7c1518b8e1e462a5e1cbc30a862e82a2fc4511d5d4b7e1a492dea8bb1c5c3c85091848a4242895c7e7101644aaa2dc0810159516609681270e364532a2bc73f09ba1bb2a2acf071c5e130c77f53dd87a23c5a83cd3dd20f1514e43f8836a69b0afc9a643ff887a0ffaa17c70d285d411637b9044a0571c2c81553d78e424f5a86ac56121a94dee32e937aa5cf03dc973525983f24962961c04f2585514657b8b1108262bbaa27c56b1b6d2f9e29c854317cd389e0b785671c4d5136227849aa78b1c7c9e2544b877a1e32a24c47114fd510e03c94428bb336cc2ec513d8cda44f2722c4bd1c89511e2a28526a88b14f4600544380e21272a20c08721e5461e3cc9186a87f03fc0d1543d826642daa1dc16f03a9461e2b59186a16f039485b543984de0db29b7c65f26dd50ce3929432a86f0e1c17546399efe408c31c470783d61c1a8b8c65f0d351a5e33b8696a04f1a34813516f9bca45c48b746398c7214729a2c665268950d62d986630eba1a141378890a0a315446e6486f8ce2414241cc43f216118ce83588d1107221bc25585550efe18cc28e5433884e13faa18c6830aae1dfa713c5290a561b5c713542f8d0615643bf542d8d0a50b2991c2cb075e4c8a147c6430c961af213fc27f051e1962a16c68315dd183e076935c8beb1a242fa45f18b6a44242ff44218c1e1c9434484210be150ae6d681d4915f1a144574a2d944e41945165429881611ca8c8c277232150360a3812a8e0f05bc2b3940c842b1c1c10a5427a6123c7aa11c01b2845509633586bca8371a24a0d53138cee4c4aa11c0630215108e21183f2a84319dc3418c149b633e2c9478db0a69b098c974909890c74d34431541f82de4fe2a0ec14b0255506e333941aa833114424d519582de4652916c26f283146563928427232a48b427f449f893e17b29ddc72727750bc616482f0a1cf0ec4342826f21cd1c161cd8704a837182435e54198d0e115c449532b88b64caaa0bc723282b1e2c3c686930b15504e32682a2a82319ac150540f8dd64e44231852ea81b06949fc918f03b14cde99a93370a4d502e0bb84650a5d502633582a2a05719f481554078aaa2a3aa02c3b123913f7e1648fdf22bd034e12d80d2a8070b54a00c1791d594ffe39484ad024a15e427c52eb818e4baa9c8c2d727214ff61c48aa4a7f705bc9fb53d3818a07927bcc3a51ef14b06960864b27a54326864855aa7f3117c2be852aa7ef15e40b34215a27a08528e0c3bb23814fd61ee902ca7e700f401d830ea7e315ec9215343828e4d0a9f7c4270e4a1a4476b53ed875647229f4c6e10f214c2e344860926163e2a592d3e9164a0e345dc53dd9f563ab2318c7590c614c8e9849322a7a31d747bf93d0a3931a14806475f8e4e1d7a8c4d1c9151d2ba63428ae88c6f19dc32e8f1e8c6318c4367909b20d6232c8c446318c6e18c256bd3dd17760eac56b53eb83b6075c04880ba95d31a0c57453e987120e1c59d4a83954e2a642ab8a82a7cf3cdc79684c31c754f9622384f6a7c71b5c27f53e189f213dc257842aa7bf463c0ea53dd874a0e8c5844c7d8afe31f29edc7210aee1e32820c07520814f662bd8dd6a7af16143c653d5869a2c1a9e9c5771b6d1ef639183bb0f794f4636588a6a79f129c3144c7d877631f29e6c449211d4f2e1dd858518f946b634991ac9c5303940998e28a793161c92153c782ae07c21aac2cd02120d5418553c58d1e17c29b1c2bd26c54f0e225908ea27b00fc01e85da842b085489e53c183be067a9dfc44d23054ef61dc8dbe88d31e8423453b7859a4ee29d3c151021534b63948d2c9f5705b41e2446988d21e5c9db8bfe8c530e243ab83a105961c543148fab04e146c632786eca1470ed48d84ae78e361c04167898f1d4911a6234879721464edc1d18ae688d311a432e90a307121bcc13888bf10fe4edc9de93a70c660af434d53bda76e11a437990a30f2e4ef41378ae6a77b0e2432e8271116e3e9436588bf0eae224433d8ae6a7771a442f853b9872e) (ReplayFast.packedGroup 6 0xd6c3a1915a91830e4c32887b30c7e486c15247b391821eca697c6510c7e0a8268cc6e70ca21ba431f85bd0b760a840ce80a5032a4302623c0a5054923062dc85bd1182470c46090eb24321b74323864f0ca21ba431f833d036a311c1e1820725a9311e87581b5031e4c5c1e148c19182311c626c63f0ca20a7a623c8c122352f1e12f823a956301cc03b81f0932b055c3a648c1942e21843d985ab178d218636e86d50e9e1ad43a647b3942e167443086dd0daa1ecc3a586bb23a5218668887b38d721ad46b5459d942e1b7432786e70b721b542fd91d5132a1d3c3a585010f42311c35d8d191562218462c8bc71a0a340c1e9828111821ecc2ce944718992f1e01e844f24321b7437480df02ae01f412c94d10679218650b86d50bf61b743a7874b0f422ac401e9219178e113c36e86e90b6e16f410e8fdd10c201dc19e834129ba535c8ef4ab18dba17ec36a874f089e285c3a586bb0dd216dca718fdd0682537436e86e906820cf40ef803d243216e458b8d2f052a351ca668ab0a9c71b742fd86d5142e1d2c35d86e929c6539e1cb830a9a5f53941ec8d4f0bc234baa72cd310bc23592a71c1df060a2c5aa70c03d0ca218fc151821701b601f268ccd190dba17ec4ca86d5142e1d2c35d86510c7e0a7c88dc6510c7e446a68cca170dba1b542fd89950e961aec623874f1eee474467f83d91a32170c6a654dd8b7216ec273842ca997345c2e18d38a01716e42de91c2988f47544ca92190b6e285c36e86d50bf61d2c3d089ff98aa16dc4ff8c46932b18fca65921b23aa5374328900b132a00e4150500b8ca218fc1408385053d2656a658357243622dc7d294e10c7e19444a789272482402c4ca54e1a9c20d5c43087a8a9c317ec31f8a170c8e532c35e87a123aa019ca6fd1bb1a2953762fd863f142e191ca6586bd23aa16dc3d0853f18a9536e22491e4978316dc50089ff0c8e193c374863f07124b545e054cb85720d1c8ea8a170c7e0d5ca6a94cb29b31aec00154d58dba1ba42db894f140218ec1c6839f0bbf177c14054cb942e1aec8f954c9a5a60e028f9c9fd01c21ea28eac5fb1b27285c36e86470c7e1b5450e8a1b29961af43bc874b13fa03846c950eb8b7216f48e190ea978f0e5c5e34cffa3e633fa5e3d3ab06ae1b5436e86e90b7216f4185830902a64754130828d178e0b0411d80eb00fa0cf4287832d29924d0a8eac6e90daa0c2c58b91d522ce534e0cb818b126d5346a6b8340a99b047c0e58936a997285c3d08a1b143a46ec60c5359a6b231a2623c5352376311a68ad4cb0a6a3452a65cc410a822faa626cc590a6a31328ddc5bd0b76533250bc5b70b7246eca2f8a16a3c718fc36a876a942f46ec50b86dd0daa532c8f184690e91478e3a291e31b51532e1ac86dd0dd21b8c2db85b90daa318c2348da91172144c28689bf1b3617844f48d42942f534c50b54c1997a130c6a651dd8c7e1b540cd8772942f46ec2db85b928be285c2db85b9298231548ee8c58a98346ec6d488b90b6e478c7c7853f18d1478e90d8d2b0b863ddc6c851bb8dba1ba436a94cb23765344a62874d2982114c19e834129aa478ca6bc1b503e1535636e86d50e9a114c2d591e2a9a73e3c3d154d18b6e16e4a67c07500e61892a46c5b90b765232a66ce09164d47560ab80d10dba1ba40f881b923a9532e36e86d51f1e1d2c3a785a90f4553260e08936a98f06741504d498e961d3c28687a29a8f1ba436e833d06ea18cc1e14bc78ca218fc2dc85bd1a912c5e6a38d071a0a0f4c6814a17942a2c5c5e38a171693191c32786e90c7e4b5258bc6dd0dd21b5458b94c5169253043a6833d0682114c8f181b5156953167c794be9a9335248754b498dba1b543a54b17a98a0d5c5a4834705722c5aa62d4c32436285c50a86e70ca21ba431f85bd0b760a840ca80a5033a00b407e811f1569530e1ab86510c7e471c14f521f81e6487aa60c6dd0b6e16e436a825f0e9a114c31254bf88d21e8aa5ec691084e4c1aa5dc44f094141fe286907ea7e7191432686bca05f1c049f9902ea97315ac3c65089889e4222815d059203a40aa9f5c56d27d603540ed54b787560af477c54b582da52c2a59c66f0c16440a9f5c56d25e6076c24093eaa9630ed416a8277070552be17e8360a95b1884311807ca4f718f493d54ab80ce018c28b49818a7e260238fc68f0e3e461299cd33502fa4ce2a54c60d25f1529e22285ef09ce00a421454a58e1e0ea410254a3976e15045d145d98dfe182c2ec54a182de3512953c179186d399626684d11cc93bce0408ef29feb04e4879488b87ae0f44794488581d63fd2414c04f254d1ed634382cb07421c54113949b110a222c7bf87b510521154802d0051ffd370e0bc8dc2a32b12b48ca4ffb829648fa411c2c70df618e61a488228c6b1a047fd45e78d0a179a319c33d03820d021b9c555095618cc31c8373119218d43bf48aba05a4074455549f888610b2a4ec5fb1169526e38886cca76b1c043b1864f08ca4ed28d8c763236214baa4cc4a70e1a18c2872c6df0a421e2210ac4b3096a190c10a45f98b721c94213869128661bb42fc8125229a378235fc3a31df1179e2f386bf0d86439235fd00d0d7e179aa4bd07504754e5632e8270a63f17e42f983ed263d3fee1d68455044e040c159427b85b609ec1c146cd8cfe3fea045c08b0059))))) (q (q (q (ReplayFast.packedGroup 6 0xa0445f90b5267e171c1018b650b3a16dc5c6817f0dd21b548ec8d7d16412d962ce819d192611ac5b24bc98b3a0e6c4b5896d1af62f061c48a1716a52df629a91bb16f92d2e2dc85bd04b608f2594cbc11a092826821894c924f00ec2de85bb012203b4016439b87360e4c493439b87361674493817f077e35841a483971581253e2dc85bd04be08f2493c9271ade253c2ce83be929f249c0bf8d5f129e16745048349129a285a504c6e90ca20e046af894f0b721b548218309061605ec7da8a08929f012c0268cd2924f05fc2db89271652006c0318769129e042c65f4b29924e3e3c5948a1b16960e1c50b8bc896530e345944c638cea1a625a2ccdb19d2178467149278736249c374839b0ca22d141c08c6307122b6a631cf8f07362c625a2c6d50c7e2d143b98b189783476c6804b4582fe1ba4821838925a62b6a504c88519a50e6e2ce85b90b7a090450483bf1a6e089c634839b1ade0e247c78c6c873716e42de859d048228241df8d37044e05fc6b08349168a2f041cd8c6c978316e42ce85bd048228241df8d370b6e089c631932518d128263748ead0b7216f42ce824102fe28246988d37078a0dd40d78d3307aa3402504c59d0b722f041138a0925a5334e66f831b1a6531a6532822715b530ce3898681075a4d1a505c56d1109280603c807b06c127fe31f87048c0b342c187cd010bc23442112ccd31b5105fe0bf91e5089205fe187817f05f6471a0bfc30f02fe08942ce86470b6e18fc3028a011416223413386bd0f361e844ff8c689417282c3a28c331a4b12f42628cca986733145a1c4c11b15278e21e843f1b15181650585b913c6167463394cb061e34ac4468b431612178421c817f0d2a1b74373874508d2349462c8d8b0a0630cc30284fb05c2052c1b0488d82a252ba302c59d18ce532c11280a10e8a1814692888d1a42200485f4d2b93c6167463394cb16862c242f085b9044a18fc0bf864704ce1af42348c590f3614fc6364c678b7216f48dc4b4382fe282c3d08a0b0dce319c3278c190a4e110c2dc85bb085a15d42154b099b12170c6914a0b861e089431f817f0c8e1af414580e104ce167436e8ecb0b6e22e40ac8b0f21190c3e11286dd0daa282c3a4830f23fe05fc328863f0d760a7a187c17f0f36282c4f186e90b6e1b54695830f16122d0c6928d21198a0ba45a58b29929a0e245944d258b8634925a1cc69071a2d0a692cd25098632e2695c17f0d7634aa6a3cc89191e130c6394d2b941616748e38b0915f20f24998895a94171d140ac89e302fe08942ce86dd0c8e18fc2dc85bd0b761b5435e876d1d96099c070823d24c60c04001802d1052282c669cd430bc2366a4f1c2251b521d141128d8f0b3a36846a38d2b00f235e46a3859d1a5601e41b08067044a36846c789e305fe334a4f1c59d06c21944374863f1f7e278c1524d478ca218fc1318267053e08946d08d8f0ca218fc133826305420894261819d199d34ae1128d8f1b4205fc2ce8d2b1a8e35e6a578cd29a8f08946bc4d2b8b7216742de823d044a35046a38d2b1af305446694d2b9a560d826a3c59d0b722f02695c63f0ca2081c03e82c129c20a7a633c79b02fd2f064b68a0b044e249a0bfc17f238e0bfc1128bc11b1e333c88d8da8978305fc7c791c705f600f42dc8c67297e34ac6bf8389178217f45058a1714c934ae2db85b926b1319e2db8f8f1a56319c1fe8bfe9a5752fc6c84cd38986333a0bfd4c502fd2c3e6d48d910b8634aa0bfc17f0b7216742de8267047a08942db8da91b2234ac6a185c318c62e341138b0e998333fc688417f844a16dc6d48d911a5635642e18c67057a2c3a0bdc17b02fe406a112c5b70b720894a2f4b718ca218fc1524b099af235c42618cc095f353046a84a178ca21ba4a6449d18ca21ba48d483be918307241c042258b6e16ec3108743044a101413584970b7216742de823d0e8e123ca4688c11fa2334a460c59d0b72012c4b68a0b124e47b411389d11a7a336c2688d3a8f67167432886e90b7a16ec4928ad1124e0e8456d9015070508965b88225124e2c2449287b30e861d1c2ce83c51182285c57c4b718f661d0c3a3859d170a25b44b583c51182285c5b842258f661d0c3a385b90b3a16f4135823d0bf60efc1e282251a86089c5058a09118230cc50bc5031b4523063a385b70b7211448f68eaf0296073ca568493259908962ce86510b723cac11247b38f6623043a1859d0ca240fc89c8d8691831ecc3a1859d0ca22b4481f8adb0742361a3d9c59d04d60d840a887470e8616ec2db929519a5089659e8c59161208945c2459d9f1e1672051cd35014516762ce8a1d11821ecc50b863f1b26036c6a34d939b26167646087b3142e1674860806700721254a6f50c186ae0d640a880db24c6042a4f1c039014a041c80d459d8b3a23043d985b706b20d6c91e459d91821ecc2ce8a170c8e18fc4f18ccf1b1e430414886bd22371d142618da0a183230401c87b30b3a35ec1c6838906ae2ca6323864f0dd218fc594894f25a9278e86087b3118200e450b864f0dce18840ca80a70a5a1ea44f185371365430688d94c30f65334e8f48cd291831ecc460921b06ae0d1c328863f05420ae48608bc91632277c5a5511b8d72285a860c7b306ae18fc328921b142e0a8415c834729aa1aec31f800323e5345668a8c5e9a8f) (ReplayFast.packedGroup 6 0x26e0098cc50b7216f42dd8ce10f6633dc04d807900ee05440a78153085a358c8e58d091b16362411e84d11a720c6c2cd8b6a8f672c840098cc500761b7437480ed124e05ac0e4901b194e360c026863b1a721ecc18e890281372e5c0098cc50c7e1b5404d8bc1833227a204dc15d1642004c66286510dd2342404d819d1ae20e045e08bc8988f012480b4bc9988e0c4c09a8b21002633142dc88b31b122f240f292830ff613446c583d51ac647fc63387472406028488a8d8e988f48c45e4c59b07aa362c6c887451ac52f060098cc5007616e406680c51a9a329c459804903a2120c6c48fad1b06034c6c783651a721784532409b813634225c8cd6306362e4469c409b991204d40748b21241247e43e3859b0fce362c6c88111089e0c4c96d87450136358a5cbc16f164d2d9635d9132968703ac80d4b219f1e193c3738527183127a63b98c189357165c8bd49278092249a3e4c4cb099a1da66c4809d8b7216eca4f408b9a6a481a02dc5bd0b7600e4045401393d203fc37486d529ce27a46b180131a122d9402d8cf701ce27a46b1813d013a04143ef880501fe0c2c69085b90b7a470c85f8d38802727a46b1813d0b7216f43b48013238634e23b4c05b19ee039c4f48d63027a027408287df0f9235343b48ac319111da66a689e91ac6066c1e98d70813b016c67b89e91ac62e1409e80ff00661b7437386e90dc616dc2dc85bd0b761b5417382e51a4235c401e830b043a47ac3b48fdd052a353403d8d8f1a7232240658045240e1f1c8589115164236248fa89aa80b727a407f86e90daa027402d830d1686485a02dc05b1a1202744f480ff0ca218fc1858b95831e0a8a5a1c05b1685027602d818d1a11016e4f48d63027a03fc02d80cd019203146a68c89194e0c2c01c8195009238e490f8cbf1b1a338404e90b680b727a46b1813d006616e42de83d507b235c46a6828b032a470c6908c891a720b9c0fa805b29212e162db85b90486095c1298d8f1a9a1ae4228862496fb16bc6c84b498b5e1d225a1c18f1a1127a64f48b429587032c90349e98e8a36424f1c25d13d1243e26588a4905f10cc36e86e90dc616e436a8d8b086e47b45be482b8186516a1cdc1b303e1027626585b90b76133c2698d8b17863622009c09d07360c4c18d8317179233846c18013003620ac5a483bc905706d40d98d830f66329a1cdc39b1a4207d41248ac306a220bc104439b84c2364406e81318d760b0a04ecd91105602740988141028a04dc6848d8b19c216b402580eb073606cc838409d921e2e144f18249008a2e541468c8900621ee43d68d35101208a4003809c972b0114690920303ea3a825c2c9e3105600ec12480450c9e1944189831b062e33846c1804b01d6221480d8bc90396070404c8d09194e33dc1468141172e3f349018fd893c709242db85b9086636445c28ce106362e545c28ce100b2015c2198d8f13c610e407086bb0b523624250846f0902329c058912b0fa52e5e06280c9194e32240e58089018202da415c347061620ac18d8ce1198a3484173813d240201144878d9121222e162db85b908662c845ca8d8e964310cc4f1843929ba3622185c6e90daa0a2c18590de9057331409e82491a4207d41738229101220ac1a84ac385c2437c69082e7172d243e124890f1a4207d45618d4d170a2f046848809164208a46708349179203ac0798cc519ee48ec3ef8805217d2f26189831b062e33846c18149036a049a5e0cb851a121ffc4878d2103ea42fc8a98b9785c633140cc8d70970b0f540648d7105223222487c90f1a9a2b0e06680cb07a63424644819b1ae1243e1a386e90daa0a2c14690df1ae2322418583d5078e030c6848d911b06329c0a785af037241c204dc7dd02822b0c5c88d390136331408282e105ce348486f8b6481372d9401881410192329c020803b1016026c3278651079e0f546c18d71051634840fa8b8519c2012c0e080eb121d2e5613486b70c492e466338b4b1ac62d961ec8d4c9587329c061808101362b0c5b281c91b1a44a404085b90b7649cc2378471259636225c2c7e70dba1ba437185b90daa092418d822d2162045c21984cb081e2df64df8d8896cb038c67b80e701d23314670803b16a7012c49b4b2184920c6c1144ac3994e360c3d980e30b7216f41208d3915863384074831d19ee240c4808a169587329c6c187b301c6026c0258ac319ee24dc073803b19892b0e0258d830dba191c0e1879102f62b0c1d489009587038c50bc16b203525b61d48ac28f6716e42de82b1048234e22e3c0c5019a328a2cec6510c7e311a1cdc03b29a505fe66e80eb197905ee0bd817f074e05fc1cf87b3146505ee2ce8ad10b3a25ac4b6817f073e19443749139070605ec52b417f8b8e05fc2ce839b12d625b431f86d5070a1db45e08b968b8f05fc6bf817f0b3a361c1c983be82ff16742dc839b172216dc5c6817f0bf6171c1c28f8f172e198414088bf10fe285c15c86b718c62e5250bc6510c7e16742db839b171a3e3c5cb817f0bf6171c1c28281117e42d499f82030542193c37381950a5a4eba2e3c59d073625ac4b6863f0daa1dcc5cb8a1716a60e241df8d6e82ff16741cd85b9172216dc5c6817f0bfa2e543cd8b970f422e142ce896b12da2df20bfc59d073605fc7c78b9682ff16741cd85b7171a19843788bc9070a)) (q (ReplayFast.packedGroup 6 0x178442889f7101e420487d8ca4852301345a5908121d5082602980570b8d016e009817f16a603140008caf051a327c2e180c1013a110c05b847d009e004c02d94dd097a32aa02dc03903be1b7437385b7193213e484090eb194a2d2c650831b14a607540b4805a800300040afc481016d00060bf8001032a004c02491bd0dce38e404d815d20162d4c2db828d018a014c36e85b909fe057c69b8cb5199a32e465d8cc90b8617842698c3082bf33a46948cfd199e35ec6cc84d305d242da044c01307ea2c242f094ca800302240608001017502de2dc85bb2595000610480490072022480d80e302fe402c5a9828d00a2014c02a8013006e120405b8d9919d2350469483e5168607d4667815f020a1f643ef87a5100a00020afcccf051a34a417482911af502de0bf828d0112082423784830902030405b900b00261b7432386510dd216e46788cef19aa33e420b81f5188617844288791070633d4532880f02f60ec48a140b782fe0a345a98089009200e480d80e3041211bc2418481177a1ba436a86dd0dce46c480580c1159a310c0af80b69887072c05b4acd802616dc2dc8cd9168a170c28d8c4282bf05fc1468b530112012401c901b01c60824237848309022ef437486d50dba1b9c8d8900b03be014c32386510f22075c1c1817b1686047c0af8cc91a76348c56688050fbe041417482911ae92b36105801282bf012401c80892036038c0bf900b0b6e0a34028805300ae004c1fa83e502be32eca658d43159a1f644258415099a434c2d48d3c959b402c1468d17009200e4044901b01c6041417482911a65057e00983e50b72178420b8a65109a057c68f83b1075e2b320afc013006e16dc2dc81f50b861e9c0af8c42977b1ba436a86dd0dce46c40bf900b00a2004c01b86510b6e16e469f8d2719f6339c6cb8da703ea0f942e185e1082e2aa4621884d03961e9c1c1815f17792d4e2288b52841305fc04480490072406c37386e9021a03f40ce828d01c6402c02980570182004c05d846f090612041048d3f1a760f9426985c78b8e044a104c6e70dd2043407e80e302fe014c060820923e204441a8831b2552099c6b384d31ac908260bf805700aa1fac3f287e9100e1fc44238cf31a72365c6918d750a3607d40b28387041134e6086801307ca105420b84d306a2369c2278b5299e7004c67d926919f1338e1f28414997b42ac08845c78fd2211c20a417f819a171c671817f009200e4044901b01c6014c00984c5197a46f46798d3908de120c2408d531a9e165c28d84d32192044a69ccce30b8e03048fe417f809200e4044901b02fe34de262801299fb33f46578e391b4d34c621c87be9a57355414680a09a433e249084d0999be20bc8f74d018b6e16e46804d05800e08a2680c8610c4933de63d91ff19052d0e0258b428027536c0094ce3819a03246404ce1828604d46724cdf808e011469d4cdd9dc63f32669c2e11b5933161358fd0994f1b9c37481b3035a03f2644c1eb1519319e1d7817a984f285c0f84c0388de15445414a1782d2285a5d4c1b505312e1636e86d50e9d2df628d84d321e52d4e2db85b90d72385a417c32f18cd20b633086f10b811f261d8817a8ed3300c61343519b3e0d4426684cf19c50d466ca84d319c908f60a492788137012c079805a8027004c04d85a91b21004e04d85931b162df4684814319ba33dc0098ce1105e03a411e81130fda21ac2844013802633141a8809b0076012c075901b0112329c6698b7d1a12031466e8cf70136164c6c5814303ca1fdc84590cd08de363496684710ed10d4666e8b7d1a12004c662803b191203246808ce101d62d4c0098cc516fa33740d286e71a1232240648d0119c236b417e8d63170a193c31f8cf70a5a1c143288ea518da0b84075809b0b26362c0a181e50ff620b401d80492036337c6c6881703961f2428d92cd1b060d445d483ad15e1340666e8cf716fa34246c5809b0b2608f49414cdf839a31b266ecd8b16fa34240a1809b0b26004c66289270322329c64480c5010247da669c5a31b2131b66368cbf8a6e150c5504c6d94f614e45384b7d96fa026a11ec4cb09a21da204dc013198a32fc0758147013608f446b803b237631b265fc09b047a318e36e86e709f62e5e22191ec9643032494148d78dba1b9c3d9c04b009e13ea11ec09b09962c842dc91e109c636248f78ce1047a01240268ca71a722e5c6848135018a318c6c784390bc2092c46b88f50f5a1ecc6b68cf718d303a40894c638e8236425cbc013198a193c3738b91831614b45e0423d847a30640098cc501362c842718ce1047a2f046848c6318d22e5c5c84bc18c7e1b545e04c6d8c7e042c3828c1898c7026c59084e319c208f431f86d518c627a2634c63f01362c842718ce10daa0c4c6318773047a3062631c09b0996004c6628199032606746848cf7191204d406480e90106044491890f30fca14cc8784bc98a62312a5cbc63f0daa1d143b5409b8136004c6628b6b82a64a3204dc013198a026c9a18ce10076362c5b591bb164e013c0c58d891a1213442cd8a8e96d7004c662863f0daa2dac5e08d0896d7004c662809b268633846c58b210b72166c54784d11166362211ec013198a00ec8dd409b9642004c662803b0c9e194404d804b028e03ac0db923f039e073480d8d091b0602640ce83cb1ae1) (ReplayFast.packedGroup 6 0x299459f838b18c10a4600781310002065c374819d0c7e1b543b986dd0b6e16e468180c7193a00e40af81071a1631348ff8fdd23d60d04594830f29122e3a098c00f0002004c098818d02ff131465b41318262000469b8cb682631b9c098800f0c9e477429685ab183104c669280128113306402dc1eb18d900e601c85bd0b76311a028c3f515f1003e00780cb00b602240288d508113022402d80c116a622e4133813081132d4c5c2805b80b6003c06580c30182113c0bf80891946057c0ab86dd0dce07c40dd83828113003c06180c100b605fc044815f16a632bc227804f013a16e42dd842b23c232b464c829121d632945a58ca106360c2c265815700a6309c9598c9a8617004c2db803d0616257a148c4cb02ae014c06080130c8e16dc13390811fa207c401e8c971f0a327c85b85c305c2424c4ea83610a964f2c0bd4089861a0224805826716a6113c16186bb05220cb2044c30d16a643ac5a58b4501120ffc196ccaf19521784650408996961ba42db803d20860cb404494e5127e0d244af432d8dd2410c01d803d1a8247646b4831b12510c365a9844f0dd216dc2dc900b061a43ac19683ff007a00ec4fa904312c2250c8ec801307ea170ca6591d1063633621ffc04916a6113c36e86d516821d2c0ab844f0dba1b9c35d911909060e0e27f8516865b43ac00985b70b7232646578ca1194a0c6c4b18b8712c2170c5a08261193d0c36133844f05861aec1488cb08617170c64f429182ae07c4133863f00924814840836113fe000a0bfc44f00b6003c06580c30002030464e8d0302fe120c25086bb1a2505fe0af800116a6402c3028d111a16012466b844f0182004c1fa86dd0dce16dc2dc8d0f09fe134c61889c719fe4204130830b02a6422202dc00f0196030c00080130b72016c0bf85ab013a167c66b8d031a16343c5a9900b09a611ac3028bd882ff1b7437385ab0b3e32740af84fe80b71b74373805b09f613e42b480b680b7003c06580010026027425e80130b7234346a885a516a6402c1a890cb08d62f62028c4bd0025003e0008c79001e323402885ab00b501460078c8d00a2478402dcb9701390146028800f191a030436e86e70b7216ec04e84f900b61114215817f18e2031c6408c950d76491a0bfc04f000231e436e86470ca21ba42de85bb037206b465380b5190e0e0c3c8802d0caa05ea02dc00118f21b7437386e90daa062c8d88bc080a3000463c864f0dce2e4400983f5001e32340288c9123c2351a028c00f191a000463c80c10dba1b9c2a28051278e13e2028c01307ea1b7437486e30b721b544df84451a8d003e0078d3718e5003e63a800118f2053c00784cb09a613446488c8f0b424a32007c00118f200ec00983e518ea014c02b800f18e2031c6408b531926062c63b80e902261f943f487ed1092211c43584190bc231fc0268b4b04b624dc875929f068e323c67b85090a7a0ffa007c00118f2004c1f28c75124e31dc074820908de004c92e84bd191d000602b8013019203140bf800118e22d4c8058c9318fe057c64683e50bc2003c63a829118ee03a4028805b083244ec8f8405b82be323426584d309a23244647859f16d5014600080c9001e31d402b80c518e205fc8058c7f16a6324c0af8c8d0bc2014400983e50092030437485b90daa31cc02d84d1191e113c840830b19060c348758c7b05ce0c6c58f42918026057c64683e5124e38e46398c9109a6016e94e88a4801f0324000817f16a6324c0628c71201631fc0af8c8d0bc20144024921f001d014600985b70b7200f402d89f4801f0004064817f018a31c48058c7f16a6324c0af8c8d0bc2012400986dd0dce194437485b70b7231dc007803b028e0144642838114ca0d9464381cb065a4bf427a908904c22aa402dc5c318f5014600080c902fe0314638900b18fe2d4c649815f191a178400985b70b720a2c63d85c300a2072c55440518dba191c32886e90b6e16e4643838314ca2aa40e687910f922c2a007c0c9000231dc0bf80c518e2402c63f8b531926057c64685e10092030400986dd0c8e194437485b70b724f041458c7b0b86003c4fa8c432036321c1c18a651552073408f879118ce2e1a007c001019205fc0628c71201631fc63d81f500262d4c64985c318e6039c0af8c8d0bc20f940288057006e16dc2dc807f001e1eac55488530fea073420b841902c6154c6484001818a000402d817f16a603045c28267026232c202dc0c50002016c654801302fe2d4c65785b7051a327c2e18039018216e422784c319320a4465085e113ee42048758ca506362e1a261c44f0986004c062800100b632a41f2817f16a632bc2db828d193e170c01c805701821b742dc804b029a01f412d8ca10bc2306c2e391cd093a494c3cc8851195a05ec2ac84188b8f015c02a88730c05130e062800100b605fc1468c9f0072191c32784890986494c01c800102fe0a340628c9f00b6130c2378ca900262d4c65785c7105e328420b884d1002082a2e3c17f16a62e12261c46f018a32a4009817f16a632bc2e186dd0dce16dc2dc85bd1932130c2278cab09f6134461885e123863282261c0c51932004c0bf8b53195e170c06085b70b72171c65591ed09a230c44e285e119422d2c12d84c321d601f40a88c968b8f031464c80130b8605fc02a80c10b6e16e41488ca1082e))) (q (q (ReplayFast.packedGroup 6 0xba48bc46f18062a0c2a48aa29227000c5d7490b89a64a0a484c0c519b9241e3ea8847015e002420a4905849a0aac95548ff84ba054417a836091f7098c17f91a7227d239e24080b891c3112c399840307d60c0a443c1530896145c39992a5060612bc201487d82ae168428b8733254a136c18148518e3a1d3a2f1c5e3110e11ca417c0030dbe1d24967826b1ec51f8e2ac8a8c8f331cbc39c80fa8bbf113c5b245c7a67e21f445a44c389863a641e68e8689870f649ee43f786560c443809458854b07049b940ab806a42ba037c139022501ae001806a80db000c070806b9f5a42043a540698cce185c881403f8562455400380b2807b000c02590848077139c2f78029085900560a684e70bde529c240812d01e611f40ec40118c7a19341524003800620bc034806d058600ec0084003800600440358069007e01b40378f19211a005415c803b872e4a5a00ac003124a00ec4c983a3002a0e2400882e1007a177c261403d802a00ec0018993124a4c944b5403b8fc6004200bc797250100562e380031436004401f8f19002a20bc50740158b8e248415e869500d201b416185c7002202ac0018a1b0e2e27ec32d8695002a01b403787990c4a1a3c76b85fb0b8e004405589671242000c50d801726c622747bf803b0e8651bc47d403b8b8e2484008803b007a0c1c1fb9042802f171c0018a1b0e2e1a54034801700de10a47f684a08f33171c4b3806d002a3f84490800314364e2c50285fd044e3b12300ce0b1e920ac476f401180d201bc300849d10a2000c3008a15002201a403682c3000624942e38a1b221e22dc7d292410f32264a428c60100d201bc31a84a290871c5c81d46358e2e1e5c70d401191fe2384001894d00223814494806d002a3f843498601128a0af42e389490e2e4674496838928ee18d449f9361128500462e3894910a224d4008806901762384300894511fe0af403682c30006253400b806f0ae6210c6fc8f271e1211c42158f029087000c23446018b8e000c42186011435210e001882f0a8626c2417c5c70c031e54300463584de18d22e3c06900da0e7494b832d0585081e3ce8f8c800701a40368003058620bc10343998dfa1e743b7434f8cb60eac3429021202240b2103c5c7000601a401e806d040e0b0c1cc8ea8840f0d3c0018a0f057a081a2e3c34f0006283c10382bd07320d3c0018a0f040e01a401d803d007e01b416183ab1c5e239c4a482e905ce0f6c2e3884313f621fc32d948b0d31239e034806d00060b0c103834f141e52dc3ba80ab0fc60efa1ccc34f0006283c103877500d201b416187a3057a0e6401f803b1c5616a425e8e2c87330d3c0018a0f040e0af43ba87a300d201b416185a909820e623e4cda503c90e6601f84c51df50dae16490e68007000c19692970cd65362196c6690dfa0e62001c2070d0a0d3c1c2839d0cd6000c3d089ef07560cb41378ff312ce02ac4a482c9069a439c835870d0e1623444e68a050efa22042a889ba865b0d3c1b54207869e2484103832d121219a438083998f361db2196c207069e2484034806d07321f22103c34f124223fc473891d0cd20cb41c2820704ee0e1c482432d91ce24741a78921065a245c01f89090f363cb41fe890692130d3c1ce892091cf01a4036869505860d3c490882f873a4a5a2e2c38b0bcd0d3e48483ab0a8617141a7869512aa1bcc41793128b8b17142a194b511cd17162e289098a86241a2e2c34f0cba1714480c3890bcf0ec42f348738b26128a417c38500d201b43e4c2c3252d195634494a88c0319ac00145e784de179a1a7c82f0f921bcc1a7890107561a1403680151fc200fc3aa823912be2584330870b105a521c1c6860112a10d3e1a780ab10e622dc7d28f6f0de61d9c32a902d124e241447f89190712434416494990cd6242c00188810f4224242a88912924f3dbc32a902d0ece1a149f6877d0e1a249c137838920c1249e4c38979110225d4335855100061e844bf4873807e1d543b3866b00061e84428838d050214fc4f248518a7e24ea1a7c66b069d21361d89062905f150c4d347c98f921bcc034806d05861e443cc898a8f931f24379806d002a0c4c7f08239123200fc3aa89170cc20ea43c885c1120a0e1413b866b040d1f26379803f206a23243d785430f921d544998701007600f44d08791050225c41c28f948f9340d446588250d0a0ecc036801506263f84387882f0cc21f24424c227294920be3798801871a3c7a3e4c03f0eaa08e44fa479987264a5a2f8c2c70be1177e1a385de8f231c3c1c493228d3319dc34c45c7807a00fc2e34703843e08e2302c7190c1a1d22301c6770cba46822f8c5b32139171e37f8f74898725341668a08882f104c7f743ff8102030c894945a87071ca438082cd0d8d0cb6381913c861f1e7483f430d91da1564475430b81aa110c240849c85b300c402091fa85230b6407e41318e46386a007c7130be100060008013001e04c466b8197098a32d20afc539165904c6000800f0262065c148819119da057c64e808706160004029809d016e11f426590ff1a1d0c2e0078131032e00040ce8d13032233b4148815f193a021c373864f0a5a18fc36a877300a6342c5be8d0f0b4630620afc5b7051a004c1fa819716a6330437481910ca206741c08d070c7e1b543b985b9201600e40af8605020e) (ReplayFast.packedGroup 6 0xbbe28689cb0a02268c1a78855075a0bbc4dc434f894e00dc019887510be400422384c913f21bec1778947137252746f240179346005c31a8a1909b227e41a7848f14190d3e1a7891e89b313644e586ff0ad21c6c33785cb0426176c9df91028b9723646018c8089b318d450c8759006e129c17788cd1196232485a9067103e123c506844713f213642fd8c830b96251c37d8d4b058a0b244c689a90a6e50044ee45cb86ae4eda26cc6ff094e18d450c870b0eb216d463f89dd0b9600d49d58851128e0d1c37d8951254e2632223c6f722c90bbe31a8a1905de259446c90590aaa40b447c89dd074a30244c642ef8c6a28641d4902c802f268c4dc8447002e17344e584d912ca1bbc4fc85fd141a1e843668821119a0bbc3bb894714321c0442746cd8e221b32377c6ff0dde1ddc50c8469109f1c5c3a44777875250ba377c711119a1b3683386cd044e247a177c03500660d2416386fb05dd13664dc89a3002e17344e584130e22111c2da80350e3a4eac4a386ef0dfe1d243a78797068e28643ac8d730ab2232c464902b103e41bc10f84a70df613644538951021a0b144c68345076a23e2377c8d913f217f450687a10ea20d6c1ac8b968b9b111c38d85cd141a1e8444787510e1227e41a386d70dde1c044a3877712ca216c47c4777806a00cc16382ef104242d482289a88b9b111c4d189b90bfa27e437f87090f2e28643858777119a215c1d6c3ad1351172e4b294631bca251a1d6c031006e115c32f846c802f111c4dc89a3006a00dc2e68a0d002e27e432d85cb10f63dbc42788b51396323c4b283ad14321c2c3bb4017934626e422385cd141a1bfc4ff879714321c2c64289cb0eee233483388a30816321c00b8964990f23e42b6812525e51dde8d5877712ca277499088f893ff173450687090e92272c38b871d116a28644b29001119646aa2e6c8d90f4217344fc86ff188e223c3848a190e3a272c4b288b5075227fa2e6c7a10b9a21ec42788b513961c2436b88f910b6320e6478964888f23e464389f90bf626e44d18c8d10f6213c45a89cb0e3615b46478965024a320c22392f2991f17fc48f4c8d8bf6173601a80370dee1732643c5fb1372268c30e801712ca1c741d68a1911f2320c4e58c85916a40746b94c838ada04949f043ad8f2e41b447c40178dfe268c47c8c8314321e5c38b80170e9a263448f834705960eb47f44c83934626e41d490c50816104c4e58a031903277463fc537135131ee078935c942f0d1c3a84a0f8766283a501c71b27250bc601a803307160bc24d1ca171346280c591c6711259285e4d1839d1405173e3308281210e00d401b86f10b9d268e2a189a2900b0e341c48b228fbf03a40b04553855e25c21fbc14b036a0fda215d20f05d220143ef893a848308fc120807b005610aa239c711082619fc2a9845b0956216423940038006285a5a1c003168531e6001908898ef000c68c4c75800646ea639c003295931c600193b498cf000c9874829800620a2630c0032671311e0018e268bab000c2ea4c438006409a618c003272105f6001817c984f000c99b4c1b8006503a608c003208d2b9e0018ae69813000c8514c0380064cea5e0c00326792ef60018f72975f000c8d94b97800642925c8c003212d2e3e00192f685a7000c1694185800606125b5c00321012d9600192569697000c9614b45800638225a0c0031f592cfe001901e9653000c8c94b0b80063e7a584c00320492be600190c69307000c4c1498f8006263a3d4c0030f5120560018814959b000c5a048a180062282462c00311892aa60018c089437000c7b44a15800640c2479c003203518ae001862a8b8f000c7e2402d800600b203ec00300f912ee0c580df0e0206bc0c784bb0b8e1e5496b87170e961d242d08fb68b8f06bc0c7907b078912ee0018701035e41ec25d94ad06be055c7e789670dc20f043ca874c897706bc83d8a09065a185c30685fb0032006c03181f10f4212ec10183c50e2e386c8c388f511fa23cc47585c711d912ee0d784bb130e0f040c486e12301283e1138a0494131a2c1e24097812e119a372c0030dca0b7416d8277204d2816a4d89ffa03a50ba4fdc5b30df20b1c45349f5a00e4e524f7c68f0475279609b811093ab01ec10c908e939b1c6ca2b49ab819226aa4e3c2cf205d0dce3868372937f00d4a4849bb8b2630424d8c75b290119d632d8674910f3ddc44349a788a234024d0c7751805264e325931e931715d48ca48b18af222c24c3c7011f7524ee099893a92ff039c90948e781aa239a4bcc43519c500ee222803a92eb091495540178e2e005a4b8c0c51f9925ae39094b8884712bc21143558e020d524b3c7011f31258e3808f6c92c31c0491b495f8e02459a4aac70122e90c2638083088da71b4c36a86d70da20c0a33ac675204125461649436929b1d5c9a249498eb64caa4a2c6672615250e1cb93749023092c40847b18e1e1ec249fc00308a609a45a0493b81ca041249bce93079e3c4a49ac7af1efe0b248af862f06d924ce3869494925b1bf43b949298a6214fc4f048f7a8e223da493c04f009612b4492466d8cda1c12492c71b09f524860e781288a93021c06287d90db6422c3f787f9219a058c2a481e4923b298452c854114d124660688fb6825b052c9179101024e04b4278914c89af140426b402f8c22)) (q (ReplayFast.packedGroup 6 0x10d47ad4d63887a10e47a54d619a4a35346aa8e25172b193431e8b949aab35540d048839c4a193431e946911060a826afcd251a9a376c88e4d559a9a34946ed925c8bb7176ca6742b582060ad217cc2f904ca1f2a6a9c2d31f7935362cf8d4c9aa3056428b4d4d8d2a44c225bd2ff096d001e73f8deb1a9a394c0038e7494e72a942a18a729a9f01cc1b04d4d9d0e394c18d8e7487d70fac25b4d4b8e7e4a941818c7b096e0d7400f88149a8f3c2c76385e11e05350e3a580f1060533761a489de8dfb1bf43b748dd91ba3372035c0d900d50bde0a99383211e3cfc014887b05ee042a6a0c70105fa1d2a69fce2f098a3bfa69ec31d1c5132f638b8cbc9a77522c7854d39a0a6058a69bc1031ffd185630a807c9a6714fc2988aa09a6317ac1a04d2983824932679c6e90dce33ca693c0eb281934963cb8fa70d2a491a691c15724ed32de0218cb699f34cd467c4d1f829a32b268cc42900563f82688cfa7297527be0fb89ee9a1f3f741a04d0b85060a4c32c4d078c7e19441514d038c863f2a673c63d282533266648ce69a0311142174301a4c60c040c44cff96662cb429a8b2e99fb190c85c42a985520ffa67dc6f5272933be94987cb19dd32de0238cb699cf339c70681371c2533e6012937699ef113c2514cf5a416161c8c74cf381fa23ca1fdc5bb07f5332609d8cc899e3029c03e4cef8b7a1bb258fc5e1163d285650a8bec84b7013412d807c873703440a4839a99db49d48668db899d309441258ea699cf04f409d81331c9d338e026807c99bb39fc66ccef107aa3baa66ac7a30e2e4f22667c26104ce0c1a666c70106ba1d3a4c5c71d131533260a081351c1d033e02480cf00f932f6a258cbd0b1522be18c8e288d3f07b40f7807c8d3b248c4b488af1439189e34f86270d3933067758e7f079e3be265ec69328de41a246ec2b911ba0f5c1e98e869977013c220807c9973052c197812a996f01046f14cb1808e34c2657c0d518fd32b6079812a8e5b1cb40944cab8cde32a637f8f8a994b139c0a68516921f35b448785169947065c1514ca18ec21d8c2c64337866e4c0a64fce851cfa0f4c7484c9d8e020be437643f7836a0fdc3b287610781326e64d8c9d04aa091c7664c9d99363afc1258ee89937092412b82531d89326676782471dd5325e195941c992b0b941748eaa9927292c1d98a24800f0ab40034c91855e0c7400349959f6e26540f84c8f85620ffa646c24f04a63aa2643c75d04de19ec9a4939c912709bc4494c83913e4e3a640c67f22ed31fe22484a28bab1bfc2ea4c478f2a311a63cc5b118e3055406f89129887012463c4c0584ae00cc09e911490a7036c224849a8f9b214c3e645e981c21ae4228849c8ba707dc2f4844d0ba6496c13f4b6f81ca47c250cc1570a2d285e3ab8fde92670b241c386f512652776387870b0e1a2dba2a3c54713ba2a9a50ac5fd17dd27e6026825f00f9003e163800e906727e441947698b261da2502c491091601f24ffc6430c7a0124027848893f31c6c27b89b90e92109c75749dda80e2a624e5c6f70b91151e4e58aa30a8e2a5a4e5c54f0a962a324dcc71b137126ee0df819e93734f943a4431f8e1e0c7a4d7c5fb142d26a68c485510a9e29fa2e1cc050b852686014802b05bd1da64d0854b1501170e3b489bb18810e662e1843d00b90e561ca8398934b1bd41c59474933f3ac478682e71c6526662ba88c8931b12a4411498b8e020d5c3a5496f876e499a4b2c2c9070e0db24a9c46318e125460388360928f251c7f048938cf6224a4a3c25d04be1d2a49ac6fb05925262498c0791f4524ae2a78555187d247e13a92c491f3099c131829c822b010c08a84371c85236609c843709a2142246ac381228a1ba416e8c428aeb0e2c49a42ef895a3e0c2ba82ef1315234e0748162914701340fb8c0290f716dc37f86ec90bf0d1c10f863290bb19bc881485b859a0c22003c24722561f4c0568005000e32f242ac1532515213e18c81169043030c771882a90370efc0eb4777876242ca3afc26106111bbe38c860b0dfe1d2a366c44309024b6233ec7190caa183420587490a021352308c63d0f11173e36193948b9b096480145cba4ea020489444d9822e3e2493a4235846a18443af44c984f202940b58816888f1c9c3489185297a109c832823704be0bbc4c184610912114406a881b00f90bbe83294bd04be08dc21387270d22461427a94330246053450a8c790911005e00b853905dd0eb638b874c869f036c24e42f184c60d82177c01705de0bc42a1899885e3268c1d6844709921bcc2e785cd09b2172c178881f117a457c95e8665069d17362a1899e8b97150c49844d9806200d401983971bca086c9be8dc11c3a187c30e801f014e042403e44c98e1619f41d285cf205a232449a86f3290e51d4a13866512a60b14498899f06ae4ee2223c54312dd0eb6608854311a90d3e4d7820713490bbe1c28389071a150c4cc82ef11a62ef449542efa12a25ba103c7171c45005e103801705de28343d089a30a1a272c388851311b219ac24789b9085e104c1a7891f092e205415f86bd0d16167c4d48a1908ae15641d5885d1e020ab4502434f91b2188c46242ef8a1a272c25385150a0223644d18037006200d401982ef119a232c85a885f088e13244fc86fb128e379410d8f190e82187c7b580a71b91) (q (ReplayFast.packedGroup 6 0x298455383a513523c92331c36702e630642a2858f154a33a4335845f0d1a2aa40ae8f79154d0d9e0b98c190ec62c946cb8d8906ce318413a816f1c3614ac3258e0a86cf30642be8173164a30b45dc8c5f182e1c343ae83a50d0650bc98288cd1196314c5f985b30dee115c33184a706ce22426cbc1731ba136261c48ce98a862e7a65bc16f2765268e1af8d88923b1b5c36f874891f731cc3a446b59bf637ca02ec25500b91aae1df81d282e730645de8172879336b49ef439982de14aa0f0c275005905ce60c817303c237ec6f9857d1bc619ac28c816f03461a9c55484631bf637cc6f181a50732073c0e883c91d1e399c7288de70272510426891cd08863a321e4c66b0b361aec35a9221221a3bb465483d911f63c3a1cccde30cd60e6474486bb0d6a48848868e7919520f3447d8e808733166c79183d10d763bb20f0c1731bf637cc3358c190b1e117c3468aa902ba37ec48e8d971f3a005a0b9c1e1078605cc0f1891d07124de20f1cf450b363a620b9cc191b3607842c7845f0cd61a3455487631b9209d45a281730a420f0c0f181a90d760a7489f8e2283c71a341438069279a11f41f941e19b360f2460c816f034606942be91cd08a2214c3358e1d195223ec0f086ab25d107862be866b0ec62aa428f866b0d2a47344298e1d0c42110c65486bd1c32195447d809303a632dc85e81e11d3a12f474d41e18b3607840f18dd31ebe3af46748f4f13460e621e4cc1902de06940d183c91b3538666d687011c550f262be866b0d761ad43538853155232a488688fb1c320f240e783bf1a1f4da438e93ab1a1d38ae6938e27a2022142711ce190793388c1e483c71ced388e74183d31cf5387646e86b90ea138662cd83d707aa3b926cdcc191c3224741c48d9a9c371d8c8274e198ec63184013816f27f214ac0d281a30c96029c705810b00f2126a705c66b1eca08440498fe5266207626f5cdeb1c15385e8538ea29c2741048994e0f88b621b4a184e0da65a07247824e0b9d3e166c7ae4e098e3a223a6fdc5950b2e3a3a6f9ce910b363cd26f5c5950b2e3a726f1cf370b363a4a6edc0c51dc643325d6c539175937469fe8a609b731a9c6dc4dc98cd640ca6e0c725291d326e9ea8b3a98bb326c5cf4bb7976e0e9462e4db98d6619626d4c68d09113666009843d086a36626b5c7471ad5279e4f383fd1339369e83592c69b4b08dc0164da391fa14e44774da1824a0efa6c7c2bf058201f26bcc53f1af135866b094711b1d288e1d283ab1445363e6c78a731b1e367e29f8d9b8a7a29ea6cbc53f156d364e1d58a2696070ea481a902d16051f3e30b87ce9b231d643858ebb20b1363e1ce93fb183136361d194389b1714e46204d8986ba01f26c1cd7918b535f67c087769af7150c4d94d798a62313a112c22513ed35d695890f710551e36390878c907720ec15582af1be535c61f2843508311f6e3ed8b6e9ad30e5c7ee4d23a4ea37e260dc7f70ff235b469a90fd02252a0e07491f0922f502c60d4769922e2a0c3b48a8a940731d460c46e58dd21b924fac67713e923867bb88e093df04ec6b445a18b42348a3c7c5730f1d0fde19583f6909f04d442747e38aae1f8a30fc3892681025612280948bbf1434501445d8b52177a187c71b061d086630f821884b309644f7442388ba108a6b7c67b1fc501b6227806c8bf3160c2fc45e38cfe178a6b4c0c91de52d2e3b28b4a9a6717f461c4c8f991e3be254ccd33154a14e454c4d678a862fd26b2c3a7074629226b1c6951ac30e7424c86539f0a3062324c6490ca612226afc265040127c649489f10a72274a6aacf3f251e13fa6a6c6d127c5352e30f917e99833be472a83191dd517ae0e084c389863302120c5eb0481349606a94ba91a7021c4694cf999f214c429f8afe99f32bec29c8b06915330dc454852a8b9345b42e44699a01e404434c485da63a0f1210cc21910b9326e5d6853b1771001e6928d4d1bb6001a410c0d51d711dbe0ce88dc8c234d0ca348d268bb71dbc3b886d10c210bde2278c9a800f1a54a3c8761000e1c5c6a68d251c4a191c17b819d032e192c34a819101b614ac6888d4b11b90bde00382f71a4a353467c8e2485ef20846a68d251c4a191c00387610e2e069431e8f270d2a3554229873b05ee31ec18285db093935564108d4d1a4a389432380070ec21c5c0d2863d0c9a1a546a0911d18f64d7428986ff004e1274039821d0541208634a88209a5303841614cf98326339a664c19511b9001e00380db1a9a349434a8ddb1992144c24e4cc98d2a33da64dc0d509391e3e1dc92810f1e1b8483b40079a9a34947128ddb000e18f4326869528f20a8a003c397000d220e32e9012904316ac68840079a9a34940038ddb0d2a51e200bc8831461001e4108d551a9a349480c8d611c4a001c694863d0c9a0a843a38ddb017e44742c990d7002d20866b08d4d1a4a389431e90191aaa193415080071a52376c86b8747038a44742c980179992005c69f83d9057a37444108dfa800f35346928e250c7a4c446b08d4d1a4a40646aa81a906ea001c67c93830d2a34fc9b882bd1107150c51240179d36131470c40079a9a349480c8d551a523c9c6ed8d011ac2357c34a8513093a0354712864d0c7a06a4150807313de030400b85150b261c5ca3488830f9e33249e18c9b196e001c39b8d631ea6) (ReplayFast.packedGroup 6 0xefc68e8d8680a3004c2db899707fa271201cc6510c7e00e40288b85134e2d4c13294c71899014602887a101fa091e070912081fb00e407e81e3a3fe34ba07ec0510e86168c01c91ff0b2606742ce8b4318c602746cc80fd048e041c47940518072054436e85b70b721b543a489fd04d63abc5cb8051034a0bf4a1140fd8092235c1a880b783aa23b2028c6dd0daa1d245a991ff0ca218fc0ce829e80731b5436e80510e9a06840d18797170a269c039806508a2218424e8039013a1b742de8393014a2c2c0f140398daa1b74028874d0b462e145a986e70c9e14bc3ce845110c2269c039849d0342068c3cb826500ca191c244803918ee0e4c636811f12b101460288397034501460d080db00a21e5c0d180b7009e110c3d48d84816f01443d081a30b461e5c37386e9016e006c01080fd0296253c9718a0506b236124a7c0510b46191c327848900a2068c2d187970f42036c24e807b072639dc0f140b78c9e191c01c848901b6127403380a511e5014606d91c70dce164c36e86e90b6e16e436a874913fa2d4c1358eaf007a123c07e80b7007234248f18ce1164e31b40e98cd700a20ca44a74ce19b2a004a505ca0b1a4d335e0008cd71a19091e8ff8dad0ca218fc123900b053d091e66b80011a563382028c013048e0142670c24d1a19335e6708cd69a1b004c01b8737097a3432753c39723d525664ac817a9b0b05ec1c98959877e25b44ac41e38786078c4ac4d17a41a48520f1c17b002616dc1d281e292b3004c4ac8d8499b716bc3a48c790e99335e686813919ad0936022804319b5091e12682471a2d1aae8c786aa9943073c9a146b19ada01ba352c6a50d611636650858c9c9313c46934c999c92326210ecce7053a340c804821c8b1b1634826858e9d43120c05e4def888647324a0c6d9128249626cac435087636524dcc71b09ee396c27c804f137220ba6c8cdef1b2139e69f994108497092c6584c91818e3242460c8c106f520ee41d8ef91d8e0ac46fc4e5da56a32ca6f7c2ab1bdd0a6e144829b0cb134c6698885095f313dc0278af8997732cc4ec8cbb1b3a489c73c4e5b8da21b5c27c4e3192a2127264ac28d1929387e288850f00f932569ff82008c2b0ea438790a12315184e309861485c7325470f82e31c6137be1578dee8ce33e3c338496d874a25b26fac4430941369e1dc80848ce309dc3388ce71a0619626d2cf3509a239726c8cec11be92546039895099ab110c9704c838b0e335493245c38b12170a20bc711082d18b6800862d19052ebe1d88da728712cfe26684d31cb5172632d85c8893f12ac24f486d87de10c242fc4ab10d910961d583a91591023e39393bb011e10946d2418383062cfc5d7477d8efa232241fc5b51b210dc60ae82bd07460dc441b8fa51fce20fc7f5885f07b53a76a29939c9d37429c5a0441f8d22107c30992f89d2f076c65681d89d2b052c8a7496d875625b2748c4a702031d7416486fb02013a3e37f87489cb33cc479784cf1cb139ee3058e7b1e391b2e7d283a30d9648b2746c23713253a2610d94b290c71c4440c886322c13a1e44f93629a33097468c4e858d224d7a741c6e10e993a0679b8e5f099e3ce23bec4a70ef9178e20985e2935f26bc9b24e7d894e442250bc6f5142d39ee3208caa9cf31c6437f917c90db116c436477d8df61df26bec7150596426a1a6c3b11afa0d32614c70d185139de0ec831103a9327e3799486928f24dc79443d987b2327a2e1c5c31e7107f60fe89469ceb0abc1588ec29ccf191c04e84889ca71b843a54e1d8dae1b7c3a543d99c3a3c441ec8eee9ca34b5c8914e4f81864a6a724c24904a63b1a721c93122d1353e50089311a9e128a71fc07900e212822bec57d07120e3451b46198c36186403e4e3788923bd26d7c083010e36ba71ac0df1f6d38b629f853d135919a63348770880f1a3493784069c571c7464d4e11827204fc7084e239d924f32012c8e7004a4a8a70ec3d707aa3b9a70dc0e7257235da445c72f0e72052c93643cb91163bc41e58ef89c334e7c07791b49c171aec3d14dfb9e720f5c7844df38186279646991a521990c6618c89e4841f083c1004deb899a10dc2844de78ea21d3437f917e9bc711448e74dd39c6e12f42608e349ba3423c203807b2469366e71f8f3c9b2f13147244d89804e042a6b3c48d09263f42467c4ab08b6233a553ccab04390d9e55383669abf117c24c4ce98e6a1cac3764c9b8e0245ca591cd5f22912a9e2ca85971d292a9629f9444943727743bd49e98892110c1f947738daa18fc4f4417382e61b5431f8773183231d40b9449f8cee127c28e49a98306286a3bec2c9070e4f420b9cb2302e50d9e74b859b1e85078e53183fd14b105ce0b98c1906ce078a331c6f327290d9e0b793f90931078e5398c19177a05cc3d18deb18320d9c0b9853f0f460f0c9bc81e28afb29a41c38a4486cf15f424c417398322ef40b94213842601a20b9cc190cc605cc63082751c3605bc0d281a3014e463c55281d482e705cc1b38ce917710d9e4d4836702e6359a1b3c3670a8a26a41d28663183215f40b98ae90efa23243d785750502150c597930517d92a9669381471b5a31cc9d549a98cc630642be8173185a317c1d28c17285e23247bf88cd06ce2fcc22b8b07193650d49828c528cc70d9c0b98c190cc6300c13a8e1b0786)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c5ee4b71842227325b5c5b50e2239f445a4339867239224e8c2d113a109e689c8278964f41d40e78f26956b363c335827707264ca4151826519e127f65938ab484f325b44fe41e184f207825a9d343033d2d0e2aa8a3c964f2c9c5494b3f9ff2105a593c555153d2c5e332866117ed2c3e36c833c95b71c74380886922c12ac61e284c292ab20cc0ea47e3a592255496487e30aaa29fa548c88523323f3a528c66b0d79280e1cf8dbe93fb2b441d08ada93cf102438d93e10962052c3a8847908ee00024f1c3a914a1091e123907893a3084418449af93622332305c6ff0c1619bc6d844b18962110c9658e1527c1003e16389af001d273638d89830ee5269e1d2838712690dc633d837092c70244971495b9cb22cfc6d249598e22178a4aac7e31501056e1a0815b13f11a8e2ab8a888003000435146a580021a922c6c0010b190a6e000829a929f000474a488b8002222a496c0011939245e0008e2a91ff000467448f38002342a46bc0011b7123560008dc89173000464d48ab800246d243ec0011c3121a6000926c90c300046a148338002453a143c001050d1cb6000872c87ef00041fb45d38002174a417c00118f504b6000812c8f3300043cc427f800209fa40bc00122011f26000887c870700041c146c780021b1a3cdc0011399024e00080928ee700044b1408d800202323b6c001249103ee00080fa85e70004179432380020c8a181c00106051cc600092a48ddb000495b46e980024712373c00122991b9600089548dc700048ab46dd80021cc2078c00101e11b560008fd28d7b00047e446598002196235cc0010dd9172e2fd85ca88330f9420c4651952a1554550464f859a0d022dbc5b7156d191e9968e168c7f0e9452f45f38c9611945c785f28c0f000471345cb843e22aa2dec96d08d116ee37986368b731b6474145b795122a545188a55141e2aba24fc70d152111762aa849e87eb1a145d743518dd6245a17dc6b91d350a3606185ca849b0e247bc40138cf6004a123c66b0dc908962d5916a83c70c9447f417f9cb620ca0bdc1430f9104563b288d4814304e408a40518dae20ba01ccd9f14e5004e1d18fea800703842278b6a8003194431f8013014200e4000845d0545000631f8039125a000c00980a1000216b402840a18002000c00985ab0c7e4c440bd4051831a2c9c4f840398026000c000859d0b5652aa009c0130072000c030806709461e6c0bd4039800618fc988817b0027000400188d7009e012c2d2835100a1000e050817f08ba0004001863f0ca2328c050817f0e82000c01c80010b561ba47e786510c7e004c14f417f800600e400080a102ae037c227807d0c7e1b7432886d500da1d2c132829e80730004050815701be113c03e80030c7e194401c40a1814231d400187728143000436e86d50b4a336a01cc8a104c60a7a009c01307ea1b7437386e30b6e1b546778d07014a2ac40cb818d11e633cc090912c8007000400181570b3a16ac946400380021b7436a80390e9e22e40aa82fb0b5e45a40cd80030332028424c86bb1a5d028636e864f0ca216f440b88f319e62c2c65381b71ccd00e600080df0dba1b542288c710e9a21842d784a2800300e4000845d02fd0006000817f0dba1b545a9874a800305fc01c86dd0daa1d140ac874704ce00048ff80e113c601b441480a082f7004c2db81e28143004c1fa85b70b722c3c112400182f605fc37480011f7a0a340d4400182fe437c0bd863f0daa00e43a2876d04ce1d1c0ac80130dba16dc5b880d9105234246cc844f13c601b401e80a11a2600040f1ce2d13cd00062c9800082ff00e40bf817b0e8a2c5a0bfc17b048e344a0bdc03902f6117401c817f02a605ec36e86d516a601b46a0942282ff05ec0bf845d007105fe01c859d03c616e42dd80390b3a2f0c0bd824d0516004c36e86d50b26144c3038d990e9603844f18267007a02840bf80018002004c01b8737027604d465a460796a605ee303803902f61674a5586470f36280a323c0390b3a05ec7d392470c0f00e42ce817b03c752ac31f9311140505ee01c86dd0daa05ec2d486070e9606740f14607807216a46b5417b807216a430386dd0daa1d2c17d8d2f0072167430386dd0daa1d2c289863f0c8e1af42cf8e2502f6004c32780db069e399c02483930f520efc4b684c51985181e6b580388b3b14346b0452f9ac23542126d00b19bd00e601c8f8f04990bee00983f50dba1b9c37185b70daa098c17d8cee849b09347168a02849b004c2db89e71405091e6ac83d71afd03f62c583b90b1102763ca91788137073c30340398dd200e407e8b85134e01dc132809b2712064c184409b81fa2e144d3826516a600e4328863f013a026c150409d81fa2e144d3825f0486164c0008c63049a0274670859c81fb00e407e819323fe06445b840fd81fa1e84123852e8b3b345c686452f8a5e06a41cb86510c7e471c150452f81fa1d0c2d18d170072164c009803707ea1b7437386e30b6e16e42de86d501360004631809d1a1236641a8852f04c633bc90d82e1237234ac3dc88690db6332c49d8ce48a5f00e40ca8c4c81fb194436e86d50e922d4c31f80fd03523a9c15040fd8dba1b543a48b530c7e00e42d891e30ca2065414f921b01fa14bc2b98c6c8a5f004c1fa86e902f6274483c896d12b503f60bc85650ace) (ReplayFast.packedGroup 6 0x4a472a80e9250648942658f030fff11f432041299aba282c07581470ffe04a427584f1165504a60a380eb028607943fb908b0ff632840948ef9039a0ccc6fc873724a23b1c65c8eeb25e2323486b8f0a8883166c25e8eff0882395444293430e5213ac49344418286372c06481e50ff6219c46c8f030fee422c22083e717aa132c320922908de348a5eac1431b9603240f287f91a6a1fdc6b6910500dd2f4e7838f0917a6395426784c11c5e06446e580c913561fdc3fc8d6d1a6a44148f84bd39e0e166c0b48d5d01e6213c7178191110a4d0c0a38dcb0e52132c064817b086e3c0c2768b2b9172042a427c4c11e0d05a6783816903220ba20b4cf070b36050c0ef8dcb019207943fb87f9211634d40b48f090b622cac6fc808124ea497c23784711dfe12647818cb3283636720b4cdcb1e0e050c2cd80c903ca1fe469a87f71ada422c0e18e39039239546fc8ef902d2020493a8eeb24be11bc4278eff09961344120c6411e0505a66e58f070286166c06481e50ff234d40b48701048238e49488df884833be478381430b3603240f287f91a6a1fdc84581df1e1216c45958df903b6020493a925124be11bc2388ec71dfe1264781832f1b66090472e4b2b8ff6219c0df8e5511b21b3478141699e0e077c0b4879b83260ba62608e2e82d305a49d381a8802b05642278015018203240628ba10b8e372c6fc82631d8e06440ca81bf038a3aa47178ef11caa3be41748d3c802b113c0b4816d03be35745e98e55054a49540df8ef91e1237e42cb8bd50fee422c3cd8ec724a20ac404080b11b9611c406d8f03007a0054121831316551e6e65c832f1bc21e6a5eac1e502760f2c0c98e2e97a705640b4810b179704d471789e71e12165c0f28d3f0fee35b45b78bc789a62ede9478f0293cf07244f3490f921e1fda5d0c0c51737310c6fc49e7889e167c28b859d0795249e6ae888511ab22e46d647ff887610dc77f8f0307ce4a6230dcd5d0286050409a813b1e0e3bac72a8e2f060f2214075934306620c9c36984dd0d710a1e0628df9090a463a067c4491dea11248478d5d01b6112446a8275050e3aa414d8ef108de50942df941b1f5e186c5e38ec7012a1ffc84583071ed6033c0258df91caa10ac7178197032239fc73480c521990c1e6ae844905363bc433586bd050e018c493814f02aa319c183857c924f35741438ea905363bc44938e2f085639540a588dc924f357414d815111b91dbe2cb93d284d309a413581df1a963bfc2358dcb0ede34fa418c2e51c5105c616e81711d591ece33387550dfe1e8444787cf27061de400f88c48e134b5c38b87a10b3e223a187c70910621ecc2b68561061e31b23d9c50d0f4216c2384c50d0e361e8441887090dae1ecc3a889270a1a1e84418875102aa4fcc24a848f092e16942e3866d04721ea40f589e6924f12544504831a8e2249c636856d1061249e310860d0bbe123c4618dde9063249c311860d091e20c45cb49278a1a19b4493856d11d214dc4774b8f82aa3a8a5c2c59d177d015e02b81e496af37142944b39810e03943fb87f9211635b43f786db1f9a22940b0893b0e2a3a42595d08b101234140564adf86ca1f7a548c0e9063a04424d8c31d1a4249424cccf8d25822a62448c56b0b61179634082270bc91b9e3738dc690f314340034857902621a22ebc0f1227e175a336c04b10f10ad61d182b51b1911b64c5907b209618848ae43fd8e361b1a154c5830ada2a442bc85850a8a11b415483fd0a6e2fc21fec3fd0a72198e7c98c5287fb3e4c1d2947d11921ebc37b83fd07124e521fec3a528fa196c2d988cd182e26c458342a98ada15e45488c3d074a1514a3e88cd0b0a160c2368c39181650843ae887f0f6e215c32d85b317c2115c1fe936f05522242236c6ff08da30f41d2947d11921ebc3318b350aea3e4461f4663987a11d43368c3e88eb0e24331446d88da19b460c446d8dfe0d8c2368c15176e2ce47c88c5b13323732236c46d08ea1bfc7c8447586c62c941d282c907ea51f44648575160d11b629b8b2e855311b4154847495233e4c2c2856d0af234524cbc997188129be7c98c5e932f14dc5fa495583b236840ea49499a4e06824a2c4ad12a63512047d3bb009e023a42ec85d06fd1d9e5c2870394de25143b38702928b21345fb8bdf265e251459542f785ee510c4aa412f825e03d4548494587261bd41c68dbf1f422b7c1cf8b5725be1a1481a8bdb2106232c33582b9103e4e94993484d971e2f52381cb9b15be2f741c4870317ae19842f38bdf14de51dc4a4879517b51c0e5ee8ba117360e2456f89970e3a1bfc4268703057a2f6c6f28c4716562f7c1b5870b128a2f62381c84d07120e8c381834706ae277c595484d871217ec30b8bdb25a222742e7cf7f0f5e173c6c647038dfe09bc4288bcb17be179c32e8de517b61c0c4268b2a8e071a1441b906b1fce234481682b30e062f625e5c997188e001c5ed4ba197360e2456f826f132e2d5c82d883720d621fc4688bcb17ae40d45ef8c4717422f6a5e5cb5715be4c945cd494997ee2f544cb946f17962b7c626857f17a6318c04287bd188e0ee45ab8bd717364c945ee832d04de16cc1c2905b106e2524330839d17b9318ea378bf70931313688b92d717b52fde2b9879725ae2f6c0038fb0975f1e5c2b99018971f3e4c29f8bdc970b)) (q (ReplayFast.packedGroup 6 0x37e46478dca86fb082400a8e5500e601ec03b85c71d8e39a41bf8199033638bc6e5813301060e6c784837d0a3637e40b181b90fe63be43f38a908737005472a81bb037a37e477c80c313610dfe00a8e5504c63aa4039807b00ee171c7638ef106fe10ac717437f832e23e2143cb7d1e11082600a8e5501d203941048e6880a7113c2249454807f39a49568f08802b05240048015036a45a200ac009073637e400a8e2f0292012c77c803f050e06ac0db8e691e12039c04381e906fa3bc41b281610fe61fd43ee87d512fe3bac029846f08e23c0c6388df51b7a4fcc1bf827880a7021c86680b300a60ac46bb8ec705c249f2193c14922d100fe1898ef9002a38bc0048287035606dc0928e691e12499c073808706fa3bc41b283c7064e058477580550fe61fd4197880b0faa3b1c01f82b1207a2b5c2a68ad486fb39a404380e7001207a40cd8dcb0186146c0b187f50faa13046768f0708de5132193c365078e058477587f5065e1f549288ec6802b00540da8287829209a60049168802b3be400a8eeb03320f1c77840159aba062c73480eb029200245d48ef9002a4d0c44283071b6a06641938f071de20df41b282691e1213ac18142698b2a298200ac0eb17523be40c58e69036e3c2400a812527ae4fec28d813f884a2c0200ac1b31bf203ac5d48ef919723b1c158819707fe372a004c0091caa00541348f07027e38bc07581451dd6050c73f913f032e066414e4269802a002472a8d5d0b5639fc0a0813b1dd638bc0758269002a16ac73f81411dd6002472a813b1c5e03ac64b8dad05fa0f2a134c4e9017313741814015801239542c98d5d04d23c1c0a682871cfe02e473492551e120a6c6fc80c527a61fdc3fc908b0db615740e08ef90abe32b42e8846f08e23c0c680926b0e4e0fbc45c8015098517460589275015e0ac46e580051d8e06440ca832f1c5e3bc49098eea8abf002472a80b91cd215740e08ef9050e39fc1348f0724aa3c242c9829b1bf24f4c3fb8871211603142658dab1e0611c405883ab0abd15760048e5504d23c1c05c8e6924aa3c241438e7f0b260a6c6fc93d30fee21c4845884b0ffa0314079814d20fa452c2658f0308e2241c93a89790ab610e46e58eff0a323c2c0ca8c6d0ba21dc214dc1bf104102e61438e7f001239541348f070b26167c784851b0172376c6fc87e103963be4376829b03ca1fdc3f7887102ca0e942ae46ed8fc2164c1438e7f04d23c1c05c8ddb0dda37e214dce7f0192372c0048e550396357423d848505360f2a3f0c2691e0e164c1438e7f0b3e02e46ed8df901aa0574454834f9f1a31b205cc2691e0e167c784851b02ba0a1c73f80091caa164c6ae846f069e02e46fc808727a611c43fb8f030fde452c07181628173053406a90ef017200849aa8dc71b6a068426e88d4869f11bc1348f07069e1bb628680091caa09a4783814d0dda04ac3edc02125c51bb60048e5504d23c1c06a81cb089e012c3d4828709850d3e23782691e0e167c784851b02ba0a1c73f80091caa164c6fc81d9010e4f4c23887f71e061fbc40484e71a02529c0b185dd06260cd4195800b1d8e3264116428784d216ac7834269801239542608e2f04d20a1c0f59342850f130471785010dd909a62608e2f0a021bb473f85930012395428085b1098238bc505814701d64d0c91f8921039a39a477c8df912120ac4763832f0985028e22889f88013028c0044209831638ba051c5ab1e0e028c094c4bd1dfd028e2d58f0705d2028c1f385ab02521bb495141298b4a3c242d58f07099e04e46fc818b255e39a2051c5ab1e0e1304717818b0b4a3c242d58f07021a13dc2678e690a3638dc2958c888123062c73440099cfe00242cf80911e0e3bfc094892705d10246004859f097a3c1a004ce7f1e1216c400480911dfe131471781911b9626ac23580a30ff102461048df9050e024413487db1c5d0a1e26584d31e060f9c951426981aa26ac6e58195249e0f2a048c2091bf2024409a81530322310c6e58243006203244d587fd0fc23c0c2698cb1183609a47854209826a03143b787f70ff2422c69a802f1b96020493a925f08e22edc77f402f826a1dbc3fb8d6d032238bc4528bc71a7d002673480e91cfe167c784851b0012372c4d580831a7100262c98e7f1cd2113c2cf8f090012123c28d883d01b600bc104890b1e06013c40a42099cfe03148c78df8805f39a40178e7e8013146c1a7846f0012242c4f28f03090237e2004c0e9026a03146fc830b1e06134c5be8009041100be2cf8f090b26123c335802f1a023c0c48584d3050e1d9c1349424907b167c78481350b26132c54190d921e61fb46fc807f107a156c23792e28ddb3c1c25e8eff0dda2cac94784f697ab146c0418ff4965704a478346ed9aba03ac0a38dad0e022cac2b68a0b059a1bb2595c14701d616c40f584491b6a460a094c56d0ad2158426585a51cfe04a46e58b2b05d104a62d28e7f0286164c064812903ca39a43fc8e391a6a37e49588e23197d2cae2c98d5d032243bc7348df9018a4a0c72a8a0b01d6051c6da922f11a9249e22489271b9606443ff8f0309a21d9c2a185371e7e3bd49e6852d1d923092493c59b0286032409481e51cd21fdc3fd8e392116219c6fc927508de190446c8f028253050c2cd80c903ca12f477f87f71ada00c426080831c5e) (ReplayFast.packedGroup 6 0x28601f8f090b06037c1164091807e3c240de8ef9037637e402c800902ae113c06f807d19c63b1c1588915121a15e42988910807f016401f8f0702ae2e6c01f8f07002a395402c809109a63c0c027844518cd024601f8f07089e01646338091002a395473480e9007e3c1c004804f1e0611c40a287e909b23bac0508d50828b1f54423927512f2106c6e540a1802a013c2a28d4d012239a400493f70a3626d44e989ff0ed624a2048c1af1df206b46fc803f1e0e055c2a280151caa016406f844f1052338c03e8f031d8e134c158831d121a13f4481403f807e39a40c581e7012100fe00a8e55099e1514074806f0fca1fc40b2803f1b9502460d78ef9035a37e400a8e55099e14042a2805901be014c03e8ce30cda01ce76382b11219016602c80150631016621580911c5e01640508f07028a01cc73481af038207240e28e7f1caa3c246fc84cf0b3203144c28b6e812302840398e69012205a60b48e7e812301cc04840a180e639a402c80a11b9606340ca834711b90286050820909ce0a1c18cce5500e639a402c8347035e062c0c78cc11c5e20c47784287814208242738e5500e639a402c834700ee39fc06488dd03262f2a104c009225905960cb82e880e7028402c824300e601ec00481651cfe05041048dcb0d9a39fc064803100120ccc6fc849b08de49d43e987d121624a3c1fc8efe845b002424d42098412028403d800908fa4732104c05902ca39fc0a080091e12082472a8597045a11bc6ed8df9039636fc77c926515ad08b6004807b239908260b2815d0142002408686cd03a9059602c8015041239540b28df9037606e477c83190fca1b6c3f8803f1b96066c0cb8ef112fe38ba01fc20902ba00fa0b2c059002a395409b834700e601ec004808702ca372c1168f09037a33041cd8e4e845b005472a807300f6002428d839b1be5059600a8e55026e0d1c0cd81971de238bc1728e291c36330428d84808143016478184251cd20a1c73f80151caa03a426c87e50fe202846e58165037606f46fc8ef9010e066c56f8ef082cb3c0c2128e69050e39fc02c80151caa03a426c80a11b961f943f88f090a3608b40dc8ef9033605941b28ef08143016478182871cfe109473480151caa04dc0508f0901062df2050c03100b23c0c1438e7f084a39a400a8e5501d213643f487d5068e090c0dd81bd1bf2330406190cd014211bc92e8f0689b3005472a81370632044c77c84d3090306f478442878902372c0648031084a01640a08e691e06090c03b807300ca01ec00482871bf2126c251846f219a4bb43e98eff222a3c2c30c917e850f12046e584251cd2020c02c81411e060a1c72a8b7d079e3c240e88ef8850f01640ef8347050d120626c8f8d09011366212807b00124fe48e6448180123062212cf0300b20d1c2128e55026e120426c8cc91b95136602c83471e06109472a8137090239fc0b7816900ee01cc03d800901922f2c2518193065a3062240ce55031a06b40d781b11b9637e46608f0908e2134c26c442b80b20d1c261442580b20d1c00a85ea8837033c77f4407808e00dc21a8736850f072c261422d9bf2021c02c8e55026e0a1a01fce69010600fa02cc05900f600248e68eeb00e601ec004822d09450df60c88e68845b1a3484c40cf8012214c8eb868d019d08367858009087a10e477f8f0310a6475c1f3840680b33bac1be8e7f04c63aa401a807300f601dc2e38ec7008a09ac7858dcb041a01641168f0903a237e420d843f087a10e47838eff1e06137c3ff441b8192090c039807b00121eb48459275073711bc24d437f9b96020c7548ef124121f1c3e188030fde449485f422d9dd609ac785822d087a10e477f8f0307ce01ec201422d84863bac135807300f601dc2e38ec7008a098c754803506fa39fc6e580c9041a01642cb873680b339fc02c8135028604ec72a8f071c5e073c152832b039603ac7848e691a4e17bc6fc84cb1e06351c1e384710f9a106a106c37d1cfe372c06482631d5200d4039807b00ee171c76381f5008a09ac78582430012357477c837f1bf20e6c2128e55039a06fc7848e6908563c1c240822d027638bc4438d3b078e1f1c4018cd30419120621e84391dfe3c0c24083e709ce49aa116c37f1bf20324763804500121eb440483a7045a1b346a3442b828610fc2cc8736884b090c039807b00ee171c13582631d523b1c0fa803506fa39fc6e58ef906fe37e40648f0b026a0c742128f0724661fa408b8a91099e39a40e38f08884b01ec004852f07950e6e77c837d1cfe372c06482631d5200d4039807b00ee171c76381f5008a09ac7858243001235741cd8e55026a0c741148809101e1eb43f5843f087a48447838eff110e38ba1cdc24300e601ec03b85c704d6098c7548ec703ea00d41be8e7f1b963be41bf8df9037e39a41cd814302763c1c71780eb078e1f1c405822904560c4c2f78d46878f48246e5439b848601cc03d80770b8e09ac1318ea91d8e07d401a837d1cfe3be41bf8df9039a3c240648f0b00120e6c3fd81e50b323c1ca268cf70d9a11bc93285f51e06351c408854f16250e6e022880b21624454114822b087e3c0c18985dd00763c1a1bfc0c91d8e01147858081056249443e9880b22aa08ac189831d0bba351c72a803b1e0e050c41c437d80e601ec03b85c71d8e0df40d6818d035e))) (q (q (ReplayFast.packedGroup 6 0x39fc02c803f0fd61f944038d35217e481c7638dcb06521aac7f0823f0b0a009c25b8fc08143002c343805505c2066472a80e9002a039c1cf80531cfe0d1c1ea88dd060a32348a0826f063634dc82d40918016066472a80e9010e05841378055002a39fc09a80e7073e014c06280410fee1ff48458d6d015e2a0c01f86870596040c38a86871dd6209c17f8221006a3aa202ac00b01221a1c00480151cfe039c0cc8e5502ba02a40ea81d3014203a409a839f00a6021c06280591da63bac02a88d302c2040c6b687f70a62079202ac0151cfe04d402c87f30fea1fc43f387f9150601540f28ec71fc236cc0138ea926ba0d0c2828f06820700fc165805507aa3ffc08194388123002400a8e7f01ce066472a815d015207540e980a10a8a03a409a839f00a6002c04380c500824874866929b13ca12ac3e987d121161c543f387f10fee05840f2809119ba0b2c775805507aa0d2c76381f31b663aa2050c135018a0c4c1dd803f25361f9423780a083a700540cc8e551cfe04d406284cb250614c4a20419981ce014c00a8e7f1aba03ac0cc814302823c1c77583370172325a0ccc0531b5a005473f80e7039e3c240ae800910de165c6ed846f08e23c0c2218b571831039e029800b02ba02a400a8d5d1df207640e982b11d8e130c19c80eb0331014e0058087002a39fc717813b01ce08a472a80530fb215243f78f0902c2073c35f40538452395471780151cfe04ec00580c500b200246bb82e104564334116908b039e0c443fb8f0911ba07942cc8f0700a605342ce85168457005473f8e2f027635dc17082291caa002c06280090456079411681cf1e1211c42cc8f031e0e110c652422d802a016477c84c30562052c763832f06c108ae00a8e7f02ba08a472a80a90ff234d4115839f03b2494ca2a80cf078d08ae00a87f91a6a11bc1148e551cfe002477c81cf1e1211c47818def078d08a671780e7002a39fc09d803302ba002c04380c5008202a46ab810d03a60e7c11487f70ff21ff48458d6d0fde1b6c0578a83007e0584343871516720b2c110826f12fe209a114ce2f01ce005473f813b010e03140f281650fe6088e29881628443132c237822104461efc3d58433081a0f8c0f3c4291e05059600a8e7f1c5e04ec00487dd0fce35dc541803f0a060b841a484cb06263c1c77581591402145a005c15d002a39fc0548d5b1aae25c43e987d10fba1f9c3f8800b043e059472a81d3026a2a0c01f839f0e2a079c7178d77131a234a0f3c1e71dd6005473f89710fa234d41ea8ef10412323475481651caa1f4c3f3803f062a2a0c38a815d0152074c1cf81d50a8a03a409a87f1010e0314020890911a605841a484ab03e5082614a83c683e7132c4018009006a09cc858836d0a0a20d4783906f10aa135421a8efe83cf005473f89710fa61f9c0b28e55007e0c4c54184cb01d204d40ae80a903aa002c84587d11a6a031402080910e020bfc7548035240e078c3a38dcb1e16083412887ac83c73c1c9128f03236e22ca0b2c00b002a39fc4b8908b0fee35740b281e7039e3c241048eeb03c608a4783814303e508a607586d325ce0cdc35c4209a1161fdc00a8e7f02821dba0f9c59927a5079e0b2800b002a057405481d909860ce40758d5d0333078c65c84eb1bda1ae20b2c00b002a39fc4b887d30fba38bc09d8d7705c20594261814b24fd059600a8e7f12e238bc09d87d30fba35dc170800b00b20cd41888eeb24763aa47ee86ef1f6902ce21b817a80ab0c6c01f400b802a39fc4b8800b1d8e422c3fb80551dd60c5c18d81411df239540e780738ede3c2202ac0151cfe021c4b8800b1d8e015475487d3101609140fa822b0e2601cc189880301220b8485f409182a201641b040738fa21fc43e987dd002a39fc6ad8d571c5e04ec0738d77247605840b184a9070e518c1d0884080ab005473f89710fa21fc43e987dd010e080c02a8e2f0276039c6bb8161070e0b2437d834907420f6c40e82ea80ab005473f805505fe0c1466c4055862636b472a831b1dd60544178400b9d8e005473f89710fa6202c3f389751d5200fc72a809100aa002c07382291c5e01cc64c4091802a39fc4b887d30fce00fc72a880b12ea3aa409d81411c5e3bac039c2ff1b59015600a8e7f12e21f443f8808702c614c4484403f826a433a00ac0151caa00fc78481b1037606f47348df91df2021c0488ec7063a01543e987d10fce1fc49088e2f15be06647784055802a395401f8f09037606c473481bd1df201cc0488ec700aa3c1c0ab8df90562021c02c80091f9a20ac05980c11b9611bc4148f03089e1284209924b0472246a02ac31d1bf20ac4265813909a22a4478187eb0fd2203c3ea8fcd00aa08bc2ee88b281230244783804d00b2113c633409180e6132c00a8e5509a23c0c09c803f1e1206c473481bd1df206ec6fc8059001211f422180e9037a06c40488fe10626525c08887e501431fc42c4851911a50246015827b085a41d411b827880e700fc78481bd1df206ec6fc80a1012201340394091812201646334091802a395401f8f09036239a407480911e0e01bc3f48847037637e4043804300b20592050c0151caa00fc78481b11cd203a40488f0700de1fa442381bb1bf2021c02180590142059621984510892110c77f8f03006e0f9420c87ab0bba351c0a2c1f30475) (ReplayFast.packedGroup 6 0x18d465b8bac838f071431a8bb8838b161c34988428387164c24c857f196d066629e8bfc832722749ce41698aca14ac294864b0dbe46020b2c00901be448a0b0c12902c22c92094c16502d204a20bdc7cb11fd05a61c3853d166504a62be816502522c9429e8ba482cb058429f8b2482c315f4094c3850ace07ac0b781a5034630dc1e44103900a2cca076c94b071224ba073cd01223e1d22067c6670f9d02e60b6878e8167068c0d380a981ae07c2050c6e709d23f0a04fcf191bca11343a0918281233e4c539407388b2117202cc0f31ef5015e075812b260602e2020c3d3001100560228e8a801737b40cf4009801238bc020884e8013002400a8e7f0016053c8b44041802a39fc0ab800b04d1005600a8f07089e01042cb8f090012002c7508df900e638bc02c8dcb0102015c73492551caa03246ad8d570122027c87a8d750f8e11bc3ee87e7097224ec90888a5098e14fc163871509961b3c28b858b20d638fc0bc889728e229a2048c0591b960054783800b001211ac01c8eff1d924f0a039c0571cd2005478381df001235740c980ed11ba1b4c6a884e109b61d1c430404180e638bc02b8e6903260102039c0590016015c73480151e0e113c0ef80ff035201cc72a859d249901ce1c280591b96032425c800b0c3607943fc86db0fee35b402b8e69002a3c1c0048d5b1aae0434072890f022247c449d84c702b21c541638eeb19821b3c1e7837520d60dbc530405780ae057400a8f070016186c0ef80091aba01646e581a1034a015472a80e900e63bfc2ce885480e7020c92f846b0f863b843f7822280b3005478380591d924f0c69f819d0df9016600580090071015e00580c9018a372c9058df880ab054c9a1888501d636b46da84dd1171005600a80418016002437e8038802b00540ce82e8802b1e6c00a403f8fae433200ac01503be002c22081a0802b3c2400580150996133478184cf1caa4d0c280803e802b140478485990012002c00a8a8e807f4a3ca2a402f8fda35b443587f700ae142200acf09001600245e98167250a39a2005c009001637e436680551e0e00bc72a800b1bf200fc73481c71e12133c00a8e7f0b3201646e580c901663c0a01fc00b1bf2035400a8e7f00b2372c064803f1a6a0154783802f1caa04d4021800901d21b34781843709a2489459087e90b323c240e884830796506478580ab008101660058df900b20154783802f1caa134478180090d9901660058df900b21fa44238009019e1b3477f8f0312f211bc8c74059805e395400a80731cfd00fe0178e55002a39fc3f2803f00b201ce4528a8306fa38ba02cc02f1caa00fc02a8f07001637e426784d11e123c0c243918e807f1fe400a8e7f1b96032401f80551e0e005473f802f1caa04d40058df903ca130c2cc81d11e1100fe00a8e7f1b9603243f287f900aa3c1c0178e55026a002c6fc805903ca166478481c703a239a477c83cb007e020c18983a1111a1f7c0b287f280ab00540058df900b2310c0a981591dd6130c717800b1bf200240e281d11cd23c24366802f1caa005473f8f0309a62294a1e87e505ca0b9c69a8ef100830824754402f801637e402c802f1c5e051c6218f070082002c6fc81cd1e12005473f8599005e38bc0a3804900b2035403e843308863c0c029c4cd02f501060058df9005e38bc0a3804900b2030403e8449025100be00a8e7f01fe00bc0648dcb019e515400a8e7f00b205345d0402f805e002c6fc80151cfe04ec0e68f09039601640f284c30b32052c6218f06805f005473f813b01fe002c6fc81cd1e121fec433802f1e0e51542cc8deb176d00be0058df900b20534621400b8082002c73480151cfe01540e48f09005e064c0ca8e2f1b96165c4f78d3f08de11c42ce8240805f005473f800b1cd201540e08e5503923c2401780151cfe002c734805503923c240e08e55026a1dbc3fc8d350fee422c02080c51b9606a4040927524be014c2388eff089e3c0c2728d5480ab002c73480151cfe01540c983ca80ab38bc03987f72116002c73480551caa070c7848ef902de05b400a8e7f00120f2c0ca8dcb0b2e20ac1d1822d10de3172039c0151cfe04ec0058e6900aa39540e1807280ab01040058e69002a39fc054810d03b6130c0ac89e680a700240c888551b963bfc040925e8083002c734801502d1002e02a87010332395407480151cfe04d40ae80a903aa039c029800b010e03140208059001202443f987f50fce1f54541803f015e132c18980a11dd6054417f82fd1d5200d41108ec7260208fc0f183bf1db2145a050c46f0626132c00a8059068e0c6c46e8ec7060a3f84754802b068610cc20681e681230154170815d015200540cc81d50a8a39540748e7f026a039c1cf8053010e031402088d302c214641b1809103ca028490e90cd2536132c38a84ab0fa60c4c1658803077e1e1c0818eeb11ba0f541a5830503e63aa2081c7011aba03c4170805905fe0bd475481d30d71028600a8e7f0332395409a80c50122079400580e9010e0584137836311a6146402a870105c2057405481d501ce0e7c0298d5d08de1a1c0508eeb05fe0bd417e8ea91de20da40818313077e1e1c2c280f10d7208a45418715104e26fc1bf820d0a0a1d1c783422980b21fac40381d3a17e3b1c25b823e82070bfc75482f50e020b8472a815d002a)) (q (ReplayFast.packedGroup 6 0x8b41158018845b007c47e422b8e16252c49193ed11923dfc92089910e3a08fa110c22b003e00644b483a900e6252c503902d1196209414394a4803f0064039801f0a7e0882115c061009e019c32a822b04590886027893d12ba1bd41c683a9262627b432a89eb122a2c0c84f8848803f1c7400f8221130208fe1da823e8443007c00e931711c9007e0268073003a00641288221003e27ac4998535139222c44ed401f803201cc11082c90dea0d8c00f824084a301cc1b1801f0032238c37a82c911ea09063859494809b0184027804d00ce4c1c32a822b8d221282110c53f127901ce18c807300c2019c24d868d1a3501ce110801900e6090438782cb0456248c29f8914845709bc8738389045509064b48903120219944ab422d809e01347fe422b92da013c0268991124625a4165870f206a439c46688cb1fce20941118ffd050d088e34282b307a60c7a110c01d265901966fd8e9e803b3e4c032801d02f227c200ec01d00ca01ce4c08990803b01940ae801900c2019c1d280731f2608ac854906b11a240b411184a30eea013c00e822105a61a746e0861f12662712115c93d129614d4471816f1271088e50389eb0a6a276c0b788f480e701cc032824080e7019488589f102de23f2032c22300ca1e74039418f80c2019c174870480e701cc03080670b62063c3b8866905d101ce2d482f480cb088c027804b00ca01cc97989ce80e714e4039804f00964bcc0ae8019138208b40bc830d04e501ce039854304561c0a039c9cf135a3e14128406582ba006403281790602123c13d89e1142601cc4d6427b8a7209ea180c06502da05e4265815d00321dd43f188fd060214e44da4301803235cc4649023060246bc477430188b6115c4cd40658446019411682e5848a23f2032c0190e1a0574031806100ca019c18081eb26a60e7c172855509561dec46490230a3a11644d6824d12e50b964f0827b8a86266a111c15d00321514111857102de05b42b682a304e60b941d2824d13c209ec4de42e592fa233c4bb42a38b463e3213dc85f285d09ce4bd824d139d088e2d1822311de3e3429c88fc844715140ae801902f223941d2824d11fa088c83588d128fa23da111d0a92216238a076c74507b1006600c8469054600643cb80ec83130644a0440ed8f2a346a00cc2e5062a006403080670c6a127200fc0ed003e0e1c4c841319da20c6c7894019a8ce006200fc38d01d9006610381310d16123c00d8019003e119c528818882631a2c2478019003e04c40b4846714a104c624781310e3e1c5c3848207010a09ec1cf83bd044623f447588df04e62392098d47100c2019c24e856f24ca04c40e28e4d0bb50c567c6831486331c7411143159af6287217ac06100ce51c498882e993fe1272169c04f009a0b4a172c2a300c2019c25182e905ca51b4a3888fc85d30b94030806709420ba44de88fd0e3e281c027804d0f7a22244e78413050e3b6a174c06100ce51c425042e580c2019c29f82e51c421284444809085cb1c7c29f89eb00c2019c4e182e5094226dc174850125ae11cc17a42e9809e14fc4e1871f13d60b944db84130096398c3888f57099e3d6417485fb0bc6116c17ac9d305d715fc04842e9809e3d5c3b0801b0e2e1d4448e84c10606391a172c53f28de0242169c6090be90a8e4f9853d13650a1e4918a07044e25a213dc5b30b6a27da139c8e904de1a1c4a6883720c614ec49c4223809a012c1114269935a094629b89e0848b150c47442418a7e150c4ce423f85aa18ea119c1a3052a0682117c5fb25a108b6024804b03d650ea115c04f00964bca114c1eb11d5088e1ab864e8443013c0268689260d08362f9847683cf12b43b1871b10f5078e0d2860f0351074e28687250d22461483284532052097c0f19433029a111c306873b0e82074c6218f8722b2192421184610dc6028436e8209005a0b6c2fc41e3a0ca114c814825f0e4a1a448c281e300fa16740708c4301b649ec97782a283c713743e241998b0e06620e3c5870d2a06620e2c58728da06666eb819383260664a3081c503c614fc0e341e38a7207162c38693033236dca3081930eea11a46c14199832618d40e2819918b5071631a8193038a3814a5181e30a7e30aa0f1c6f3094e18a429f8b80838f18d461e4193838e064c0e186350326078c2a18ae283c714fc0c941d1a6fe3c620e1c3890cba4e8c13886c31d3a36320c9c1d10386071c0f380070b26161c88b8c83073e1e040c986ff03c608341108e050bb22f22110c2bd03924ea4619420d841a07420f1c1d10b26070c67c41d183a218d458341d183ce064c00381c71c0a07440edc77508d23ec20e8c3a3057a2e0c66e85d91676315c9c681c88327079c0e3875d0b0e381434986350e2e51741cf819317062c1c6298c2d03b60b2c13782bd0b66196c38a84a70dee07420c9c635038633e40e181930a6231120c9c20d038e0b2c0e1863503ce1d742d9865b032630940f1884c83271c54253865b0b661bdc4538192841b070c702853116f5082638082d30d7107ce9f79029084e107c1198ce302361f120edcb83160e315c0ed8c5283cf518431a8c1883c7116464341d3884e3c720e4c713057a17fc2f290010c5e3a1a0e3c1c7038a07240e181d31765076e98c93570ce9074e2998ba483a335bc3e041c98a7e071e0e28587038e) (q (ReplayFast.packedGroup 6 0x11c4a538f32807b4d0c2b78884804b157c778400b801606dc2d2832680173a4c00592530b363cda005c00b1d26161c01e8f33004a3fec04d8e6d1e5204b40408dff029604ec71d84e11a4d052e0f289090fee0ac48458ed1219a0cbc23794a6825b3a4c00580251ff639b404d8f29007a3ccc2c38f37028607943fb908b025a37fc043855324a23bc47688267065e466c65c412d890e07348778b52804b00f4799800b025a0734012412d807a3ccc0968f370aba3a4c00585870666052c6508946825b3a4c7898141007a3ccc0058587029a495473681e50fee422c0408dff219a11bca538d0124d600a48a58921207a2c9c794859f15ad020622281cd245200a491c403da4a6002c7498f37028600f40a393431942349c91f81cd1e5239b46ff890905623b441978936807b3cdc21b8e93008e002c2c3814b01364f9c74985871e6e050c0058ffb1cda07943fb908b1e5202040e68dff0aa600f477840819b020204096414ba7ce052c789824f0491052e79b8e3b00663a4c0a187368017138c27884eb0016052a124c2491d65052e6f393e681031bfc9e6400b801613ac2718e93010200241e88f2905324a849f3400b801613c409285830ada3b2c8e6400b89d6138c749800b039e3ca41e88ef1010300f49f3400b9baa3604096800b029613ac71d803309c63cdc2778f33086e3a4c0a18587054a3adc71c8f29065e37fc768808124a20f443e98ef1002a157e1158f3a89d713c42758d8101d60c0c2af458b9d6624b46d64587819203146ea91e71bfd157e0a380eb09d636042af81270adf114c6d6455f839e251a2aec53325310f8e20a83cd87c64882149c3cd00110116131804480a7166421b8052850736041418293080b1db48c7431d9d263c4c0a080330f721b6c3d68d6d029a397c072893b1cbe3a4c789814106920442124cf131b02092412982571da23bc42e98f3a811704dc021824f006a062c0cb8e6d1baa022c105c0c31bfe07d60dd8ea0812b06e40d68f291cda0c74548880d12090116759825d1da207d4022826b1e7601ec02d8009006a062c0cb8e6d1baa020c56187c70f86200c44c820b012a0b8479685bf1b5a397c07487a507c610122a4c18b02ce1bf460c4533886e10ec79983e71e5914be1b292e08a3b14dc2a18c4a80c309840304505889e16ac50c44fba44a44ec27d44fd8e36145a27dc4d11ae1139606d801c807b099c22480e100791386195832f103236b202cc1ab00b100fe238803e89b312b48cb84fb0af204b226ac71b1a910c46133831088230b241c584108117022c3dc41dd87264ca20ebcf93180103460ee81d701a202ea263cb43147d12e65349387156512de256940b003108c6118854315a508c67c98ad8841f08c410744a38a8a111c2a344a18da24afa24ecb5b0aa22d52240c6951c250f3e0ba83ce88fb0ca442d447781c20072239c29d221a063429644618a96155c5e74331859a1c049a1886906623f3a22ec353042e216a229c729117104560b682770229113638c860a888305bc206442d8caa1c6430687010c0a1d2c26f912d1f4e0d7c414442b8712173a214c6f50cca200208bc135130a045a0e9c42703a510962ce8423829a1cb220dc2c9070e0fd220cc2bd0011082607893a680330064104440d803225120f0c01903c10fe600c89cc87ab006455a43cf80322dc2123c019048d000e00c8002878f006463843a38032184a1cec0191c3d060e00c818285f7006417d439b803226a21bfc0191acd0df600c88fa86df00644d14173803205ca1b6c0191b1d0d4600c835080d7006403543698032354a1b2c0190d3d0d3e00c85d48697006463c43438032281208ac0190229014600c80508673006449f406d803201b219bc01912250c6600c8cc4862b0064639430d8032254a180c01918cd085600c821485eb006463042e98032311a172c019186105f600c817c85a7006461342a780323042151c01915cd0a1e00c8c0884f700646dd42738032300a134c0191781094600c8bbc848b00645cb418580320612120c01916c908fe00c82a6845b00645a2422b80322d02114c019138d088600c8b28831f00647b540b780322c2a03ec019161101ce00c898280cf00644c7406380321ea2030c0191599016e00c88a0809f0064462404b80322aa2024c0190c5500b600c8fd0803f0064016401d803201f200dc3a307422b1a00cc019003e0074027801b009207ac47640498092012c05b401b803e0064027801b139e23b42b385391381013e00d801f009e15b42b08da2809f012400f801d009e012c27b85ab03aa46346d1401b803e006c7c685a90b4619b200dc01f003200747c68049009616bc2d180b68033007c00c801b0ace016c13d826880b70a8c00f401b803e00642d182451f1a23f200cc01d0092012c00c81d500360bd4172401b8036007c025801d009200640ea846f00c2019c24e879f05c9006600c801b0ab2007c2d585af009e012c026cf5d1cca3d6200dc01f003a088400d82290092012c0ea88ea8037007c2478221003a018c00d805b031e042c026801f0b5e0bd202dc01f044201cc00e805b0092012c0ea8da2844301cc00f85a3044215c41a74221803e168c03989b50a723e344de4073803e007461b88eb0092012c0f59398809b0e740d1401f80c2019c251947100e6007c110804d140e) (ReplayFast.packedGroup 6 0x2a0a00acf370016397c26584d1008a3cca002c00d1e6e3a4c002859b0dfa02440b78c18800b3a4c0298593001a3cdc002800b1cbe04d471c8dff03ca1fe43fd8d3510ce06446ea92b108d63cb494788d91e650036002859f02a600146c0844f0a2e13f426d800d0e620c0a006c153089e13f400681e30e0201b446e400d800a054c22785170dfa036c01c8583289900167498f390b2e3a4c029800b1cbe3ce409a81e50fee1fe46b68d35002a134c799800d2462044473680050322375492f8032801b003400a84cb1e72002c72f84d31e6600ec749813500a607943fe8043006a1cdc0058e5f008636040128f3b04ae02ac7898eb3007b1cc489f403b806e00ca01ac0251e7610f4019d28f1e590096189800b1cbe1d1c6638130802b002c72f8e93026a014c0f287f91a6a1fdc6b6800d1b024a0c08b91f11cda0c4c07180050322375492f8f2d2786238478986ef06363b447d988dc801b002c7408f371d263ce40058e5f026a00bc0378a83000a39b40c88dd51356032489387f880170034749800b1e72165c01a8f37006600d479b800d1d26014c00a803b131636b471d813b03ca1fdc3fc908b0db6011c01283e7018100968a58025007a49ac5e1808f00fe02d40578dfe808f00347498e3b0276262c38e8445004a360401480e301ea03dc08f9107020a21ec023805480770534012800d1d2636046938d1f0256529c01d8e3b1cda00a401080f501ee1b8c34887191d0a307c43d9151003201567ee805e802b3ccc0068e9300a600d479b80331e7610e400a813b00ae38ec4c58dac8067053400680551d25005601a8f37004a003474981e50ff600546938d1f010100560a6800d1d26015479d898b1b5a38ec0198c05002a3c4c1978ed0806b003474981430a02009401e800b1e7200d49f380451e6610dc2668deb10ca212c1f140458c82373c4ec90f9236e3a1201acd27209636b2012cd81004a00d479984f309da01149f38dad01d61c04181874c808b011401ac00d1d26009479b814300163ce42cc84cb007a10dc2848865109625e420a83cd1e5900960068e9300163ce401a8597004901563a3822b11b5011e39f8817014100d60068e931b02050409d80571e2638ec0928306804b00f40068e931b0200947368ddb1bfe00d406680c9007e3bc46ea847b090a23ca01ac14d007a0034749802500aa139c79984e909ba00d47368ddb1bfe310c12180d5008e1cdc20384391e5a3cec18a8cae804b0154048800d1d2606fc6ff80c5004900d66c08033006a162c71d4055801a002c2d8800d1d26014c2c984cb1b02139c2858f33004a0154040800d1d26360402a8e3b027605340298593007a079414d81a90fee1fe43fe8dff01b6212c84586db120e02bc00e8979087200147968f3b020a275419b805e804b05342738f33099604940128057829a00347498d81028204ec78980571c75014e06680c9018a3bc46ea82831bfd009601e800d1d26002c79c81e50fee1ff484588710ab6146c73681c1037e3ca46ff8907016210e41578024807b002c79c803d017a014c27380bf1e6611c46ff81bf0101014e0068053001616c205fc03d017a11bc0058f3909ce3ccc2388dff21de02fc0d340bd80a6003400585b1007a003405e924d034502f601e8e3b08de002c79c80bd037e37fc2388f330c8203062628f2c817b00f4040c00d0345014e01e846f001a014c0cf8853239a113c9f3405380a60204237800b038203cc0b785c328d236f471f812a8103014c01e846f001a3a4c0058f390122166479b844f239a49340cf4053801a3a4c0058f3900a6020479b859901210206029846f00163ce42738f3308e202f46ff4053807a11bc0068e9300163ce409280530b323cdc22791cd010226ec6ff4053824a046c0068e93007a38ec09d803308de002c02984e701023ccc6ff803f01aa310c69281e504860c543fe8cb11e75014e38d846f27ce014c6598d9d13b23d32029c4f5095e488201fc0c9018a37548c78dfe807b051c075800d1d26002c79c8d811b5a1c0401e8f372096349c38d874d0e920c0c2768f3300a6030419b403d9b5a00f40a3846f001a002c79c8d81007e3ccc2388dff0396310c4a3835300ad00fe273926b294e0fbc48b403d9b024d0c237800b1e7202f46ff84711e6613b401e400d801a048401f80ad9b5a412c442403f81fe39b40058f390a36003479b8595007e059c0568125036a2dcc794878d18820ecc57d41219c76130479b40ff815a06ac19340ad801a3cdc2608e3b001a3cdc6c084bd1e5a07ac2248f3f0079026e0cb8dd4807f003479b803f268601662608e3a807f003400581b3007e07ac06f93e71c6e112463f849b251e36a2022d28f1e6500fe0da823d001a3cdc0058f390c22349c81e8f290b2a07ac56b400d8a0a00340908224801b113c5c880df01360164736850509d2139c265814900163ce409381b3036a37fc7948081001a38ec0b3851b008a3ca47998f1305260ce412d85f71e763b4418b85e116ed00366ff808701be113c79980ff007e002415780c7015a00343e984390fba3cec1e382651e2648ec759403f9e66099c19c8ccf04b601842fb8f131e763b4402f8317163d00360198dff010e090c02380af007e1f4c00690b1027a3c4c135826704ba3cec6c888111da1026e2828125044902060058f3908de))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4261809b0fb6042a04dcf2b077d00fe2cf804f0a2a519c3d08409061e19ac2028e97077e41e41c9934d0101003e00b87a1009a167c02793f3051e02840f5848f001e4f0c2898409061e1c7404d877913160d6421786d70db20fcc46e866b007e030c2028195014a075408f801e818739e46b48633270a0d0205fce97077e05b44a481d4814302fc00b404d802e144c28a836c802f013400b835906b60912028c4c11c65005e3d0875100a2123c2f484c30f421d443118051048a123c2f484970c1a18842dc8017009a412c38e800f28e20c3c06188dd018a02842c840c591e204647ee815b047606740fd94108187005c1038567054e0f0a060c4c11c8901463d080c0802f1e8402685b1092e12540318016809b1e841878495091e01342d88051018a030c11c8d190ca9031624a849700a20dbc3d0804d0b62003c2479471061e0314064876714da29d453e8a3914f61a0c37b866119261c3440040c9a8e2150c55585b7152a2adc52a8a450b6608e49a884a70e1a1d6410f8822818b51c404140c3a8e20c3c2b3946701861d9c0628539275e2d645708be5141e2f32028c7a1009a16c4247800f28e20c3c3a8860d0bd201442b394670186237426180c5070a0e7c29c93af17c620b45f240518f421d4424785e9009a16c4a3880831561013624a87a1009a005e00b8750809b169496b8497092a1e84028848f28e20c3c1a581550b8e016c11c828f085e149c06181eb0ece1f8c8cc804c81831d4431080178c460d92007c30f0c2e1e840648751019a150c3b384a70de614e43ab8e0901821d54947865505d2125c24a836f002e159c5ac8ae117ca04fc0078b2c802f125c24787a10c2e03243a880d50eaa12541b7830f019a150c3b384a70de61d5c325891d1c120304947865505d251c42c8852d01b228e453b8017001e292a06cc17904f10336060830f28e2123c1748755251e19543d080c91c120314061856701990316062876681ab01a43aa87a1081249c471b827e819b123c18782e90f4203247048755251e1954a3885b68193167c06040c597a230045b18ae5141e2fea060c75500d2185c3d09221080203044ea804e818714dc2a1851d184a314457f8c0f141e2dea060c5b10ea2098c1b240bf8a26145424b82450b3e0db405f8515062a1e849f9828f0a26149c3758e1d04c6171c1008272817f51c463640bd8e660dbc39f882e816b0cc409740b1843232ac30e8364815f109c0e992fa815707ac2b685b081471c5c74740a18ae61594636409b846a013a04ac5b30dea0b243ae84a70f761042045ced51dee0ab4700408789660fca041cc6d0aca00e2040c6d91ca501fe3b184d880df0e4c08a40618db207f202fc75d1af901663b184b680af1d74449405589461da2029c3a70391011e2d1809c808b4ecc5ab40438eca19c201fc275041d00ee32e8b16806f1c64698403581b23252019c5b90db21b8419c874a805f0b8c4cf40158da22c3a006c6950615002e38d859d0e9900160058f37000a0162005c00d002a3a4c02985930016397c0028e3b026607943fb8d6d114a167c79c84d3098a00cc79940158b5600360068005034608940068e6d0016397c0028e3b0266005479481b9037a37fc79c851b2882132c2824015889e037c0ab801d0016397c0028e3b0266005400180630b8e0dbc17880091da23acc64880951bfd00560058e5f000a38ec78988af00be0984149400d802a1bf4006865324b9005600684cb0016397c0028e3b01ca04cc0898d6d0fee1f9469a8e930dfa113c00a8dd501924a446ff8e3913563ce200ac65323990036006832d22610036006801501be168200ac44f0a2e354400a8f3b004b0bec46e40159e263a4c00a80051c76002c72f804304ae009418e8f2d087200ea012cf13000a38ec0058e5f008610f412b831c801b3ce40058e5f004a3ccc269800c804b001471d84c50065003679c85051d26165c0488c2d02de14e46104005800a00d40058e5f01d20094006802f1e59003600680050016397c01b8f3700de4894740803b8ffe3cca01bc5ab10a900be002800d097a00ba012c00d000a0094017c5051e6d00963f287f1004a37fc0058e5f01d200140cb8dd50106058c28d81f51e71009600280250186026a012c0870016397c09c87e90fca03a400280df029e010c0128ef104563cec9198eb304c2007422484431e5a3ccc01b83e509f6092c3d385dd028a3b42012c00b1cbe04e43ea800501be053c9758ed101463cec21f825505b2026a006c0251e6e00bc00640258a1e00140c58e6d005e3cb401b84cb0016397c0218d81032e3754235803b1e721f24012820b1e26022c94481371d661f1c858806104a6002201dc08301d2146c922402f800a00bc2d58d81000a00bc225814f09fa15240cb84db270600a49ae8701125a218419c829c805f001404d800b005e3ce479b84cb000a397c0c58bd51cd900d60c58e6c805f00bc6ea80310016397c79b8139099600140a78043031639b407480350a0e037c224801d0416090c35887ac806b002c72f8005031639b40748f370272132c0a7806f0fda21ac2d280910a1223642c1843f0a663ccc06f8f3b0d5e32ea017c1970009009621d84351e6e137c7994015818a37fc241803e801b12f479640059d2600340028e6d0016397c79b81350b3612f47968015005e) (ReplayFast.packedGroup 6 0x2bc81490650236097c1a141279f264daa090c79702f205a208fc79702de05a208cc4af0dae13dc97a8bbe822f3e4c55b4115967e526a089c14d1065017e25386f700bd006e00d8231074e2d3a088c2cb044e1a0480241098df620fa060c0c11b2e3d3a082ca67152624d452140ffa31a158407980e280932a843518ab68043009c01080fb009103f61cb800481ef0e0c07640f38dd60b5c07c82d281db4fec86a830f1f0a4634a218de881d714342b6936681d31c6c20640e583460f240d240e38e521b1a069c16b2701022e326825901a60a82036c06d011503667dc820081af0854295404f9446013a02ac055153903161c183308187119400f40ab81862e2c05580c48187030ca388b88818b2dfc061800f1711030e52980d7018a030c5c685730a7e2dfa062c0c516fe030c5c6879710f216c456581ef057a394400440d58f2e21e47d840c581862e3488b80c50f262e2a062c0c3171a294c56581c3277a2d42061cf93018a030c5a88b1d1716035495e40c59f262e2c52980c5116e11d49978b508187030c5bf80ab01af3e4c5c540c3818623243d78b1d221e0e545c540c394a6280c06140d5916e03167b78a5301860eac56540c38cee51f4816900d0a8a2e1c3868b6d27f62dd42a5947f16fe2d9c24881f2815715045ae40978a1a02aa040c6a10d5a196203ec76508a60b3c1c08cd108fa08040ba807280db39d46f882ab1bed0006000806786be04244b3400180020d7416782170611000603682cf0e021d94061871b00ce01f41fe82290d7212ec25780c51f9e41ec15280d501020f143ca8581123a025c00040d589ee110c064d2dd003903163b28175018a000418a849308cd031638d8bbf0e920dfc06240c381864b5c122806d265e45a40b940c588ce235a061c245059e1c043b280c5003a123406140c5859e1c043b28493018702c411086b90e2e38342c740b18b1203f4042406d859e1c043b2844f265e01b47e78fbd02b2000c131801d048a124c83d87330e8e1d1435c93f319a20e0450483c51c4a439436a80fc80db01b438e8717273501b60a9870101621aec03640b1859e3ab413b81888137099c3af4081859e019c46040778e2e1e549ec4065894e22b4209850310b1013e9d88a6a808713dc4ad8dfd1e425124792403d9f2600f4061936d03d6306201ec27701860e0436c803d265a1b8416a80d7008605547db91bf044a2d22021c065264e19bc88681dd0186451413b838105ba00f4052801f1f260b547bd86d9265a1b84375936d00860e7c06b8077010213e43a785fb22fe0fcc2058cd503da1e5c1d1804f08d2286c86288c90f5e2ab4557910f0a721474596404f813627f402784690cee277421484c6810316b49e34077844a16e2032c27701860e0416a932d007a020403280c3265a09dc1c082d5010200f436c86e1016201dc0ab81ed0f961d3c30b8de2816309dc061838105aa4cb4040803d0db21b8437580d703e216b43a780cd04ca063c058408182aa0bc2032c5b900ca0202061c18d0079010e021803c80cb099411f4043831a42ea01ecf15018600f402180650b5a02fe0b681a480cb09dc061803d008614547d09191053a0194062404381864b9401e80bf04ee50240218fa123220a7403287a3018b05b41c081a705f20202032d32f05e100f606182250186032407680c300ca032413b829d0086502405f803d0482098c0624065819209dc0219409017e030c3d1822500c9032613b829d0086502405f80c3007a03242a38225034a0f3c0f140c9844a16a446e88f9048100f601e87690a1a1f8a01ec03d018a1e8c2d683d8818b00140628008807b1d94112803d0351030e05f82772812010c06180c901aa1d442d787a281ab0a748c882772812030c06480d501be02fc47c925902aa0dec1c0801d035e11247218179031616bc24587e31c95035606f827701aa23e492c815506f600741fb911281ab1c6c8b1875109ea16bc66a40c9818603248b180d50e361dcc27c8dad0351035606180c904ee0a748c89369070205b406c80d51a1d0366061827701924da41c080bf1f560dea064c0bf04ee50248c8829d0eca49641bd8381054a03243cc913f035103262d8849902fe05ca061c0bf04ee50246818ce723220a7413284510c4a0324061849922b2109c0b940c3853a09dca04919104ca11443128719019216c406686eb070205b48c8829d04ca114413b94090c4a1c6468180bf019216c406686eb07021d0c06c821112ce030c084817506860fe43f183d881b31d948c8829d04ca114413b94090c4a1c6405f80c90b621cd406686eb06f61d0c6738fdd043a2c8c1e283410dd203569a181a8819b09943b2877302f5032622882650a5d013e0278a7c818b0f4c78d40c3830e4cd40c240bf8e2e339c13b829d2322340ca0480bf01860e041dc80c504221d9438080fb0ee61e243cb8175003e0fbc41084890931031667387890f2e09dca0480bf0772390c6738277053a4644a0480bf01861e243cb8277070206a4498938881870ddc16e82cf0f9601dc08581a6817f4fa47b840bd82a24e22050c1d90121026e3288ab6809f1d9c2aa8a70809b16cc37c82c70c7100fe04381e0802f0f0c8d1400f802e003c311804e801f028400b804d001e1e842cf849727e607ac24794670a261454187803f27e6102405f89630342)) (q (ReplayFast.packedGroup 6 0x2e0a0b1cf931675056e7c98c5682b33e4c56741539f262da20a8cf931771053e7c98c2c82973e4c53441499f262aba0a3cf9317e505167c98c1682873e4c58341419f262bba09fcf93163104f67c98c3482773e4c5c941379f26319209acf931839042e7c98b14820b3e4c63740fb9f262f1207ccf93181d03d67c98c5081e73e4c62740ef9f2631aa072cf931421038e7c98a4481b73e4c59b40d99f262f42065cf9317f903267c98ae481673e4c53d40a19f262fa204ccf9316c502567c98b32811b3e4c5d240839f262fea03ccf93188901b67c98aaa80c73e4c58640479f262fe2010c04702de1d8c01088ab272e438c296846308ca0b944a88a010935008603c84b3004212d40f086eb0e721cbc3b18209008e05bc17a93f900c6068414a820104ba463c73b40639f2601e4010804702de14ac32582f500464fe425984b503c212b437587450e5e0d1c0ef815503d607a40318c7d0f46084c05d806d065e0ca4068406d9f260e144c982011916080c145808315ae2a947c9839f011a153c281853f00da51447aa408d8a7a1d9a041c083011a2ba41ee902d18524032046cf9318b22eec62f8c2f18aa2cf43888094810714f47c98767010614fc55293f517f5020e7c98b9f17e62cbc4998bf480f33e4c25984b503c21d8c023857f0ace147c46b87a280eb032c67540478ec601d445582c50042010c1c28743008e014403c8f93010501e60278f9300f22adc234808680f33e4c2a2807914d21bcc4fa8a670f42021e29f809080f315141fa8f93143e28c44d386fb0d8215d4514883f11923734516405185ae09ca023c7390e5e1d8c10480430e8a28040238d1d078201fc0288402808f1e54023807580ea0d6c03880790e721cbc3b182090966010c3a28403010e1e5c3ca88730121021e68e83c100ff366c25e84c11c7901d67c984b30042010c25a81e10e721cbc3b18209095a1bac1c28745068e007c0318075065208dc2e6807f009e021c3d0846909721bcc082865d0c6e170424f40879f2602443d1866b0b1a0d9c0cd9071282101fe39787970f2a4fc424c40758ec6222c397834504020f0c14b87970f2a1e0c6af865880c70bc493e8200803f12cc25a81e1045a030c139801f014a068404c85a71231016e16e801e80870e4c010c74300c6010c3cb805b0042055403a907101520a7203ac07502de011617a8529008a14ac82e86eb278a195c1dd80d880eb470450040219f26016c021879704a2058401087450d6a02440c9816f01c9016e39c80430afe1d8c2bd872f04121e5c0318021011a05dc29085231156016c0aa907108e5016e0d4912f13d20b9450040518ec612cc1fd40478f2e1d8c39787391a9e011c24c83232485010e7c987390e5e1d8c10480210f46018c02181a70346169c294852b04e61bac321865704020a7c12e8ff680873e4c01087a304a205843b187390e8a05bc05e805b140203fc44580430a420c8c0278050808701d40b7848b08860f0c0278eb90085016e031807f031a016c14e407f817a06a47c9825102c21d8c3a2819100fe22ac25984031ba501fe7c980210f461bac2b1807f01e638c203fcf930042168c3d140639f26094401087630e5e1ce43a1826300c603ec03f87a302ee021c0fc92591282498417282730cde0d6c20085a70bae0322043cf9300c605bc03f872f0ec61ce407d825102c21d1445586c70a4244fc4518087078622ea043cd1d078201460288f2280ff011c7c9874500c605bc3cb825102c238d435a809080c70084397873900c6021c03f85650afe02360d181550165021e3b180f1227d01fe7c987a30b4e068a031cf930a5614a406181f7096a44fc375825102c21d1448f8dd11ba500fe20e807e8043021c0b786a70d6600fc3b18659004212d425981e080431e84010806312a2021c871849a810f1e843a280870f2a38d40b9408780c6254435987630d4e00fc32c80210f421e5428c872f0e721d1426583fd00fe07fc05080db010e023447386bd1a3a0b7c1e08dfd1e4603bc07c80f51c2239aca208e5681b7351481b89a102f902867c980a102c1021e71a81ff12a2021c050c49b06f23e0a043c2df01de03e40cf406380421aec3b1872f0e721d143a1835900c6036c249808707fa01fc2568325047236743aa8cef0539021e010806301be1e843ca874502e500fe01087a10f2a1ce43a2845f08c6119424d80df12a20b94071817280431aec3d087950e5e1ce43a1807b08921d54010803f221a1ce439784490f421e543a2844300fe00843b18a01091a163c0b786b30d4e196404380a110fa205c14881e0814312d40f0403f8ec62a9c67782750a3e235a010cf930e8a01e43d184490eaa01ec3a1802124b22a9ca008027021605846e940218d661aec09a844908861aec397873901421d8c67e9411004200fa050c07900f60d8424680750d761d143d0879503360a240ca81dd04e60d4491182011cee0ca40278367014104d614f827504e504ce3939055268604c61e18fd4802f0d5c00b839720a9030e1f884b50185005e097830506aa4a341ab812f060a257c1aa846d0f2a1c7416687010e9e05cc31083d5062a07a48cf8016825f0d5c1cb885a825b15ac3cb812d0a1a07ac1de81ef13720cac23c918708fe513a096c1eb0a1a1e5c2b58f271c421c844b781ed0961046e7c98ab2815f) (ReplayFast.packedGroup 6 0xffc238883b1e82110c2e340319bb200c40018f4502aa00240d881bb036e39bc1998e031b5e39841ff8139057620ec03a84330b8d037e020838507963a640018f45032e1304720404180823c5a005c71d002a0cec0058856806b024429f8116803b07dc00240038b56141406f8cf70e8a167422780df02ae00741318003006908b61d5810a8427107c83285168207040c1c3808c822f026c08b420d8cca057c3659492840f057c00240f7842603dc024409b840e072404d887f0236062433d91710165026e0fc80910f2e085441b8189040e02e40a583bd0392490400480e3214e41041668397013611da0bec53702f9081e05982070a7a0242103c20702fa14dc059418b82be4e52091c123012214f453641238316048c526820d14b608b4545822f8de61e42116c123041a0ef410a420d824629340c5815f001e2a1c3799395116e3dbc8d580b91515048e091820d1516364c0078123041a2a2c0c5815f150e03fc116420d876e0852091c18b001e2a1c32e8a5b02462a2c10a839f144e51dc98d842b150a28ec44e822f1bc9048e52d83a5041a2a0411e8123147508f60078a870316057c07b822d94fe1c342dd420d8a72062a091c18b126629fc07fc08701fe03b40f7411d8a3207ba07fc539045a021c2ef928f21aa047407b8dad024614342568763047a03fc2a2872904e6377c01582d7018223fc10640ff810e08fc8c6815d049a03fa11fc08702be18fc37989f5061e2a7a11ec0871fb608b604386f314560c3c342815f153e0af444142118726001206bc56701ae4e5a034c7a10e3a01a20f2c391000901f610a809080e709dc3b2845300fa084403941e3845a0792035c6d90e36385c8538033208216e403581e2845b150429d8b3484430b045da415f844208b41c6854302bd08ee30e840119510886110822d265e07ba11bc53f165d08b6110838504a108a61ae835f068503163b18355018908961de9287042d08861c480fe80bf16cc02f40698dfe10243aa80690c2e223c225874b0f663cfc179421d8aea23241c590d120be3df20b4c79702d1086613783b10d0a418210bc085093208565d78214831b06345ca42158f2e40642b281ee83db08ec41d41a9876e3d9a0c8ca390a7628fa096c797024325ac286812c81731e5c05c812103dd05ce36c85b90e92254450091bf063207b40d1412d8f2e04b444841138a8214d45ac40ff8a8602360468539173a05cc04681910a722e7429f8b9f02262d345cc8a590ace0bd49cb816f0dbe03fc2958e8d14c903fe36f86d70ece03fc5d38d73119641bc2ac808d0a722e7420b8c850a0217ec0684191811a14fc29c8b9f173a12b49cb8a588227044c0c881731739064629c808c82e7507c52c411381fe2e9c5cc86830e1e0c4c04682310766044c5d18173070a14fc29c8b9f173a0efc3838a5882e703fc5d3808d0cba05963798f1e82270234007816481ff29640898b9d011a51cc5d180ff0f2e059629f8b9e8227023408985730a6a2e7a089c11325ae2e8a089c0ff0f2e059207fc08d01fe2e7408981658a622e7a089c8791f62296207fc6950a7e2e7c43c85650b6208c415e816481a31d3c0088748815303fc07640a781ea150c5f540018722000204ec34921ba0f6c10182b903b9016637f861710a1012e16382ec808b005c0da403f9b1209ca01ad2e9053a4d34a12845109c900863b2816d0226075200cc10b0a6a2bf2008c04500221d1439c872f0042006404e839702e602a41fe81a903460b44053822d007e0dba008c019004201643ca835d06be42541cb82730096451c13a821126663ef40088035034900460b781911f8e0044a2e4059808a0064010872f0e8a0e5c99a805902e5030e35488f281531d8c17e80f1060612b40b9404b84e6451c108910d1f7a250c29540458042012c2d1804505fa0bfc4a1910d0a5501162d1933504e60e5c0118044809700843d0835d1a51007e0e5869a803300841ae804b0f42006406e82c28033007c3978021061a030c3218f6500961cbc010801f061a08541f4801906ae1d1417e9095077a16f403f404b803238d200fc0191c6a008400f835f06ba451c2d3852b0422261a022c21106d1007e00c802106be1cbc00f85a704e5007e3b180a920e20e5c14e82ff003e0bca00cc0190c8a193432b8275009606c417a4019842e0e6439780210ec6085c17a9335004600643a186430a4a03443ca8211008a41041cb8f6481a300843978217266a1d8c17a80230032149422f873906ae0d7c1ae91470d8e253c0689095077d07f62d781fc842f008439782170a3e0c3210bc5670afe06d43b188d68087066424c402180860082024cf930091040e7c9810284273e4c44a40899f260222107cf9309a9082e7c984b883ff3e4ca5f41619f260582094cf93025107f67c98e0a83f73e4c6bc41f99f26367a0fbcf930af907d67c98b2483e73e4c54c40399f2600e20f8cf9319f107be7c98c6c83cb3e4c67f41e19f2624aa0e9cf9328a107367c9942c83973e4c9bd41c99f264dc20dfcf93183106e67c98752836b3e4c3d141af9f2628320d5cf9316f5069e7c98afe833b3e4c588419b9f262afa0cacf931529064e7c98af683173e4c54441899f2628c20c3cf9314a906167c98c5a82ff3e4c61f417d9f262a820bdcf93176505de7c98c2482d73e4c5a341679f26))) (q (q (ReplayFast.packedGroup 6 0x641dc803b00820af4004808b0aee07ca045c019076e191c01d80070b723ab2020c01907720dd40208004810b155c707407d8e56033203dcbad02a101d60af888280e70854a0b402b83d600aa037c38f00e5019e335806e80c31b8403040658722019a031c677205a233443f8fe7056618bc34d40438756088a01dc0430a7e00ea02ec357026500ee02e806300f6010c379815f00ca00ec13888b71ede01d4a0f93fb050e01f43868d7327da2bb203ec043180e1d9c5d5820d15e901d6021815f0de609c445b8539296a010c0af8bb104322bf201dc0430cca0174032806300f601d49fd9397050e1d9c01d81d11746269c598406580ca010c2a18bfe80f707ac03a87630ace507c0b793fb272e1b5c36f807b08d20bdc2d8407b80861bcc2a18b610f220a9c5d1407597ce010a032c06300861e5c05c906d033215cc793811f0a722bf46248bb116f230343da81211845018e021854314f10176021854317e1012638d877305461294a3d404380c6046c9fd8063008605bc08d4043808604ec024810500ba061410a83bb0235017602e80ef00ea04d409e854d0e220194065407580ea05ac09e805d01de1c442da853101e6010c09d8049020a1c8c9f8857b235a51941cf80fb02521294080810a80eb017429880f30092041403a813d008604ec3728503094a0b3438080ef0e461d8409a854d022a19fc2098c81043e17ec1ab898b10c603441a083bb0845017629880f3008604ec02481050d1e31f408d40498092061402e8c3700c50176085813500ba01f407d8683027a1564386822d0efe23247bf924102d601ec999811b04d2018a03ec11b008652c409d407b843e046c021813b021601eca5880fa80f704f42ac870d0d061dfc4668fe71ffe0ae4021813b0d0604f42ac870d0efe23247bf924102d60b34466827b026e5214065402b8ace00aa03ac1990235010e021806381e614dc0654043854e010a02ec185009314f40654043827a010c08280fb0092061403188cd1196419c837854f0e2a0c4c0d780e51fae060402f810f081604dc78e810b01de089c4c485ff081e0adc063805c80c704140c2854f20e603ea024c0cb008604f408d810500c603ec024816b00ea14dc0794075875e05bca0f80d7026a04dca17805f1195018e2aa855901e6507c09a4049875e21dc38a83af0ef9010e08d8199026a03ec09e80430ae61e5c793810b0f6a03ba021c043023501063ba815f022d00ae0b781d88053036c00dc5370129006638b878b0d26021410a804900320214020871700362a4c09e821518564aec29a8c22803700640208717042a0af40c98af300364aec29a8af0803701045148019810a1c5c3c580190036085420c86932221006e03180290036006402087170f161a4c80c8085005601f403d8f57082601d203ec51903f501ee281801a805741d49158431085e00ac03d904103d901d6606857f150d018e38b80410f161a4c04282151a2100a600d80190e2e1e2c349808520ea08540148049a2220022014c2bd1f2d006e10a90750036056c80c853905d630ea00dc01900821c5c3c586932032021483a8215003606140a28007082600a47a080490bf622d4800889f0c4e1a4c31e82ab055e3b6c7038cf5011501267ad80a30bfa198a014c041010a08540c280070e2e1e2c349863d20ea48ac218842f223e00ac11d875126b6198c2fe86008037010438b878b0d2641d43b0801b223e00a200dc21520ea021480c85450e2e1e2c3398693003601240318757003201043268761094e1bcc29c8075082632045b58f411eb612f426082c50e7a3d2c72386b9041203c417e83eb209633442bf8d6480eb1c5c3c58693203208541758c0a80c71c5c3b085b9075a1d44967887b299e3fc42a1806308262f3a031c4a7118e12f42608f4b1c8e25840c740498036010438b878b0d2640642a28085042a14040038c15094e320200dc0410e2e1e2c349864b010a41d410a87610bf6006c20980291a2217ec38b8749123a1d440518f570e0214e42608e47017a14b46998c3c805310c4680886d1b9e00a43a883030181006e2fd8c15000e17f40518c128033085400c901905d607c200cc0410032001c80c854520ea006c03a80490bf617f4051853f00c501d629f819c8093256431688b480371c5c024823100820064003878b0d2641d43b08aeb00ea2aec380904b01ce1d3400d894f1ce23d0203ac7110b6a050432e84a7142d01260208717042a370c9de9414803340640428215160a00642bf8a2e808340642c28775022e40642c293db0082012429c8a5e80934f6c80c8585010a08543ba8049022e024429a8a9e809301249ed90190b0a1dd408b81c31455012680c858500921dd429a811680d7057c07e4049a032161403e4041a032161438b878b042a0e4c7d490ad0082265406e818c80831c5c3c5864d07260dec81f8085035201ac02085110e2e1e2c1c9864d0c7a130c81f81a905e20a7a020c7170f1619341c986931f5240fc04281a9042a1d243a68e3f237d00c60a883a514dd000e06f8041070a0f2c74c815502be000c01882150b4a3d1c03a80492092058407b811680eb23e41a14031800601041c283cb1c6a3a62001c00901be3764020838507963a640018f4502aa07a40188f4700ea06cc0d68e611cde133c09c8ac313ae31a203ace03051a) (ReplayFast.packedGroup 6 0xc98d85350cba00d204dc003147e28ac98d86610cba2a6c065811a80ff01fc00a40878a6a024203fc12d133101ae07f8002802b00540358011001e000c0af8005072e064400183a502be19742f386f50592087476e851b145500560018011002901ae009801100d60154001809100ef14d455140558122000c0af83a50a6a28fc37a82c9043a4c34385805480d701ac001405d87060112008c0030022016488788b71f4a490402e8a33126601a607f8a2880bb00440018059221e22dc7d292410cba0b2437a815f00d23b740ae816900b901a6001910f116e3e94920839f042a01760488541144901660fc8035801e024200ec3a50aa20872008c0130006057c008801d005e00d45238a390cca179c50f4035800603f403b8a1f1482048c378820d147100be1c18016803b003c008c003007200bc00e88c90f5e00440c5402f8006150c51c401d80260d8c001815f07060e5c00e8005073e1e5c234805d201e40b424f401d8ec60e0c1cb835515b5004e1b183bd0006004c10a80868027000c008801302be51d400e93cf152d007600980030022057ca3a801d01da00d200ec013000600440af94750029004e0098003146a007452b893301fe293a00ec363003a0894527401d802628d4001801d221e22dc7d29241144100761b1801d077a085a00ec63509960d8c03b80db1979004e00980030a86292a00ac5391545004e001801102be51d41cb800508d200d2008c6f30005002e00180ff08d1000e009836301360f0c009802f01c60b2400e838503de045c00183470022002c02c818907ea277c0348545057206540858ddc8017000c1a3801306c600bc0ab4003805e038c08b8013074a0074001800b002a01a40ca859d015a02a437f807e815b1c7478b874d1d6a0b9c25080ad1c8101fe00a801d022e01a40ca859d03de00bc0718013074a000c04d80a901be12846ef8dad07d201fa034c02f01c6045c4d38012802b00bc071801d0026045c02c80150ea216740a540158026007401780e3070a045c06b8091002a269c0ca818906d6106c38585450aa205247b08122802b0164009801d005e038c1c28117170a0654386801480b3004c00e802f01c6045c1c280dd02921c2c00ac36b0311002e01780e3003a07bc3b180030e3a01646b4833d002a002c19d86eb0f9602a421280c10c0d016600e802f050a0a5c07181ef0ec6000c38e809b0dfe0314054806900b21674212813300a20cfa062c6ff022e004c1d2801d03de1d8c001871d0dde002c07b874a805f0e5c00ec01306c607bc001871d013600740718357018a04c200ec013022e0b8400e83a5005d0076009836303de004400e402f824e0b84009836303de000c08b81f702fa468c86d8dad126a00bc0ca81e71fb905f6009836305c207dc00281170db202a406b80910312106c1b5854f0aa21c2c0ca812301e20522054c09b002607bc08b80df0152052e4d38194824f004c1b1809b078503de2e581488027052c001940303dd000e0098003016609440be406d8cbe1c3c1d4900f119a21fc33b83d70d35004e1c98003800603dc08b81870e1e0ea4001900f029623347f3818103ee062400981271d1201b432d93a08303026c08b870f0752403c4688845119619dc165930907b6420c34c834701c617ec3808de502d601b402f81948007061c0a582cb022e1c3c00190e70311000e0c3814b0596026c1e081170752060415c83d3030a000c18f80d7104a0244465905110ee40b4091854f029203c40ca41818296061c08b83a90e1e06243429405119a3f9c7ff821f0301061610f80f70303039c093403b9b4e00ea02dc69500b5006634a801880d301a401d40c3818600ea02cc05900750006000803a82f3088401d409d813a00ea00bc017007502c6058803a8103020401d400f801e00ea03bc077007505ae34a820e82b3077401d406780ce00ea0abc6950415055634a81fe828310b401d413f94a200ea09ec30f007504ee34a82a88273519c01d41378d2a510a09ac6a5007504ce2c6803a82531a5470b412186fa00ea067c0cf0075047e982803a82370d3c01d41158cfa00ea087c2350075042e147803a820b108401d41018caa00ea07ec2e9007503ee3de803a81ef1a540e440f3a5ae00ea078c881007503be3aa803a81cf08e401d40e58c2e00ea06fc69503690376306803a81b71e5401d40d78f4200ea068c6b700750336354803a81971a2c01d40c78cd600ea060c623007502f6247803a81730afc01d408b8a722bea025c04b07260e6c0f8404b8116057c02587a10421022e6df83b9027e0ed40ac839f04ee012c0b682471e563ab40cd82c50dc21bac06483490116003c0a1408b839a05042c9855120a21854466810d0f6e3d44205865503a613fc2bc81f0809736fc99783930076012c1da839f04a2022c051c1a70a6e0322045c15f01162b2429d8ac481174c4c37a8abd0a762ae2025c019076a0e7c01d813f15a2057c0b6932f15821bd467d8f9b072622f40ef881f287e012a02dc05b011603fc0c4408b803228ca02dc0191466006402d8a330aaa28a202dca2b1452153c2ac8091254e048a020c2db00b5006600c80b9008205e41c98dc326da1e1410380c90a7a050a020c019017207c200cc0190f2e01049de808680831dd49de8116803302e40208019077200ec88b80908083)) (q (ReplayFast.packedGroup 6 0x962a7855516b600ac5ac401b809e00d4027808d0036032401b809907521c3c3bd88c91efe232c41288cd1fce009422a87b10222012200dc01b028e152c2a78068809f02540648025006e02641d4870f2392232c41282051092012610f8052804b006c01b877501be00040248039009e02340649079057a4cbc36c86e1001204a401980250e95012601b80990cee0e141cb809521060af406440378eea006c01b80df01920af42408008806f000401b94b5011900de0248767006e269c04a4049806e025400d8147296a0234024870b010603c406480d90aa2106a024d4b5011a00dc081809506d6032201bc01b037e0e5c3ba838300ba425400b8005009e023200dc001006e1d9c01180a10aaa0124046870d0036026406486850eee233446588c910fe41bc7bf9241012a0b341cb83571fca39cc02882bd003d014638084ab00a2035c08a85cc80a30b3438e835701ae0d0426b904a8093006c0058098806f03240248095027a006c04c8001024a15b4a5a808d02064c541b583470e16143497980832186396c01b4049872e032400d8099027a0124046826f0762019415e804f0e5243b41ed83df00020d1c0ef81250ada274428680d315f101263ba94b507220144037401b86261c3c1d4801b0ece009c050806500c603642ab80492861018e00d8767000215b4057808300d603241d48227057a018a035c01b027a1d9a032c6770d0602f406c401b8752000401180a1003605b403582cb0119006e0328001004602842aa831307521c3c06c8683003650c2032c0010626008c0508555290602f433b807100ca0252038c31306920b1c1d4870d0eea1d648d5861511920434000802303d602842aa84ab003627ec2b880470cde01ac40d81d50eca09dc3b6406b82ba05b41b9808c803701243b384ab119202641d4870f0eb2036422d8085001e057400d8065012a27ec0238f1d21d2020a032c8c91efe233443f88cb01320ea43878397265a0234165804f00be416c984804704da45ba00dc0990e1e1d9c25583a901b202140ae88c911961904032809500363c64046805f008d019632080990e1e1d644fd80471cf6447c65540499196209446687b701320ea4387850d0092025416382050642087c086806501b2116c035856d000101aea1484f680cb14342b4902926ce020c2528108809304f4286871b119a21fc46487750e02012406c85690452122c0b591830bf63c640e58696809304f4254850d204602641d4870f08b6012404680b30596013c2b68631097e0e5c79a405381ce020a027c36302be040c027806b01320194744808300a60322032c0992356233443f81cb00c901ae0af804f013246ac46488cb0e1e0b2c1b181030bf6379402385b30dee017c9a780698ece028438d84410001013e1b1810302be0e147f282030436072c023804f139621d444f8065a6c60322027c36302061c041d2877502be17ec02791ab201e0264386835702d61d9a027c3630206057c2fd87751196013c050800102de03a4011876701be017c4c58098809f1bdc2d9836302061dd43ac815f070a146425480010112013c04c82cb0e1e426a027c1d70cee034c380851920f63f941ab81070406086c0e580470b6601942fd85fd02d6020c027808f0bda03244d780d880cb1bdc33b85c880b7035402a401b81321c3c13b84a90eb63a94756801b058a1bec2f8883f008e1134041405182ea09f442e403f8e9a02043a740238ace008a01cc0df000900ae01185670001008e01c8023004f4fec000402384e6008c013805b000205bc0ea918f017606940d08071072e00fa013c00100b609a40328023004e0534971812b00a205bc015852b192e0cd432b8201046601a4a1540658002016c13485b100464b8c0158001038214ac32b85290dd609a40138c970f2e019419a8201046636b4034c30513a1019615383be80b7507c000405983b6000202ac1390001013e3b385430a6e05da022c0f30afe0002016c19f11f200b201cc1eb000100d69978000802b05c49ae4011a77a0002005c27726960002001c08d03862b72000c0590002002c00c81550006057c002839300150006001815f002200541d580010dea180c3868068800300541d58001143d005600880030027057c37989f4802300040358011002a004c3868a3c802b000c32e815f0dea443c31b88bf0e1a21fc00a40138cee000c32e815f02ca004600583ab00b5002e0018001002228dc88788bf10fe19749ce801104610006008800100b2002c53580130dca0d5c0fc80910f2e21e496740138022000402c800302be004c5318281117e21fc04682310cf60af48b8401380220004524938d002200040098e8914c9004e008800100b2014c118400b802200040358a5d0e1a1dd402c800302be1bcc027863680030004001815f07220014234800b002642543b28065016a047454686f30e1a18dc1cf916113c500569ce8a288027003c000c00302be000400c80df03c9004608e8013006a0054008800302be029c1d2800b151a1bcc3868637001d004e01a80910022000c03b8015006a0044009800300aa03fc0224035802a1e5c01c4015802a004c008807f00e60e7c001815f000a0e5c391809b006a287c054800f010d02a60e18002806b004400a80130e46000c0af8005072e01fc039839f013600d429d8a24806b) (q (ReplayFast.packedGroup 6 0x1a14000800504de000c0b382cb206a3fcc00b88cd1196056c7f3882501ce087c0214003801609bc1b18a6f0756001401781f5000e058c41b89a706d6053c385815b02020bbc0a2800b14de000c94780ef290a198a000c00b00120d8c56b800d0002004453781430026056c00a8167002f089c165868504de40b47f988cd11963f9c4128042802b002c537815b028609bc1b18ad7205a23247bf800706ae0b3469685cd025d004e005817f000a000406e8a6f01e206e4073821f0f62059c082810f06020514080868506c651fc02388cd02c63f9c380835727563ffc5c284df05720f62008c00b002a362a006c00d0013002403d400d800a00340088013002b022c48086650005004e0a781e102861c343bb826f069a23240b18f7f20b6005c0b3401186c600140fa815f002e053c0f0814302ce1ec410f80e7044e056a006c997001700140064009800a003c008800b0726001400080671b7e41e437580090026005405881cf003a249405f86eb0dc21b6413b817107261d94052804116960fb4077813f007e030c92c92e8802b0014005800120f200240098dbf00ce4cbc0b68277072605e400a8a01005a463c0ea8e770622098c0ac40158dd600540ac801d26d2039403e40158dc21b640338277072605e4063876501a2033405c809326d20e740104013872636fc0de81fd00790026005800120f236fc9978393001206f401e8b8f00650026002800100ce05b4063800b20f21b8499780cf21c2463c03080e70dd61b6413b876500120754058801d0b721d244928a0124b2230c09a8158801309dc1c98179102600740904005800a0002003c16312ca0542002c007000a009c00c801314dd00160138019006200149978008800b00c40138019000a00260b1802300510016002803b004e006400a83a5003600ac0138019029e1c3480788cd10fe00ec00380df001205fc001865f26de1a6401a85fb28d6387448e91371aa1006e1d28023005605dc001870d201e233485a88cb072e197c34c85fb1bca00dc822805f04063f940d5401582a2008c00a40058062009c00c8039000a0056015817a800b00640138031007200a402280270276005409b80490a1a025c38d83a5003200c401c84cb0cee00ec001809f279a007c32f80051dfa226c7b791ab201a1b1402b801b00490126070850d0e3608ac6669134802b011426483970e36143400a4045804e00640188039005605fa01cc023095a52840b1871b061900c6013800700320b8402294b50092008c0b08151006200e449a8d63029d012602294b50cee00ec0138019005605ec0bf89a705920e1c0f581770ada1ca4092850d034e430c15a83712071011e170815103ea06e416483f50285011602280270032059c011802b0355011633b803b23560ea41a4908311a221141f0806d000500ee15e80270032050c15e80190046028a00dc39706aa0b3422e80270032006c0c9813b024a14341ab80eb068604646964025804a06aa01bc663004601e201ac145004603e2015c5370005009e29e8002804b155c0a9401d82da0e4c0b8932f26ba068a00dc04b046100662a18002802b02dc11489d08027000c011853701e9001e00d8013000e0162009c12d0035001622b845901f1000e00080050006075c00a87670b0a03cc0098005000600640eb40158006004c00281d7002a006e0008019838e447200ac001000600140eb80150076023200ac003000a075c0e28003000a075c06d800301b200140eb8045014212ac3ad801301f602641d0871501e603f402380c90f6a020c073821f009a050404a4013800600140eb805b0001000e0028003002614fc5fa40138002000c00280232759000e001800d80aa01140df4003800200640e380030cf2003401186f300ea0af429f8ae2801b016c0df4005800200141538005265e005400988d1108a232c40f8005003a0ed41cf800d0036078c0af86f5013a044c5ad4015800a00741da800d03d605b43ba8393265e41e40d180d70dc200540b94013800a00741da839f001a012c0099035205a00945af876701e204f424e401d9b7e0012009c00520ae012a006c001000a00341d5804a801b0034000854500361bcc002803500260e4c0c14013800a006c0af9313296a2d62006c01300350016000801d000a023400d877503d6009c3b381250ada1bcc09e92f30cee19749f5800d073e25540ae815f0d92521a013c01d001e023400d865d0cee1c3464f401d811a0e94002801d0ece00ac00d808d004e087411b4027803614fc00e8767011a006c0138bef205a23242ba8037165d009e2a28005088e11840138be0806f0014015c383037d007600e802b0a8a15542a78bcf17c232dc000402b80360014386877b119a42d4046821d003a08dc265801b059a0d5c00b8397277214fc1aa8fe517da2f3c101933f0bf6285410993aa803b006c046942f11921ebc23a801b011a00142ac821d099614fc00b8b2e800b0014046801b003a26940158b2f0a7e006a015c005011a006c00e89a5006a00ac59640358a72006a00ec005011a2c6c00d89330ece00745ad813d0cba1714562401d803624cc3b3801d0a6a2d547c28b58800b023400d8775072e00dc002815f0072047c05586610069001601b808d0036001432e8034800b006c1cb815f01ae001201bc08d045e006a01ac9011589) (ReplayFast.packedGroup 0 0x8005001d000601380190002000c15381508007002c53781430756)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32998 : (runProg 6 (evenMask 217) (s32998,get4 s32998 0) p32998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,Z4692,Z859,Z859⟩,⟨Z1741,(R Z5707 u102 102),Z1741,Z1741⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1104 86),(R Z5004 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u104 Z2010 104),Z5982,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2819 53),Z7434,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4194 u87 87),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1329,(R Z5291 u87 87),Z1329,Z1329⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7670,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z640,Z4396,Z640,Z640⟩,⟨Z1498,Z5490,Z1498,Z1498⟩,⟨Z2444,(R Z6568 u64 64),Z2444,Z2444⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R Z4922 u15 15) u87 87),Z922,Z922⟩,⟨Z1799,Z5789,Z1799,Z1799⟩,⟨(R u124 Z2709 124),Z7087,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3829,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1125 86),(R Z5034 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u104 Z2081 104),Z6050,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2890,Z7490,Z2890,Z2890⟩⟩,⟨⟨Z532,(R Z4246 u87 87),Z532,Z532⟩,⟨Z1364,Z5326,Z1364,Z1364⟩,⟨Z2334,Z6370,Z2334,Z2334⟩,⟨(R u121 Z3037 121),Z7734,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4490 u102 102),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1554 32),(R Z5527 u102 102),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2487,Z6682,Z2487,Z2487⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3615,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u87 87),(R Z4946 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1848 68),Z5822,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R Z7144 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨(R u86 Z1224 86),(R Z5207 u87 87),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6130,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z2917 57),Z7568,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4291,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1391,Z5406,Z1391,Z1391⟩,⟨(R u46 Z2362 46),Z6442,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3095 124),(R Z7781 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z743,Z4592,Z743,Z743⟩,⟨(R Z1602 u96 96),Z5576,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2573,Z6796,Z2573,Z2573⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),(R Z4972 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),Z5855,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),(R Z7264 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4058 u15 15),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1288,(R (R Z5250 u87 87) u102 102),Z1288,Z1288⟩,⟨Z2221,Z6202,Z2221,Z2221⟩,⟨(R u121 Z2938 121),Z7634,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4350,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R Z5450 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2428,Z6498,Z2428,Z2428⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u32 Z777 32),Z4644,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5680 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,(R Z6900 u64 64),Z2623,Z2623⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u22 22),Z4706,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5724,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2693,(R Z7030 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z202 65),Z3789,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1110 86),(R Z5010 u15 15),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2029,Z5998,Z2029,Z2029⟩,⟨(R u117 Z2833 117),Z7444,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4210 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R Z5297 u87 87),Z1336,Z1336⟩,⟨(R Z2267 u60 60),Z6318,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2999,(R Z7686 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z651,Z4404,Z651,Z651⟩,⟨(R u32 Z1504 32),Z5495,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2448,Z6602,Z2448,Z2448⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R (R Z4928 u15 15) u87 87),Z938,Z938⟩,⟨Z1813,Z5797,Z1813,Z1813⟩,⟨(R u53 Z2722 53),Z7109,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3837,Z281,Z281⟩,⟨Z1132,(R Z5042 u15 15),Z1132,Z1132⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6074,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2894,(R Z7511 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z541,Z4254,Z541,Z541⟩,⟨Z1372,Z5339,Z1372,Z1372⟩,⟨(R Z2344 u110 110),Z6394,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3041 121),(R Z7740 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4505 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1560 32),Z5551,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u104 Z2497 104),(R Z6710 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R Z4952 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5828,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2743 117),(R Z7166 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3882,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R Z5214 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2160 42),Z6142,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2922 57),Z7579,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),Z5414,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2403,Z6454,Z2403,Z2403⟩,⟨(R u124 Z3099 124),(R Z7796 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z747,Z4604,Z747,Z747⟩,⟨(R u32 Z1608 32),Z5586,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2582,(R Z6805 u64 64),Z2582,Z2582⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3729,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z4977 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1929 46),Z5862,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2781 117),(R Z7342 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4076 u15 15) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R Z5261 u87 87),Z1305,Z1305⟩,⟨Z2225,Z6226,Z2225,Z2225⟩,⟨(R u121 Z2943 121),Z7641,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4364,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1453,Z5462,Z1453,Z1453⟩,⟨Z2432,Z6526,Z2432,Z2432⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z786 78),Z4654,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1692 65),(R Z5685 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6938,Z2646,Z2646⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z895 86),Z4715,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1777,Z5731,Z1777,Z1777⟩,⟨Z2699,Z7044,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1116 86),(R Z5024 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z2065 104),Z6018,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2844 117),Z7450,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4224 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1340,(R Z5305 u87 87),Z1340,Z1340⟩,⟨(R u124 Z2278 124),Z6342,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3013 57),Z7694,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4416,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z5502,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2453,(R Z6626 u64 64),Z2453,Z2453⟩,Z3263⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z945,(R (R Z4935 u15 15) u87 87),Z945,Z945⟩,⟨Z1817,Z5802,Z1817,Z1817⟩,⟨(R u53 Z2726 53),Z7119,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3861,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1146,(R Z5050 u15 15),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z6098 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z7522,Z2898,Z2898⟩⟩,⟨⟨Z546,(R Z4265 u102 102),Z546,Z546⟩,⟨Z1377,(R Z5359 u102 102),Z1377,Z1377⟩,⟨(R u46 (R u42 Z2349 42) 46),Z6406,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u124 Z3086 124),Z7751,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z735,(R Z4510 u102 102),Z735,Z735⟩,⟨Z1568,Z5562,Z1568,Z1568⟩,⟨(R Z2503 u110 110),Z6734,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3333⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3649,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z986 4),(R Z4958 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5837,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2748 117),Z7192,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3886,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R Z5221 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6163,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R Z7596 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4314,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),Z5425,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2409,Z6474,Z2409,Z2409⟩,⟨(R u124 Z3103 124),(R Z7816 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z751,Z4620,Z751,Z751⟩,⟨(R u32 Z1614 32),(R Z5661 u102 102),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2598,(R Z6838 u64 64),Z2598,Z2598⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3750,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),(R (R Z4994 u15 15) u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7403,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4098 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,(R Z5277 u87 87),Z1313,Z1313⟩,⟨Z2234,Z6242,Z2234,Z2234⟩,⟨(R u57 Z2951 57),(R Z7651 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4374 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1471,Z5480,Z1471,Z1471⟩,⟨Z2436,Z6538,Z2436,Z2436⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z809 u96 96),Z4668,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1703 65),(R Z5689 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6968,Z2660,Z2660⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3543,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z903 86),Z4729,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1789,Z5737,Z1789,Z1789⟩,⟨Z2704,(R Z7081 u64 64),Z2704,Z2704⟩⟩,⟨⟨Z225,Z3823,Z225,Z225⟩,⟨(R u86 Z1121 86),(R Z5029 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6034,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2881 u64 64),(R Z7460 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z525,(R Z4234 u87 87),Z525,Z525⟩,⟨Z1347,(R Z5312 u87 87),Z1347,Z1347⟩,⟨Z2295,Z6354,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7711 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4481 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u86 Z1544 86),(R Z5521 u102 102),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2461,Z6646,Z2461,Z2461⟩,Z3298⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u87 87),(R (R Z4940 u15 15) u102 102),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1828 4),Z5817,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7135,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z329,Z3874,Z329,Z329⟩,⟨Z1182,(R (R Z5196 u87 87) u102 102),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6114,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u104 Z2904 104),(R Z7545 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u4 Z555 4),Z4284,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,Z5399,Z1387,Z1387⟩,⟨(R u46 (R u42 Z2354 42) 46),Z6418,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u124 Z3091 124),(R Z7767 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z739,Z4545,Z739,Z739⟩,⟨Z1595,Z5570,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6767,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3683,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R Z4967 u15 15) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5846,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),Z7250,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3966,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z5233 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,⟨(R u121 Z2934 121),Z7605,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4338,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1429 124),(R Z5446 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2418,(R Z6490 u64 64),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7831 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z755,Z4630,Z755,Z755⟩,⟨(R u32 Z1623 32),(R Z5675 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2610,(R Z6855 u64 64),Z2610,Z2610⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4998 u15 15) u102 102),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 Z2005 104),Z5970,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2809 53),Z7424,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4113 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5284 u87 87),Z1322,Z1322⟩,⟨Z2238,Z6266,Z2238,Z2238⟩,⟨(R u57 Z2955 57),(R Z7659 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4386,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1490,Z5484,Z1490,Z1490⟩,⟨Z2440,Z6550,Z2440,Z2440⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z845 65),Z4685,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1723 42),(R Z5696 u102 102),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2665,(R Z6981 u64 64),Z2665,Z2665⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,Z4701,Z864,Z864⟩,⟨(R (R Z1760 u102 102) u106 106),Z5717,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),(R Z7008 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1105 86),(R Z5005 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u104 Z2012 104),Z5986,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2820 53),Z7435,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4196 u87 87),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1330,(R Z5293 u87 87),Z1330,Z1330⟩,⟨(R u42 Z2243 42),Z6302,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2977 121),(R Z7672 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z641,Z4398,Z641,Z641⟩,⟨Z1499,Z5492,Z1499,Z1499⟩,⟨Z2445,Z6570,Z2445,Z2445⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z928,(R (R Z4923 u15 15) u87 87),Z928,Z928⟩,⟨Z1802,Z5792,Z1802,Z1802⟩,⟨(R u124 Z2710 124),Z7088,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3830,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1126 86),(R Z5035 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6054,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2891 104),Z7492,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z535,(R Z4248 u87 87),Z535,Z535⟩,⟨Z1368,(R Z5328 u102 102),Z1368,Z1368⟩,⟨Z2336,Z6374,Z2336,Z2336⟩,⟨(R u121 Z3038 121),Z7736,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4493 u102 102),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1555 32),(R Z5528 u102 102),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u104 Z2488 104),(R Z6686 u64 64),(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3617,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R Z4948 u15 15),Z970,Z970⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5823,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2740 117),Z7150,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5208 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u42 Z2151 42),Z6134,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2918 57),Z7575,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4294,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1392,Z5407,Z1392,Z1392⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z6446 u64 64),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u124 Z3096 124),Z7788,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z744,Z4596,Z744,Z744⟩,⟨(R (R Z1603 u87 87) u96 96),Z5579,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2576,Z6798,Z2576,Z2576⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),(R Z4973 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1914 117),Z5856,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R Z7277 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,(R Z4060 u15 15),Z387,Z387⟩,⟨Z1299,(R (R Z5251 u87 87) u102 102),Z1299,Z1299⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨(R u121 Z2939 121),Z7635,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4352,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,(R Z5452 u102 102),Z1447,Z1447⟩,⟨Z2429,Z6502,Z2429,Z2429⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u32 Z778 32),Z4648,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1659,(R Z5681 u102 102),Z1659,Z1659⟩,⟨Z2634,Z6910,Z2634,Z2634⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),Z4708,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1765,Z5725,Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z7036 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3792,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1113 86),(R Z5011 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u104 Z2061 104),Z5999,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2834 117),Z7445,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4218 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z5298 u87 87),Z1337,Z1337⟩,⟨Z2273,Z6322,Z2273,Z2273⟩,⟨(R u57 Z3010 57),(R Z7687 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4406,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1507,Z5497,Z1507,Z1507⟩,⟨Z2449,Z6610,Z2449,Z2449⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z4929 u15 15) u87 87),Z940,Z940⟩,⟨Z1814,Z5798,Z1814,Z1814⟩,⟨(R u53 Z2723 53),Z7110,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z297,Z3839,Z297,Z297⟩,⟨Z1134,(R Z5045 u15 15),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6082,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2895 104),Z7513,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z543,Z4257,Z543,Z543⟩,⟨Z1373,(R Z5354 u102 102),Z1373,Z1373⟩,⟨(R Z2345 u110 110),(R Z6398 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3083 124),Z7743,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z732,(R Z4506 u102 102),Z732,Z732⟩,⟨(R u32 Z1562 32),Z5555,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u104 Z2498 104),(R Z6712 u64 64),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4954 u15 15) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5830,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7171 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3883,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R Z5216 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6150,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z7580,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4308,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1399 32),Z5417,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2404,Z6458,Z2404,Z2404⟩,⟨(R u124 Z3100 124),(R Z7802 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z748,Z4613,Z748,Z748⟩,⟨(R u32 Z1609 32),(R Z5654 u102 102),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2583,(R Z6828 u64 64),Z2583,Z2583⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3732,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4978 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),Z5864,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7353,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4080 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,(R Z5263 u87 87),Z1310,Z1310⟩,⟨Z2228,(R Z6232 u64 64),Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R Z7642 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4366,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1468,Z5474,Z1468,Z1468⟩,⟨Z2433,(R Z6530 u64 64),Z2433,Z2433⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z788 78),Z4656,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1694 65),(R Z5686 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2649,(R Z6945 u64 64),Z2649,Z2649⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z897 86),Z4716,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,Z5732,Z1782,Z1782⟩,⟨(R u124 Z2700 124),Z7071,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3801,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1118 86),(R Z5025 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z2066 104),Z6022,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2846 117),(R Z7452 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4226 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1341,(R Z5306 u87 87),Z1341,Z1341⟩,⟨(R u124 Z2285 124),(R Z6346 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z3014 57),(R Z7696 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4418,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5504,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2454,(R Z6628 u64 64),Z2454,Z2454⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z947,(R (R Z4936 u15 15) u87 87),Z947,Z947⟩,⟨Z1818,Z5810,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z7128,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3866,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1151,(R Z5052 u15 15),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z6100 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2899 104),(R Z7530 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4266 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1381,(R Z5361 u102 102),Z1381,Z1381⟩,⟨(R u46 Z2350 46),Z6410,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3088 124),(R Z7753 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z736,(R Z4512 u102 102),Z736,Z736⟩,⟨Z1571,Z5564,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6740,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z4960 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5841,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2749 117),(R Z7201 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3910,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5223 u87 87) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,(R Z6166 u64 64),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7597,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4321 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1422,Z5430,Z1422,Z1422⟩,⟨Z2412,Z6482,Z2412,Z2412⟩,⟨(R u124 Z3104 124),(R Z7817 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z752,Z4624,Z752,Z752⟩,⟨(R u32 Z1617 32),(R Z5672 u102 102),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,Z6840,Z2602,Z2602⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R (R Z4995 u15 15) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1998 u40 40),Z5958,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2806,(R Z7410 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z424 65),(R Z4100 u15 15),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z5278 u87 87),Z1316,Z1316⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7652,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4376 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1473,Z5481,Z1473,Z1473⟩,⟨Z2437,Z6539,Z2437,Z2437⟩,(R Z3209 u110 110)⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨Z1706,(R Z5691 u102 102),Z1706,Z1706⟩,⟨Z2661,(R Z6970 u64 64),Z2661,Z2661⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),Z4730,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1790,Z5738,Z1790,Z1790⟩,⟨Z2705,Z7082,Z2705,Z2705⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨(R u86 Z1122 86),(R Z5030 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6038,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7467 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z526,(R Z4236 u87 87),Z526,Z526⟩,⟨Z1349,(R Z5315 u102 102),Z1349,Z1349⟩,⟨(R u46 Z2299 46),Z6358,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7731 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4484 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1545 78),(R Z5523 u102 102),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2467 46),(R Z6650 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z966 u87 87),(R Z4941 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1833 4),Z5818,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z7136 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3875,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u32 Z1187 32),(R Z5197 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u42 Z2145 42),Z6118,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u104 Z2905 104),Z7559,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u4 Z557 4),Z4286,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,Z5401,Z1388,Z1388⟩,⟨(R u46 Z2356 46),Z6422,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3092 124),(R Z7768 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z740,Z4546,Z740,Z740⟩,⟨Z1598,Z5571,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6785,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z4968 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5848,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2754 53),Z7252,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3967,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1279 121),(R Z5234 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2216,Z6182,Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R Z7617 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z595,Z4342,Z595,Z595⟩,⟨(R u124 Z1430 124),(R Z5447 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2423 u15 15),(R Z6491 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7832 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z756,Z4632,Z756,Z756⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5676 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2611,Z6856,Z2611,Z2611⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R (R Z5000 u15 15) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2007 104),Z5974,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2810 53),Z7425,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4114 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z5285 u87 87),Z1325,Z1325⟩,⟨Z2239,Z6282,Z2239,Z2239⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7662,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z637,Z4388,Z637,Z637⟩,⟨Z1495,Z5486,Z1495,Z1495⟩,⟨Z2441,Z6562,Z2441,Z2441⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1726 42),(R Z5700 u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2666,(R Z6991 u64 64),Z2666,Z2666⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z4702,Z873,Z873⟩,⟨(R Z1762 u106 106),Z5718,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2691 u60 60),(R Z7015 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u1 Z182 1),Z3786,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1107 86),(R Z5006 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 Z2013 104),Z5990,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2821 53),Z7441,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4198 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,(R Z5294 u87 87),Z1331,Z1331⟩,⟨Z2247,Z6306,Z2247,Z2247⟩,⟨(R u121 Z2979 121),Z7679,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z644,Z4400,Z644,Z644⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨Z2446,Z6582,Z2446,Z2446⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R (R (R Z4925 u15 15) u87 87) u102 102),Z930,Z930⟩,⟨Z1803,Z5794,Z1803,Z1803⟩,⟨Z2715,Z7093,Z2715,Z2715⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3833,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1127 86),(R Z5040 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨Z2892,Z7494,Z2892,Z2892⟩⟩,⟨⟨Z538,(R Z4250 u87 87),Z538,Z538⟩,⟨Z1369,Z5333,Z1369,Z1369⟩,⟨Z2339,Z6382,Z2339,Z2339⟩,⟨(R u121 Z3039 121),Z7738,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4497 u102 102),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z5530 u102 102),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u104 Z2489 104),(R Z6688 u64 64),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R Z4950 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5826,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7151 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R (R Z5210 u87 87) u102 102),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6138,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u57 Z2920 57),Z7576,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4298,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1393,Z5411,Z1393,Z1393⟩,⟨Z2401,(R Z6448 u64 64),Z2401,Z2401⟩,⟨(R u124 Z3097 124),(R Z7790 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z745,Z4600,Z745,Z745⟩,⟨(R (R Z1604 u87 87) u96 96),Z5582,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2579,Z6799,Z2579,Z2579⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),(R Z4974 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1917 117),Z5858,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z7291 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4068 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R (R Z5256 u87 87) u102 102),Z1300,Z1300⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨(R u121 Z2941 121),Z7638,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4361,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1450,(R Z5453 u102 102),Z1450,Z1450⟩,⟨Z2430,Z6506,Z2430,Z2430⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4650,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5682 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R Z6916 u64 64),Z2635,Z2635⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z888,Z4713,Z888,Z888⟩,⟨Z1770,Z5728,Z1770,Z1770⟩,⟨(R u124 Z2697 124),Z7038,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3794,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1114 86),(R Z5021 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u104 Z2062 104),Z6002,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2835 117),Z7446,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z493,(R Z4220 u87 87),Z493,Z493⟩,⟨Z1338,(R Z5301 u87 87),Z1338,Z1338⟩,⟨(R u124 Z2274 124),Z6330,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3011 57),Z7688,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4413,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1513 32),Z5498,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2450,Z6618,Z2450,Z2450⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z4932 u15 15) u87 87),Z941,Z941⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7113,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3841,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1135,(R Z5047 u15 15),Z1135,Z1135⟩,⟨(R u121 Z2121 121),Z6090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2896,Z7520,Z2896,Z2896⟩⟩,⟨⟨Z544,Z4258,Z544,Z544⟩,⟨Z1374,(R Z5355 u102 102),Z1374,Z1374⟩,⟨(R Z2346 u110 110),(R Z6400 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3084 124),(R Z7747 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z733,(R Z4508 u102 102),Z733,Z733⟩,⟨Z1564,Z5559,Z1564,Z1564⟩,⟨Z2499,Z6723,Z2499,Z2499⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R Z4955 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5831,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),(R Z7172 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),(R Z5217 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,Z6158,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z7586,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z5419 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2406,Z6462,Z2406,Z2406⟩,⟨(R u124 Z3101 124),Z7809,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z749,Z4614,Z749,Z749⟩,⟨(R u32 Z1611 32),(R Z5655 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2584,Z6831,Z2584,Z2584⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R (R Z4991 u15 15) u102 102),Z1023,Z1023⟩,⟨(R Z1947 u40 40),Z5868,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2784 117),(R Z7361 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4088 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R Z5264 u87 87),Z1311,Z1311⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R u121 Z2945 121),Z7647,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4368,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1469,Z5475,Z1469,Z1469⟩,⟨Z2434,(R Z6532 u64 64),Z2434,Z2434⟩,Z3206⟩,⟨⟨(R u78 Z797 78),Z4660,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1698 65),(R Z5687 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z6958 u64 64),Z2658,Z2658⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,Z4718,Z899,Z899⟩,⟨Z1787,Z5734,Z1787,Z1787⟩,⟨(R u124 Z2701 124),Z7074,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3803,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1119 86),(R Z5027 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2073 104),(R Z6026 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,Z7456,Z2859,Z2859⟩⟩,⟨⟨Z517,(R Z4228 u87 87),Z517,Z517⟩,⟨Z1344,(R Z5308 u87 87),Z1344,Z1344⟩,⟨(R u124 Z2287 124),(R Z6348 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u57 Z3015 57),Z7697,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4420,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),Z5505,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2455 46),Z6634,(R u46 Z2455 46),(R u46 Z2455 46)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R Z4937 u15 15),Z952,Z952⟩,⟨(R u4 Z1822 4),Z5812,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z7129,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z322,Z3868,Z322,Z322⟩,⟨Z1153,(R Z5053 u15 15),Z1153,Z1153⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2902 104),(R Z7538 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u4 Z551 4),Z4270,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1384,Z5390,Z1384,Z1384⟩,⟨(R u46 Z2351 46),Z6412,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3089 124),Z7760,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z737,Z4524,Z737,Z737⟩,⟨Z1591,Z5567,Z1591,Z1591⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6746,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4964 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5842,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7237 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z3926 u102 102),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u121 Z1274 121),(R Z5226 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6170,Z2210,Z2210⟩,⟨(R u121 Z2932 121),Z7602,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4322 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1423,(R Z5443 u102 102),Z1423,Z1423⟩,⟨Z2413,Z6486,Z2413,Z2413⟩,⟨Z3105,Z7824,Z3105,Z3105⟩⟩,⟨⟨Z753,Z4626,Z753,Z753⟩,⟨(R u32 Z1618 32),(R Z5673 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2607,(R Z6847 u64 64),Z2607,Z2607⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3757,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4996 u15 15) u102 102),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2001 u40 40),Z5962,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2807 53),(R Z7422 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4104 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z5281 u87 87),Z1317,Z1317⟩,⟨Z2236,Z6258,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z7655,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4378,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,Z5482,Z1476,Z1476⟩,⟨Z2438,Z6542,Z2438,Z2438⟩,Z3211⟩,⟨⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5692 u102 102),Z1712,Z1712⟩,⟨Z2662,Z6972,Z2662,Z2662⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,Z4732,Z914,Z914⟩,⟨Z1793,Z5748,Z1793,Z1793⟩,⟨(R u124 Z2706 124),Z7085,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3827,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1123 86),(R Z5031 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6042,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7482 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z529,(R Z4238 u87 87),Z529,Z529⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨Z2321,Z6362,Z2321,Z2321⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7732 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4488 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5524 u102 102),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6652 u64 64),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,(R Z4943 u15 15),Z967,Z967⟩,⟨(R u4 Z1834 4),Z5819,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z7137,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u87 87),Z3876,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u32 Z1191 32),(R Z5200 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6122,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z2907,(R Z7560 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z560 4),Z4288,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,Z5402,Z1389,Z1389⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6430,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R u124 Z3093 124),Z7771,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z741,Z4548,Z741,Z741⟩,⟨(R (R Z1600 u87 87) u96 96),Z5572,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6791,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3686,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4970 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1909 117),Z5849,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2755 53),Z7254,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4054 u15 15) u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5247 u87 87) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6186,Z2219,Z2219⟩,⟨(R u121 Z2936 121),(R Z7626 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z599,Z4344,Z599,Z599⟩,⟨(R u124 Z1435 124),(R Z5448 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2425 u15 15),(R Z6492 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7847 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z757,Z4641,Z757,Z757⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5678 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2613,Z6876,Z2613,Z2613⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R (R Z5001 u15 15) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2008 104),Z5975,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2817 53),Z7431,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,(R Z4116 u15 15),Z436,Z436⟩,⟨Z1326,(R Z5288 u87 87),Z1326,Z1326⟩,⟨Z2240,Z6286,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7664,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z638,Z4392,Z638,Z638⟩,⟨Z1496,Z5487,Z1496,Z1496⟩,⟨Z2442,Z6564,Z2442,Z2442⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1729 42),(R Z5703 u102 102),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2667,Z6992,Z2667,Z2667⟩,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3495,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,Z4704,Z879,Z879⟩,⟨(R (R Z1763 u102 102) u106 106),Z5721,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2692 u60 60),(R Z7021 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u1 Z186 1),Z3787,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1108 86),(R Z5008 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2021,Z5994,Z2021,Z2021⟩,⟨(R u53 Z2822 53),(R Z7443 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4206 u87 87) u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,(R Z5296 u87 87),Z1335,Z1335⟩,⟨(R u42 Z2253 42),Z6310,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2981 121),(R Z7681 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z645,Z4402,Z645,Z645⟩,⟨(R u32 Z1501 32),Z5494,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2447,(R Z6598 u64 64),Z2447,Z2447⟩,Z3256⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R (R Z4926 u15 15) u87 87),Z935,Z935⟩,⟨Z1808,Z5795,Z1808,Z1808⟩,⟨(R u53 Z2721 53),(R Z7094 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3835,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1128 86),(R Z5041 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6070,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u104 Z2893 104),Z7496,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z540,(R Z4252 u87 87),Z540,Z540⟩,⟨Z1370,Z5334,Z1370,Z1370⟩,⟨(R Z2342 u110 110),Z6390,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 Z3040 121),Z7739,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4498 u102 102),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1558 32),(R Z5531 u102 102),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2490,Z6702,Z2490,Z2490⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R Z4951 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5827,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R Z7157 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R Z5211 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 (R u42 Z2155 42) 46),Z6139,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,⟨(R u57 Z2921 57),(R Z7577 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4305,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5413,Z1394,Z1394⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,⟨(R u124 Z3098 124),(R Z7795 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z746,Z4602,Z746,Z746⟩,⟨(R u32 Z1607 32),Z5583,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,Z6804,Z2581,Z2581⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3727,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z4975 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1919 u102 102),Z5859,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2780 117),Z7297,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4074 u15 15) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R (R Z5257 u87 87) u102 102),Z1302,Z1302⟩,⟨Z2224,Z6222,Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z7640,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4362,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1452,Z5458,Z1452,Z1452⟩,⟨Z2431,Z6522,Z2431,Z2431⟩,Z3158⟩,⟨⟨(R u78 Z785 78),Z4652,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),(R Z5683 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6936,Z2639,Z2639⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z891 86),Z4714,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨Z2698,Z7042,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z208 65),Z3795,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1115 86),(R Z5022 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z2064 104),Z6010,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2843 117),Z7448,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z503,(R Z4222 u87 87),Z503,Z503⟩,⟨Z1339,(R Z5302 u87 87),Z1339,Z1339⟩,⟨(R u124 Z2276 124),Z6338,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3012 57),Z7692,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4414,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 Z1531 86),Z5501,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2452,Z6622,Z2452,Z2452⟩,Z3261⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z942,(R (R Z4933 u15 15) u87 87),Z942,Z942⟩,⟨Z1816,Z5801,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7117 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3854,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1137,(R Z5049 u15 15),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2897 104),(R Z7521 u64 64),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z545,Z4260,Z545,Z545⟩,⟨Z1375,(R Z5356 u102 102),Z1375,Z1375⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨(R u124 Z3085 124),Z7749,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z734,(R Z4509 u102 102),Z734,Z734⟩,⟨Z1566,Z5561,Z1566,Z1566⟩,⟨(R u104 Z2500 104),(R Z6730 u64 64),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z4957 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5833,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2747 117),Z7191,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3885,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z5220 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,Z6162,Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R Z7587 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4312,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),Z5420,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2407,Z6466,Z2407,Z2407⟩,⟨(R u124 Z3102 124),(R Z7811 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z750,Z4616,Z750,Z750⟩,⟨(R u32 Z1612 32),(R Z5656 u102 102),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,Z6837,Z2585,Z2585⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R Z4993 u15 15) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7369 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4092 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1312,(R Z5266 u87 87),Z1312,Z1312⟩,⟨Z2233,Z6238,Z2233,Z2233⟩,⟨Z2946,Z7649,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z629 78),(R Z4373 u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1470,Z5476,Z1470,Z1470⟩,⟨Z2435,Z6534,Z2435,Z2435⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z799 78),Z4666,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1700 65),(R Z5688 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6961,Z2659,Z2659⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z901 86),Z4720,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1788,Z5736,Z1788,Z1788⟩,⟨(R u124 Z2703 124),Z7080,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1120 86),(R Z5028 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u104 Z2076 104),Z6030,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7458,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4230 u87 87),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1346,(R Z5309 u87 87),Z1346,Z1346⟩,⟨(R Z2290 u106 106),Z6350,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7704 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4480 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5508,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u46 Z2458 46),Z6642,(R u46 Z2458 46),(R u46 Z2458 46)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,(R Z4938 u15 15),Z958,Z958⟩,⟨(R u4 Z1827 4),Z5816,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7132,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3873,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1155,(R Z5056 u15 15),Z1155,Z1155⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2903,Z7544,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z554 4),Z4278,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨(R u46 (R u42 Z2353 42) 46),Z6414,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u124 Z3090 124),(R Z7762 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z738,Z4528,Z738,Z738⟩,⟨Z1592,Z5568,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6756,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4965 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z5845,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),Z7248,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3954,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),(R Z5228 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6174,Z2212,Z2212⟩,⟨(R u121 Z2933 121),(R Z7604 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4324 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u124 Z1424 124),(R Z5445 u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2415,(R Z6489 u64 64),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7826 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z754,Z4628,Z754,Z754⟩,⟨(R u32 Z1620 32),(R Z5674 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2608,Z6848,Z2608,Z2608⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4997 u15 15) u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 Z2004 104),Z5966,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2808 53),Z7423,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4108 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5283 u87 87),Z1320,Z1320⟩,⟨Z2237,Z6262,Z2237,Z2237⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7657,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4380,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1485,Z5483,Z1485,Z1485⟩,⟨Z2439,Z6544,Z2439,Z2439⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z840 65),Z4676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1720 42),(R Z5694 u102 102),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2663,Z6979,Z2663,Z2663⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R Z4921 u15 15) u87 87),Z917,Z917⟩,⟨Z1797,Z5752,Z1797,Z1797⟩,⟨(R u124 Z2707 124),Z7086,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3828,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1124 86),(R Z5032 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6046,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7487 u64 64),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z531,(R Z4245 u87 87),Z531,Z531⟩,⟨Z1363,Z5322,Z1363,Z1363⟩,⟨Z2332,Z6366,Z2332,Z2332⟩,⟨(R u121 Z3036 121),Z7733,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4489 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1553,(R Z5525 u102 102),Z1553,Z1553⟩,⟨(R u104 Z2485 104),Z6678,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3304⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3614,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z968 u87 87),(R Z4944 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1838 4),Z5821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),Z7140,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u87 87),Z3877,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u86 Z1221 86),(R Z5206 u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u46 (R u42 Z2148 42) 46),Z6126,(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,⟨(R u57 Z2914 57),Z7567,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨(R u46 (R u42 Z2360 42) 46),Z6438,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u124 Z3094 124),(R Z7775 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z742,Z4550,Z742,Z742⟩,⟨(R (R Z1601 u87 87) u96 96),Z5575,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2560,Z6793,Z2560,Z2560⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3710,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R Z4971 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1911 117),Z5852,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2756 53),(R Z7256 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4056 u15 15) u87 87),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1282,(R (R Z5249 u87 87) u102 102),Z1282,Z1282⟩,⟨Z2220,Z6194,Z2220,Z2220⟩,⟨(R u121 Z2937 121),(R Z7632 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,Z4346,Z619,Z619⟩,⟨(R u124 Z1436 124),(R Z5449 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2426 u15 15),Z6494,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7848 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z758,Z4642,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5679 u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2622,Z6887,Z2622,Z2622⟩,Z3417⟩⟩,⟨⟨⟨Z175,Z3778,Z175,Z175⟩,⟨(R u86 Z1103 86),(R Z5003 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 Z2009 104),Z5978,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2818 53),(R Z7433 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,(R Z4190 u87 87),Z440,Z440⟩,⟨Z1328,(R Z5290 u87 87),Z1328,Z1328⟩,⟨Z2241,Z6294,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7666 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z639,Z4394,Z639,Z639⟩,⟨Z1497,Z5488,Z1497,Z1497⟩,⟨Z2443,(R Z6566 u64 64),Z2443,Z2443⟩,Z3237⟩,⟨⟨(R u65 Z854 65),Z4690,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1735,(R Z5704 u102 102),Z1735,Z1735⟩,⟨Z2669,(R Z7000 u64 64),Z2669,Z2669⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32998 ok32998)
