import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s39541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7674692308155511570480) (lf 90117)) (node (lf 8486322024707362447494) (lf 11677630510) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 98531217821732469624815622) (lf 138001461231642) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1153043559927758862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3391835) (lf 8191291220809935880252) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 139650191573046) (lf 105015105872015) (lf 105015105872015)) (node (lf 936861435992506508) (lf 1022420481854636088) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501005) (lf 1153009475603660822) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801122323) (lf 918833288956182580) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 1135033558256894036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 140753059471464) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007251) (lf 8191183115727181119514) (lf 2007251) (lf 2007251))) (node (node (lf 12684796045) (lf 1026938371845161046) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029082) (lf 1022398488803180558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070935) (lf 5682272792713718054926) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529118) (lf 8560226086891635212320) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597575) (lf 3473719) (lf 1153030368069730352) (lf 1597575)) (node (lf 15637749927) (lf 9298239972726016966702) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 1022435873407041568) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 7674584206371291693076) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 3424615) (lf 122058542137436) (lf 1155085)) (node (lf 132503030849681) (lf 9298185936127558189114) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040845455) (lf 1022435875286089788) (lf 16040845455) (lf 16040845455)) (node (lf 8523735087) (lf 8191183113528157863958) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 1080963975053443126) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 1153003977374351372) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566517) (lf 1153035864151556122) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375530511) (lf 1135026961187028999) (lf 6375530511) (lf 6375530511)) (node (lf 139100906021045) (lf 1022439170734014478) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755921) (lf 6493974567954688507918) (lf 17248755921) (lf 17248755921)) (node (lf 141304291885296) (lf 792723700545093668) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 122887) (lf 3490115) (lf 972881985465417784) (lf 122887)) (node (lf 12550758539) (lf 12080283700) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 124805576359972) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 7969840197942238478356) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3539313) (lf 1153049061109858372) (lf 5435957263)) (node (lf 12148170915) (lf 117661435084876) (lf 12148170915) (lf 12148170915)) (node (lf 16174948557) (lf 1022425980218163268) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 891795195766030358) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 1135009369000722437) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651925142) (lf 9298194966416557129828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549287205854838808) (lf 6789194529629104635916) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783975) (lf 7674638256163890004000) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476983971) (lf 1144040758115811430) (lf 11476983971) (lf 11476983971)) (node (lf 3825606689) (lf 1022425976996937748) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 6789194530728616263694) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 936838888621211684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3178833) (lf 972878680756518968) (lf 598057)) (node (lf 11142049619144025096206) (lf 139650057355316) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 51132458688525) (lf 1022420481317765168) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958091) (lf 6789095455934860443670) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3506557) (lf 1044953867785830488) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 9372081008709192351820) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586627) (lf 1130522267685158992) (lf 6107586627) (lf 6107586627)) (node (lf 9445818464106941382832) (lf 1153009475872096282) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111123) (lf 117656804573268) (lf 14698111123) (lf 14698111123)) (node (lf 833265998702641304) (lf 1022399588180606988) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126021967331868874) (lf 846753701934104588) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050675347516) (lf 8191201133424225517600) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 30239724216359) (lf 17046757502) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042054213) (lf 124807321665558) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 846754801445732366) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 1153024869840420902) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3359023) (lf 8560136023695180660784) (lf 286731)) (node (lf 3288670247) (lf 8855401021365870575662) (lf 3288670247) (lf 3288670247)) (node (lf 15503794375) (lf 124804905271322) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153003977911222292) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3539291) (lf 999902477678247996) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 112162668904506) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062963875027648652) (lf 1022424879901212728) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980517101) (lf 6789194535126662774806) (lf 16980517101) (lf 16980517101))) (node (node (lf 83418980840614172431630340) (lf 1035926879402246196) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424645268) (lf 17046683732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 639588119074684940) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023635) (lf 1153024869035114522) (lf 2023635) (lf 2023635))) (node (node (lf 103364831690892) (lf 14362386518) (lf 103364831690892) (lf 103364831690892)) (node (lf 1548349) (lf 1022407284896333838) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 6936651389728249266190) (lf 17114587351) (lf 17114587351)) (node (lf 141304358887615) (lf 999887084515459104) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1153040263674527792) (lf 1335443)) (node (lf 12416589993) (lf 9372080992216517935150) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 1044959918857977888) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388489) (lf 855780696156143636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758505101) (lf 3260777) (lf 140753059168360) (lf 13758505101)) (node (lf 131953275027600) (lf 138550948364346) (lf 131953275027600) (lf 131953275027600)) (node (lf 1071978771065159822) (lf 1044959920737026108) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194287) (lf 8191201127926667378710) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8486529214475047567450) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 6789122472035066576908) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 140747823874074) (lf 16980549861) (lf 16980549861))) (node (node (lf 1288081172219478030) (lf 1035953267681312868) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 105015911309487) (lf 1022399588717477908) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752388292816) (lf 7674566188674247294990) (lf 140752388292816) (lf 140752388292816)) (node (lf 3252619) (lf 855785095276462116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1171591) (lf 3260741) (lf 140750240546872) (lf 1171591)) (node (lf 4093992973) (lf 117659824472116) (lf 4093992973) (lf 4093992973)) (node (lf 13758980291) (lf 1022413883576811558) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 999903580813770772) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3506547) (lf 8560262136579375169606) (lf 3288604689)) (node (lf 12282388627) (lf 119860458373196) (lf 12282388627) (lf 12282388627)) (node (lf 1974481) (lf 1022439174357893188) (lf 1974481) (lf 1974481)) (node (lf 132507191877809) (lf 972859989058846742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393365) (lf 1144016568389681159) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 792710506405560332) (lf 119311374549144) (lf 119311374549144)) (node (lf 16577781943) (lf 8560081971703559094304) (lf 16577781943) (lf 16577781943))) (node (node (lf 6778331173) (lf 16107217008) (lf 6778331173) (lf 6778331173)) (node (lf 175925618933792) (lf 124804502618132) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076773038304280644) (lf 792711605917188110) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 1153043561404153892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3342673) (lf 140749837140024) (lf 1384583)) (node (lf 11142328842871013425166) (lf 8043699250522946633782) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 51132458639373) (lf 1022425978875985968) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056395) (lf 8191048005539336503318) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3408255) (lf 140752387293276) (lf 1812127763)) (node (lf 101716973740197) (lf 14362001492) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 140752723771472) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 6789194537325686030362) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 131950455947348) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104750433446281258) (lf 1022408384273760268) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 9224371956382669815962) (lf 999903580276899852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 104464342810656) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88859811120682653817520134) (lf 98967723868206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1022435872735952918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 999903580411117582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522847) (lf 6936804530807277813808) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 104465416552496) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 8855419035764380090414) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 792721501991600160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 6493974571253223391252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3514795) (lf 1153043563014766652) (lf 11476770955)) (node (lf 7583703087) (lf 12482936890) (lf 7583703087) (lf 7583703087)) (node (lf 14966988999) (lf 138001058070584) (lf 14966988999) (lf 14966988999)) (node (lf 16980484301) (lf 8191147084731138834454) (lf 16980484301) (lf 16980484301))) (node (node (lf 810731505810817156) (lf 12080701492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 9371927891819419615318) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 7231790286609372577804) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056371) (lf 104463940157466) (lf 2056371) (lf 2056371))) (node (node (lf 2214813711) (lf 1144031962022789206) (lf 2214813711) (lf 2214813711)) (node (lf 4094124085) (lf 1022420479036063758) (lf 4094124085) (lf 4094124085)) (node (lf 17114587355) (lf 1153003977508569102) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 1153043561135718432) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106501) (lf 3506491) (lf 1153049059767681072) (lf 106501)) (node (lf 1400875) (lf 9297996781644673400884) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1022418281489170468) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 855785094202720276) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 1153030369411907652) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 981896874993287244) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418129) (lf 124807858864198) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089199) (lf 972881983183716374) (lf 2089199) (lf 2089199))) (node (node (lf 5972893719) (lf 918836587491065914) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 9298194960918998990938) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 8560009903114404757516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 6493992592248802672672) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 15301927012) (lf 1319065) (lf 1319065)) (node (lf 105015844192430) (lf 1022407285298987028) (lf 105015844192430) (lf 105015844192430)) (node (lf 140751985574048) (lf 1153009475066789902) (lf 140751985574048) (lf 140751985574048)) (node (lf 3449251) (lf 828752497564123172) (lf 3449251) (lf 3449251)))) (node (node (node (lf 139271) (lf 3227975) (lf 8191237175415384080440) (lf 139271)) (node (lf 4093943821) (lf 8486529193584326639668) (lf 4093943821) (lf 4093943821)) (node (lf 1794251) (lf 1022424878693253158) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 1153035863748902932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3449251) (lf 1153049061244076102) (lf 10805715087)) (node (lf 1482805) (lf 125358016593996) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1022431477910601798) (lf 14027432081) (lf 14027432081)) (node (lf 141303419314385) (lf 8560289131788860375062) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139161) (lf 981896878013235276) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 138553901154406) (lf 3825639465) (lf 3825639465)) (node (lf 51133398212635) (lf 855785093665849356) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007707) (lf 7674674284960909033504) (lf 1007707) (lf 1007707))) (node (node (lf 125906229469349) (lf 1144046255673950320) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 140754333892628) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 855785093800067086) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162383) (lf 8560081975002093977638) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3424599) (lf 972881985733853244) (lf 1384581)) (node (lf 97318524477583) (lf 117659958689846) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 1130522265537675312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 6789122477532624715798) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3539327) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 1080983764853276756) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 1044959922616074328) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 8191147086930162090010) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 1106004) (lf 10805797005) (lf 10805797005)) (node (lf 11585104749883086422042) (lf 1022424876948422668) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 68725718556749) (lf 8191291194421656813580) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975676) (lf 7674728328156437577760) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 127005875314855) (lf 102266258800686) (lf 127005875314855) (lf 127005875314855)) (node (lf 918844288368394372) (lf 140752723296278) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 1153030365788028942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227941) (lf 7969822198936891752496) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 7674728336952530599984) (lf 1597573)) (node (lf 7046897705) (lf 9371972905825460846638) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 124807321747488) (lf 5973286983) (lf 5973286983)) (node (lf 108807456308923179341512744) (lf 8560009907512451268628) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3457381) (lf 114361960726608) (lf 13624270987)) (node (lf 401425) (lf 9298122885732774887482) (lf 401425) (lf 401425)) (node (lf 14966939847) (lf 1022424880169648188) (lf 14966939847) (lf 14966939847)) (node (lf 8523751535) (lf 7305739397988488773654) (lf 8523751535) (lf 8523751535))) (node (node (lf 118207768879251) (lf 1144013269854748679) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512781245968695318) (lf 9371972927815693402198) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110881943) (lf 855766401967898636) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 1153029267081691162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375612431) (lf 14630469637) (lf 6375612431) (lf 6375612431)) (node (lf 8389107765) (lf 1022431474152505358) (lf 8389107765) (lf 8389107765)) (node (lf 14967054497) (lf 855768601125404686) (lf 14967054497) (lf 14967054497)) (node (lf 9408965512754617893054) (lf 6789194542823244169252) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3408193) (lf 846777891189915704) (lf 1155205)) (node (lf 11745452195) (lf 112162266251316) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1022431475628900388) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 828743701471100948) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3408241) (lf 1153040265016705092) (lf 1187857)) (node (lf 3691405347) (lf 13690896460) (lf 3691405347) (lf 3691405347)) (node (lf 1513271052884082704) (lf 124809469476958) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 62129856913489) (lf 7674728322658879438870) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825475609) (lf 12482723845) (lf 3825475609) (lf 3825475609)) (node (lf 135802505322647) (lf 138553095848026) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 7231862344203410636812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 6936768493214165762080) (lf 7986798679) (lf 7986798679))) (node (node (lf 87650737709102135901454371) (lf 15435874309) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139650796011694) (lf 1022418280415428628) (lf 139650796011694) (lf 139650796011694)) (node (lf 811075) (lf 6789149494732342476814) (lf 811075) (lf 811075)) (node (lf 3383707) (lf 7674692301558441803812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3375437) (lf 1153030368606601272) (lf 335889)) (node (lf 11068532865973654683660) (lf 9371981916323250487348) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1679437) (lf 124805710577702) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 1153043560330412052) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3391869) (lf 140751447752784) (lf 11879456909)) (node (lf 33538930286613) (lf 9298239989218691383372) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 1022439174492110918) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014928) (lf 6789122479731647971354) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6107389979) (lf 13691314252) (lf 6107389979) (lf 6107389979)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584816600607743361050) (lf 7969822179145682452492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056411) (lf 8560118000500578123808) (lf 2056411) (lf 2056411))) (node (node (lf 1026919682161262724) (lf 16912539772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8338874188302428700867) (lf 1022408384944848918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 8191183109130111352846) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227925) (lf 8560118003799113007142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646737) (lf 3277145) (lf 8191237177614407335996) (lf 1646737)) (node (lf 131403519221903) (lf 125356540198966) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 1022439173015715888) (lf 114912724033677) (lf 114912724033677)) (node (lf 925805) (lf 7969714098252183502870) (lf 925805) (lf 925805))) (node (node (lf 12013756563) (lf 1135002772669693998) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 15301640276) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 138004279394396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395718072385586) (lf 7305739400187512029210) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845197) (lf 139647037456468) (lf 12684845197) (lf 12684845197)) (node (lf 105015911276715) (lf 124803965747212) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 1153049057351761932) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 8560181050895361425440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005875364007) (lf 8855355985369596788782) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 1022413882771505178) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 1153040261392826382) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260711) (lf 1153022671488221232) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 7969840213335401267248) (lf 286725)) (node (lf 8486322024707295297670) (lf 1135002771931168814) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858438) (lf 1022424877887946778) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8781695141208057757862) (lf 1153049057485979662) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 3440987) (lf 1153035866433257532) (lf 1138699)) (node (lf 131404458745999) (lf 9372080996614564446262) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 1130506872911527992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1024109) (lf 855775198732140566) (lf 1024109) (lf 1024109))) (node (node (lf 46732801155093) (lf 963869285229969460) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 16107044948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317923927) (lf 5903597691702104670220) (lf 65427317923927) (lf 65427317923927)) (node (lf 2007219) (lf 8560117997202043240474) (lf 2007219) (lf 2007219))) (node (node (lf 846764701211852940) (lf 1035945571099918422) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150619963546) (lf 1022399588314824718) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 5903633721598635327502) (lf 1827035) (lf 1827035)) (node (lf 141304358953199) (lf 1153035864554209312) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3522871) (lf 936845485690978352) (lf 1204363)) (node (lf 11879653541) (lf 9372026949020989390894) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 124805307924512) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 738671708923527188) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5167521805) (lf 3457383) (lf 127556100358236) (lf 5167521805)) (node (lf 97318457376912) (lf 126456320278586) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071978771065159878) (lf 124807186972732) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194343) (lf 8560117995003019984918) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026202252887867526) (lf 12214255621) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 6789095450437302304780) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852564565) (lf 972862188082102298) (lf 7852564565) (lf 7852564565))) (node (node (lf 1288081172622163990) (lf 1135026961925505114) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 16980091067) (lf 1044959917650018318) (lf 16980091067) (lf 16980091067)) (node (lf 14564335777) (lf 6789122473134578204686) (lf 14564335777) (lf 14564335777)) (node (lf 3162371) (lf 8191147092427720228900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3178821) (lf 104465953423416) (lf 188423)) (node (lf 837765199679471754) (lf 1135006070466052148) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107521091) (lf 137999715893284) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 846758099980615700) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3359091) (lf 7969930297422576746566) (lf 2214731789)) (node (lf 12148170899) (lf 8412697194487219961932) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 1022431477776384068) (lf 14027432081) (lf 14027432081)) (node (lf 13577312604388730732592) (lf 936831192039817238) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393367) (lf 1135009369000722439) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 9371981942711529554020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549287205720621080) (lf 6936768482219049484300) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 17114783959) (lf 7969786161343779700768) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013854883) (lf 1144040757645852679) (lf 12013854883) (lf 12013854883)) (node (lf 175925887434800) (lf 1130512368053829652) (lf 175925887434800) (lf 175925887434800)) (node (lf 1859747) (lf 6936768483318561112078) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 999889283538714660) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 8191327247407931654200) (lf 79791760605869320014184452)) (node (lf 11142328842871013457958) (lf 9372080995515052818484) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 51132727140421) (lf 1130506872374657072) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958059) (lf 855768601662275606) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3539325) (lf 140751984623704) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 981902372551442516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 124808529150032) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 6789140494130157486106) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 119855693643860) (lf 12550627467) (lf 12550627467)) (node (lf 101717040758936) (lf 1022401787203895308) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126021967331868826) (lf 1153024868095590412) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14020088513050675216444) (lf 1153024869437767712) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 56628540203047) (lf 1144052852743716988) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 1022424877619511318) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 8191201123528620867598) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277079) (lf 104464745463846) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3408175) (lf 1153024870511509552) (lf 548875)) (node (lf 3825541159) (lf 117659421818926) (lf 3825541159) (lf 3825541159)) (node (lf 14430036163) (lf 1044959918455324698) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 6789095454835348815892) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 3195229) (lf 1044938474623041596) (lf 1812062219)) (node (lf 8781505959233624260750) (lf 9298077849736501100602) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 1022431476971077688) (lf 14027415751) (lf 14027415751)) (node (lf 16175177933) (lf 6936768487716607623190) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981059645284720644) (lf 12080021509) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1499191) (lf 1144052852273938516) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1152999579327774732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 882809990904578074) (lf 2023603) (lf 2023603))) (node (node (lf 103364428988556) (lf 14362402902) (lf 103364428988556) (lf 103364428988556)) (node (lf 4094124085) (lf 1022408384407977998) (lf 4094124085) (lf 4094124085)) (node (lf 2089183) (lf 855766402102116366) (lf 2089183) (lf 2089183)) (node (lf 141304358756543) (lf 1044923081460252704) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3391803) (lf 999895880608481328) (lf 1597587)) (node (lf 15637815465) (lf 100067638165556) (lf 15637815465) (lf 15637815465)) (node (lf 14027399367) (lf 140752723378208) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388457) (lf 792714904452071444) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 3309929) (lf 7674737355146901635140) (lf 918813498284261508)) (node (lf 1080961229026295952) (lf 139650460008506) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1071978771065127054) (lf 140752723607612) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 1153024868766679062) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 1135007170716205110) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669479) (lf 125358956118106) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 7231844329804901122060) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549813) (lf 8560289133987883630618) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 15301640197) (lf 1318945) (lf 1318945)) (node (lf 140200551866551) (lf 1130485979774369812) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060287901856) (lf 7969714093854136991758) (lf 122060287901856) (lf 122060287901856)) (node (lf 3293443) (lf 7231952429390097743908) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3342661) (lf 7674728341350577111096) (lf 1237127)) (node (lf 4094042149) (lf 119858847760436) (lf 4094042149) (lf 4094042149)) (node (lf 14698520779) (lf 1022418281623388198) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 8191237155624174780436) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3539315) (lf 999907975236386886) (lf 5436088337)) (node (lf 12550824099) (lf 9298140910026889052236) (lf 12550824099) (lf 12550824099)) (node (lf 1712273) (lf 1044959921273897028) (lf 1712273) (lf 1712273)) (node (lf 141303419347177) (lf 1153040261929697302) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563877013) (lf 112159246417996) (lf 14563877013) (lf 14563877013)) (node (lf 3825655861) (lf 139653278580836) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 8191147079233580695564) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1153018272367902752) (lf 16577650871) (lf 16577650871))) (node (node (lf 6778429477) (lf 16107044871) (lf 6778429477) (lf 6778429477)) (node (lf 1597507) (lf 1022439171136667668) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8191147080333092323342) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 6789194543922755797030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3424597) (lf 8560289150480558047288) (lf 1646727)) (node (lf 105015240155307) (lf 8486421108292781178934) (lf 105015240155307) (lf 105015240155307)) (node (lf 59929625468941) (lf 1022431476434206768) (lf 59929625468941) (lf 59929625468941)) (node (lf 2056363) (lf 8559982887014198624278) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 3441023) (lf 140753058463836) (lf 10134659219)) (node (lf 101716973740181) (lf 1135024762163740756) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569875) (lf 124809066020952) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 6936768489915630878746) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 688133) (lf 120409073868939) (lf 120409073868939)) (node (lf 11585104750433446281242) (lf 1022413881831981068) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398294605) (lf 140750240186380) (lf 51133398294605) (lf 51133398294605)) (node (lf 139104664527037) (lf 999903581619077152) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88859811120685952419553286) (lf 9297969756748374245422) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115943860034904068) (lf 124804636835862) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65427989127207) (lf 140750240202766) (lf 65427989127207) (lf 65427989127207)) (node (lf 3359011) (lf 855785096081768496) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 999903582692818992) (lf 1138821)) (node (lf 7046766629) (lf 119858445107246) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1022413883174158368) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 6789122476433113088020) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3375461) (lf 1153049060572987452) (lf 13624254603)) (node (lf 7583703087) (lf 1135009369000935482) (lf 7583703087) (lf 7583703087)) (node (lf 16040730823) (lf 1044959920468590648) (lf 16040730823) (lf 16040730823)) (node (lf 1135039063399366860) (lf 1153018271696814102) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1237015) (lf 1135006071204577332) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 8486529212276024311894) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 666609716838957068) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 999903581216423962) (lf 1859795) (lf 1859795))) (node (node (lf 6375612443) (lf 1144031961552699399) (lf 6375612443) (lf 6375612443)) (node (lf 68723570860085) (lf 124807321600014) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114587351) (lf 5903651735997144842254) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 1153049058693939232) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 172037) (lf 3522875) (lf 855787295641927736) (lf 172037)) (node (lf 385067) (lf 9371783757939645825076) (lf 385067) (lf 385067)) (node (lf 14564270277) (lf 1022420480512458788) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 7231952420594004721684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745239183) (lf 3539307) (lf 8191291225207982391364) (lf 11745239183)) (node (lf 3959857203) (lf 1026932871938080844) (lf 3959857203) (lf 3959857203)) (node (lf 1513271052884082760) (lf 124808529952848) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114718383) (lf 104463671722006) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 102263507550266) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 131956025983066) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1153009474932572172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 738678305993293856) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319057) (lf 1135032459483644004) (lf 1319057) (lf 1319057)) (node (lf 1144019321196298414) (lf 1022408384810631188) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859683) (lf 6789140487533087719438) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 1153022670682914852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204807) (lf 3260743) (lf 1153029269094957112) (lf 204807)) (node (lf 11068316686594471133196) (lf 125356405981236) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 1663115) (lf 1022425978204897318) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 1153040261795479572) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3187075) (lf 8560262142076933308496) (lf 11879456911)) (node (lf 31339638579237) (lf 8855473095452583051340) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579089) (lf 1022435875957178438) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419314353) (lf 1153043560464629782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 13690830853) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 139653412798566) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961290) (lf 7231952416195958210572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007675) (lf 7969822190140798730272) (lf 1007675) (lf 1007675))) (node (node (lf 810740302977712260) (lf 16912449541) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13624713411) (lf 1022401787874983958) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 7674674275065304383502) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211535) (lf 1153018272770555942) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3178841) (lf 104466221858876) (lf 1646725)) (node (lf 131403519221927) (lf 9298122883533751631926) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724082829) (lf 96763667775536) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 6936696430122569564182) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 837765197262700590) (lf 10403111059) (lf 10403111059)) (node (lf 134702859493557) (lf 14630469716) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076821) (lf 140752723837016) (lf 51133264076821) (lf 51133264076821)) (node (lf 811091) (lf 1153018271965249562) (lf 811091) (lf 811091))) (node (node (lf 12684894363) (lf 138547525812308) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559979) (lf 1022425976460066828) (lf 105016045559979) (lf 105016045559979)) (node (lf 1567303803656110156) (lf 1153035863212032012) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1153060609606910140) (lf 882793494069411872) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 100617059360931) (lf 9297996778346138517550) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412634141899923931268) (lf 1022405086678351898) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 936826793993306126) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260709) (lf 828759094633889840) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 882802290162434096) (lf 1138823)) (node (lf 11342766245) (lf 126455514972206) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1022424878290599968) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 1153009475469443092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3506533) (lf 999913479236993104) (lf 11476885643)) (node (lf 925745) (lf 119859250413626) (lf 925745) (lf 925745)) (node (lf 13624729743) (lf 1022425979681292348) (lf 13624729743) (lf 13624729743)) (node (lf 7584210991) (lf 7674674279463350894614) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 1144013270459334708) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512781245968597014) (lf 8855473100950141190230) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 135804250415303) (lf 7231799293808627335180) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 891797394789285914) (lf 2007157) (lf 2007157))) (node (node (lf 1812127759) (lf 14630821978) (lf 1812127759) (lf 1812127759)) (node (lf 1024061) (lf 1022435872199081998) (lf 1024061) (lf 1024061)) (node (lf 17248805073) (lf 693632414114856974) (lf 17248805073) (lf 17248805073)) (node (lf 17249067261) (lf 6936768495413189017636) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1220741) (lf 3473729) (lf 8191201146618365050936) (lf 1220741)) (node (lf 12550791339) (lf 9298077846437966217268) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 1130517866685792292) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 1153022669609173012) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3441009) (lf 999906875724759108) (lf 1140973581)) (node (lf 3691405331) (lf 1135019264605585484) (lf 3691405331) (lf 3691405331)) (node (lf 1513271052884049936) (lf 138003609010270) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129454063665) (lf 882787996511272982) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 12483338298) (lf 5972959257) (lf 5972959257)) (node (lf 135801968320663) (lf 139652607492186) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 738667310877016076) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 855780696961450016) (lf 7986798647) (lf 7986798647))) (node (node (lf 11208532131) (lf 15436128358) (lf 11208532131) (lf 11208532131)) (node (lf 4094107697) (lf 1022420479438716948) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 6936723447322287325198) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 846766896073637924) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3457357) (lf 936849883737489464) (lf 598033)) (node (lf 11068532865974057336844) (lf 131953475846196) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 51132727140427) (lf 1044959919260631078) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941675) (lf 1153049057888632852) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3416479) (lf 1153043564356943952) (lf 14026940557)) (node (lf 31339638464533) (lf 9372026965513663807564) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 1044959921408114758) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 855771900465643546) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738707987) (lf 1135019265344110668) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 139654889193596) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 828739303424589836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056379) (lf 1153022670414479392) (lf 2056379) (lf 2056379))) (node (node (lf 1026919682362613892) (lf 17046683653) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1613893) (lf 1022413882503069718) (lf 1613893) (lf 1613893)) (node (lf 134705543946405) (lf 8560117990604973473806) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 1153022670817132582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384601) (lf 3293529) (lf 1153029269363392572) (lf 1384601)) (node (lf 105015105904807) (lf 126456051843126) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323533) (lf 1044959919931719728) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 720658409925640214) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 14161240211) (lf 14161240211)) (node (lf 103915996881045) (lf 1135032458745249876) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 17181728860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023669) (lf 7674674281662374150170) (lf 2023669) (lf 2023669))) (node (node (lf 10805747853) (lf 981902372551442439) (lf 10805747853) (lf 10805747853)) (node (lf 105015911276699) (lf 1022439170599796748) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087639) (lf 6789068429939049660430) (lf 6376087639) (lf 6376087639)) (node (lf 1720444884832141422) (lf 1153030366995988512) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6715398561535624495238) (lf 112161863598126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 999877188910809102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 855787295105056816) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 846773493143404592) (lf 548871)) (node (lf 1384489) (lf 1144009971320127534) (lf 1384489) (lf 1384489)) (node (lf 13490512067) (lf 1022431474957811738) (lf 13490512067) (lf 13490512067)) (node (lf 9076843046387410583718) (lf 855766402504769556) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1006739467) (lf 3473755) (lf 972880879779774524) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 918836584202731578) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062963875027697804) (lf 124807321944120) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 893005) (lf 7305658333195195957270) (lf 893005) (lf 893005))) (node (node (lf 10182836929063844724740) (lf 981883683873701940) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 1144046255204073556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 6493893502061884063756) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056439) (lf 1153022670011826202) (lf 2056439) (lf 2056439))) (node (node (lf 87971266199692) (lf 1080981567373705302) (lf 87971266199692) (lf 87971266199692)) (node (lf 9224218816401005428890) (lf 1022401787338113038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 6493929531958414721038) (lf 17114587355) (lf 17114587355)) (node (lf 141304358953183) (lf 972865486616985632) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1335435) (lf 3178809) (lf 1153035865627951152) (lf 1335435)) (node (lf 12416524453) (lf 138550143057966) (lf 12416524453) (lf 12416524453)) (node (lf 7047094345) (lf 137999447457824) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 6789194534027151147028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3539303) (lf 17181425756) (lf 9887797105876965343236)) (node (lf 131953275027624) (lf 131953878499386) (lf 131953275027624) (lf 131953275027624)) (node (lf 999913480043151502) (lf 138001326506044) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114734831) (lf 1153022669743390742) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870386017198214) (lf 12214902838) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 693631314603229196) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 999883785980575770) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288081172622163982) (lf 1144034161046044762) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 16980091061) (lf 140752723230734) (lf 16980091061) (lf 16980091061)) (node (lf 17248755873) (lf 6936696425724523053070) (lf 17248755873) (lf 17248755873)) (node (lf 3195139) (lf 8560081973902582349860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3195205) (lf 999903583229689912) (lf 319495)) (node (lf 3288686605) (lf 1144013269855010868) (lf 3288686605) (lf 3288686605)) (node (lf 6107521035) (lf 1044959919126413348) (lf 6107521035) (lf 6107521035)) (node (lf 1007727) (lf 1153024868632461332) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3391859) (lf 8560226107782356140102) (lf 3288473613)) (node (lf 12550856883) (lf 8486484170782192386124) (lf 12550856883) (lf 12550856883)) (node (lf 1712329) (lf 1022435875822960708) (lf 1712329) (lf 1712329)) (node (lf 141303419363561) (lf 8191291199919214952470) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 131956697071716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 7231916387398939181068) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 792721501521838112) (lf 17114783927) (lf 17114783927))) (node (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175925887434784) (lf 1022431474555158548) (lf 175925887434784) (lf 175925887434784)) (node (lf 1876069) (lf 855780695753490446) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1044925280483508260) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3244369) (lf 999900278654992440) (lf 1187975)) (node (lf 91277957880799342247591950) (lf 102266795671606) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 124807321878576) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 7674539171474529533974) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3359103) (lf 1153043564893814872) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1026938369496236116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1022439175163199568) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 6936723453919357091866) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 119855827861588) (lf 14698111115) (lf 14698111115)) (node (lf 101716906541208) (lf 1022405085738827788) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331803290) (lf 882809989965053964) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020088513050138345532) (lf 936853186835775520) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88858040197222780681601030) (lf 1144052852273938439) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 1022425977131155478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1153024868229808142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408159) (lf 999903582021730342) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548883) (lf 3440943) (lf 936853187909517360) (lf 548883)) (node (lf 7046766631) (lf 9298122879135705120814) (lf 7046766631) (lf 7046766631)) (node (lf 15503777987) (lf 1022407286104293408) (lf 15503777987) (lf 15503777987)) (node (lf 57731273498697) (lf 855768601528057876) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 3342685) (lf 140750105575484) (lf 9597722763)) (node (lf 1450033) (lf 963872580610719802) (lf 1450033) (lf 1450033)) (node (lf 14966989003) (lf 1022435875017654328) (lf 14966989003) (lf 14966989003)) (node (lf 16980484325) (lf 855780696290361366) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147925139) (lf 12080685108) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 119861129461846) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 6789068428839538032652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 936853186433122330) (lf 2056419) (lf 2056419))) (node (node (lf 103364831641740) (lf 1135024762768031830) (lf 103364831641740) (lf 103364831641740)) (node (lf 499771) (lf 1022413881966198798) (lf 499771) (lf 499771)) (node (lf 14967070935) (lf 675618015605342222) (lf 14967070935) (lf 14967070935)) (node (lf 140204310388927) (lf 140748226527264) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597603) (lf 3440955) (lf 140749300269104) (lf 1597603)) (node (lf 15637881001) (lf 837768492375031860) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 1022408385884373028) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1153018271562596372) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3359083) (lf 7969885260326791331908) (lf 1171471)) (node (lf 131953274978448) (lf 9372080998813587701818) (lf 131953274978448) (lf 131953274978448)) (node (lf 1071978770662473870) (lf 140754334220348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958119) (lf 882809990636142614) (lf 1958119) (lf 1958119))) (node (node (lf 2214797335) (lf 1144014369366392839) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669463) (lf 8855473103149164445786) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 7674566187574735667212) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 1153043560733065242) (lf 16443547829) (lf 16443547829))) (node (node (lf 270361) (lf 15301910628) (lf 270361) (lf 270361)) (node (lf 140200551866543) (lf 1022405086275698708) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752388292768) (lf 720654011879129102) (lf 140752388292768) (lf 140752388292768)) (node (lf 3318163) (lf 7305739405685070168100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 3162439) (lf 7969876246530466807864) (lf 1368199)) (node (lf 3288637453) (lf 9298140896832749518900) (lf 3288637453) (lf 3288637453)) (node (lf 13758980235) (lf 1022420480646676518) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 1153029266679037972) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3252619) (lf 140750776664134) (lf 5436219409)) (node (lf 12550824083) (lf 9371927886321861476428) (lf 12550824083) (lf 12550824083)) (node (lf 14027432137) (lf 140752723673156) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347121) (lf 999881586957320214) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416458905) (lf 963882479369502796) (lf 12416458905) (lf 12416458905)) (node (lf 3825655849) (lf 9372081021903331885156) (lf 3825655849) (lf 3825655849)) (node (lf 52233044189259) (lf 1153018271025725452) (lf 52233044189259) (lf 52233044189259)) (node (lf 1024123) (lf 6936804522011184791584) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 16107233392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1044959918052671508) (lf 4765294659) (lf 4765294659)) (node (lf 107598382910851810972958756) (lf 1153018271159943182) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260685) (lf 6936768496512700645414) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3473749) (lf 1153043562746331192) (lf 1187973)) (node (lf 97318524510351) (lf 112162400469046) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 1130517867491098672) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 1153006177068728342) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 3473791) (lf 1153049062854688862) (lf 10403094675)) (node (lf 103915996995749) (lf 1144031961552699476) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380672499858) (lf 138003205554264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 855780696558796826) (lf 974947) (lf 974947))) (node (node (lf 981886983751221386) (lf 1089620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11585104750433446215706) (lf 1022418279878557708) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718605909) (lf 8191237151226128269324) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 1044939577892864032) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 100617059377319) (lf 9371756733043346669614) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311491) (lf 1022439171270885398) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1153029266276384782) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178789) (lf 7231952435987167510576) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1044939578966605872) (lf 1204357)) (node (lf 3825606697) (lf 9298140893534214635566) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1022418281220735008) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227529) (lf 7674566191972782178324) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3391845) (lf 891820491110137924) (lf 10403045515)) (node (lf 401449) (lf 1144016568389894202) (lf 401449) (lf 401449)) (node (lf 14027382927) (lf 140752723574840) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 6936804516513626652694) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 1144013269854748677) (lf 5838921751) (lf 5838921751)) (node (lf 11437233557518980268054) (lf 125358687682646) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 122610110881991) (lf 8191020978444014092300) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 140750240301082) (lf 1859763) (lf 1859763))) (node (node (lf 2214780943) (lf 1144031962157006934) (lf 2214780943) (lf 2214780943)) (node (lf 8389107771) (lf 1022424877082640398) (lf 8389107771) (lf 8389107771)) (node (lf 14967054545) (lf 6493947546356924235790) (lf 14967054545) (lf 14967054545)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 303109) (lf 3350935) (lf 7674692312553558081592) (lf 303109)) (node (lf 483371) (lf 8043699249423435006004) (lf 483371) (lf 483371)) (node (lf 15638012101) (lf 1022424878559035428) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 7674674278363839266836) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745222795) (lf 3285391) (lf 1153035866970128452) (lf 11745222795)) (node (lf 3557187619) (lf 1035940071327039564) (lf 3557187619) (lf 3557187619)) (node (lf 1513254010118275088) (lf 124809066823768) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1958063) (lf 999903580947988502) (lf 1958063) (lf 1958063))) (node (node (lf 3825410069) (lf 963872583764852794) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 9298239996915272777818) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 6789140486433576091660) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 855775199403229216) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 1144039658604183652) (lf 1335331) (lf 1335331)) (node (lf 139650796044470) (lf 1022413882368851988) (lf 139650796044470) (lf 139650796044470)) (node (lf 827491) (lf 738668410388643854) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 855787294299750436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598023) (lf 3293511) (lf 7969885253729721565240) (lf 598023)) (node (lf 11068532865974057386020) (lf 9371972909123995729972) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 14698504387) (lf 1022435873809694758) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 999880487445692436) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3219847) (lf 999913472794525776) (lf 14026940559)) (node (lf 33538661834773) (lf 126457528238156) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948553) (lf 1130522267014070342) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 1153049058022850582) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6107127827) (lf 13691297868) (lf 6107127827) (lf 6107127827)) (node (lf 11511025036863824265240) (lf 9372081023002843512934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 7305739392490930634764) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072827) (lf 828750298540867616) (lf 2072827) (lf 2072827))) (node (node (lf 1026913085091496068) (lf 16912523388) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14161584323) (lf 1022405086409916438) (lf 14161584323) (lf 14161584323)) (node (lf 134705812644037) (lf 7969822180245194080270) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178773) (lf 855785095410679846) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253521) (lf 3211609) (lf 140750240579644) (lf 1253521)) (node (lf 105015240155279) (lf 119858981978166) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 124806381666352) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 855771900197208086) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 1080959577141149742) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 1135026961187029076) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 124809468690524) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 6936804518712649908250) (lf 811059) (lf 811059))) (node (node (lf 10403094669) (lf 139646903238740) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559963) (lf 1022431474018287628) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846287716436) (lf 999876089399181324) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139548161054703804) (lf 8560172043696106668064) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005338427555) (lf 9371783754641110941742) (lf 127005338427555) (lf 127005338427555)) (node (lf 1026930679425286276) (lf 1022407285701640218) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 1153035863346249742) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162407) (lf 8191183127821809025072) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 8191237171017337569328) (lf 1204359)) (node (lf 11879653543) (lf 9298194936729743179822) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 1022425977802244128) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960348811304) (lf 6936714443421567451156) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13624369291) (lf 3539301) (lf 140751448555600) (lf 13624369291)) (node (lf 7583703057) (lf 9298140900131284402234) (lf 7583703057) (lf 7583703057)) (node (lf 14966939791) (lf 1022431477239513148) (lf 14966939791) (lf 14966939791)) (node (lf 8523735143) (lf 7969822184643240591382) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 837769595309211702) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 126458199326806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 7674521151578461880332) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566565) (lf 936833391063072794) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375563287) (lf 14630469639) (lf 6375563287) (lf 6375563287)) (node (lf 8389107765) (lf 124804099964942) (lf 8389107765) (lf 8389107765)) (node (lf 14966988961) (lf 8191048001141289992206) (lf 14966988961) (lf 14966988961)) (node (lf 17249067249) (lf 855780697229885476) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1351813) (lf 3522881) (lf 1153024871048380472) (lf 1351813)) (node (lf 11745452171) (lf 9371864822732938641460) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 1022435873675477028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007725) (lf 855787293226008596) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3457393) (lf 140750642446404) (lf 2214731791)) (node (lf 12282405043) (lf 1144026463994544204) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 127558584090728) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 8560172038198548529174) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 12482723847) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 9372081016405773746266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603545) (lf 8191093036038052151308) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 7231916398394055458848) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (node (lf 4094107681) (lf 1130506870495608852) (lf 4094107681) (lf 4094107681)) (node (lf 1876195) (lf 747675609643401230) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 1153024869706203172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3490125) (lf 8191291218610912624696) (lf 335897)) (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 140752723427366) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 5903651740395191353366) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3441021) (lf 1153049061915164752) (lf 11879587985)) (node (lf 33538661720085) (lf 138552156323916) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 140752723689542) (lf 6107603027) (lf 6107603027)) (node (lf 8892402629997261095088) (lf 720660608948895770) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738707979) (lf 1144026464464650316) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040857256) (lf 1022395190134030348) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610245066907) (lf 8191183108030599725068) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 855787294031314976) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 1022418280549646358) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 1153022669206519822) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 855787294433968166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3342681) (lf 1153030368875036732) (lf 1646745)) (node (lf 96218744414351) (lf 131953610063926) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 140752723509296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 8191075027137100775446) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 1144009971319816199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1144039658134208596) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 17181925468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056437) (lf 7969822186842263846938) (lf 2056437) (lf 2056437))) (node (node (lf 12684894357) (lf 981902375571374166) (lf 12684894357) (lf 12684894357)) (node (lf 105015911211163) (lf 1044959917515800588) (lf 105015911211163) (lf 105015911211163)) (node (lf 8523604059) (lf 666610816350584846) (lf 8523604059) (lf 8523604059)) (node (lf 1720444884832141406) (lf 936836689597956128) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 8486285992611741450374) (lf 963865983540953134) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 1022420479841370138) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 1044913185855602702) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 7231970450385677025328) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155659) (lf 3522861) (lf 8191201142220318539824) (lf 155659)) (node (lf 2751782949) (lf 8412679163596036030510) (lf 2751782949) (lf 2751782949)) (node (lf 14430052551) (lf 1022435873004388378) (lf 14430052551) (lf 14430052551)) (node (lf 9076870067985174806694) (lf 675621314140225556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812045835) (lf 3490139) (lf 1153040264479834172) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 8043699252721969889338) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062962225558880396) (lf 138001461477432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 8191102048734865047574) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981044251920580612) (lf 1026919680013271092) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 16912449620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 6789041407241773760524) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 846761398515499034) (lf 2023651) (lf 2023651))) (node (node (lf 103364831690900) (lf 14362001413) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227823600260169882) (lf 1022405085873045518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 6789077437138304417806) (lf 1827031) (lf 1827031)) (node (lf 141304358953151) (lf 1153040262600785952) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8191327243009885143088) (lf 1597579)) (node (lf 15637749925) (lf 139649654702126) (lf 15637749925) (lf 15637749925)) (node (lf 7047159881) (lf 1022439171941974048) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 6936768486617095995412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758472331) (lf 3228009) (lf 140752388079710) (lf 13758472331)) (node (lf 1080961229026295952) (lf 9298239979323086733370) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1071971074081079438) (lf 1022439173821022268) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974511) (lf 846759199492243478) (lf 1974511) (lf 1974511))) (node (node (lf 963870385950048390) (lf 12214255623) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 9372081014206750490710) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 6493974566855176880140) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852433461) (lf 1044919782925369370) (lf 7852433461) (lf 7852433461))) (node (node (lf 1288081172622131214) (lf 1035953267547095140) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 138551150198964) (lf 140754333843470) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248690337) (lf 855771899660337166) (lf 17248690337) (lf 17248690337)) (node (lf 3227907) (lf 1153018272636338212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 581639) (lf 3227973) (lf 1044939579503476792) (lf 581639)) (node (lf 2885984269) (lf 8043744285419708792884) (lf 2885984269) (lf 2885984269)) (node (lf 1679563) (lf 140752723410980) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 104463537504276) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3424627) (lf 1153035867104346182) (lf 5435957261)) (node (lf 12282388643) (lf 8855419052257054507084) (lf 12282388643) (lf 12282388643)) (node (lf 16174948553) (lf 124807723843652) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363505) (lf 1153035863883120662) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780629) (lf 1144016568860000314) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 9372026978707803340900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 7674638245168773726220) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 8191147090228696973344) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 16107044869) (lf 1351717) (lf 1351717)) (node (lf 175925887369248) (lf 1022435872601735188) (lf 175925887369248) (lf 175925887369248)) (node (lf 57731139018789) (lf 7674638246268285353998) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 140748494962724) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3260753) (lf 1044936275599786040) (lf 1253511)) (node (lf 11142328842871013457934) (lf 9297996782744185028662) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 51132727140365) (lf 1022424879364341808) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859755) (lf 693636812161368086) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3383707) (lf 1044957166320730204) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 1080981565829988436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 1044959922079203408) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 855775199000576026) (lf 958563) (lf 958563))) (node (node (lf 14698373275) (lf 125353251864660) (lf 14698373275) (lf 14698373275)) (node (lf 1531963) (lf 1022407284762116108) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 104463000633356) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852565098911132447113276) (lf 972881983854805024) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88859811084653856798556166) (lf 7896017207143898185774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1022431474689376278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 104463134851086) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 882796792604295206) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548899) (lf 3457327) (lf 972881984928546864) (lf 548899)) (node (lf 3288670245) (lf 8486484154289517969454) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 1022408385615937568) (lf 15503909063) (lf 15503909063)) (node (lf 57731273498665) (lf 1153006176934510612) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 3318163) (lf 8560289152679581302844) (lf 10403029131)) (node (lf 401455) (lf 1080966172667183162) (lf 401455) (lf 401455)) (node (lf 14027415695) (lf 124806918537272) (lf 14027415695) (lf 14027415695)) (node (lf 15906676941) (lf 792716003963699222) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147957909) (lf 12080021511) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 9298140915524447191126) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 6936642381429482881036) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 972881983452151834) (lf 2056403) (lf 2056403))) (node (node (lf 2214813719) (lf 1135024762902249558) (lf 2214813719) (lf 2214813719)) (node (lf 8389107771) (lf 1022418280012775438) (lf 8389107771) (lf 8389107771)) (node (lf 140202699612375) (lf 8191029986742780477454) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204310257855) (lf 8560289137286418513952) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 1153043562209460272) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012103) (lf 1022413883442593828) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 6936804515414115024916) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154255887) (lf 3391851) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 1466419) (lf 963882476215369804) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 124807724646468) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 936853186164686870) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 1144014369970962486) (lf 3825410071) (lf 3825410071)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 720652912367501324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908639412) (lf 1153049058291286042) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 270353) (lf 15301640199) (lf 270353) (lf 270353)) (node (lf 140200551833775) (lf 1130491477332590612) (lf 140200551833775) (lf 140200551833775)) (node (lf 140752388227232) (lf 8191075022739054264334) (lf 140752388227232) (lf 140752388227232)) (node (lf 3416479) (lf 7674674287159932289060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 3211591) (lf 882806688208945208) (lf 1630343)) (node (lf 4094042125) (lf 9371927873127721943092) (lf 4094042125) (lf 4094042125)) (node (lf 1663171) (lf 124807321796646) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 936830092528189460) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3309943) (lf 1153043563685855302) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 8855464088253328293964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174948557) (lf 140754334285892) (lf 16174948557) (lf 16174948557)) (node (lf 132507057660081) (lf 140747555438614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942553) (lf 963882479503720524) (lf 14563942553) (lf 14563942553)) (node (lf 3825655833) (lf 131956831289446) (lf 3825655833) (lf 3825655833)) (node (lf 52233044189211) (lf 6936804511016068513804) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040507) (lf 855785095008026656) (lf 1040507) (lf 1040507))) (node (node (lf 125906229436579) (lf 1135039056553410672) (lf 125906229436579) (lf 125906229436579)) (node (lf 97322144410151951708749891) (lf 140752723279892) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076771388835266596) (lf 6936804512115580141582) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326221) (lf 855780697364103206) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253509) (lf 3490133) (lf 1153049060304551992) (lf 1253509)) (node (lf 105015240155303) (lf 12214501430) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 1022435874480783408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023323630321834) (lf 6493974572352735019030) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 3506559) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 1026940568519524436) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 1022439175700070488) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 792718202986954778) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 688135) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 1022420478901846028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 1153029266142167052) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 140750240350240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 100067235512366) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840344261) (lf 1044959918186889238) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 891790797719519246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195173) (lf 7674674293757002055728) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 140750240481328) (lf 1335429)) (node (lf 7046832169) (lf 125356003328046) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1022420480244023328) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227497) (lf 720657310414012436) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3424613) (lf 972885284402954308) (lf 11476787339)) (node (lf 7583703081) (lf 117660227125306) (lf 7583703081) (lf 7583703081)) (node (lf 14966988943) (lf 124807321976892) (lf 14966988943) (lf 14966988943)) (node (lf 7584211047) (lf 855785094336938006) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512781245968695334) (lf 9298185951520720978006) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804653084887) (lf 6789077436038792790028) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 882790195534528538) (lf 1728691) (lf 1728691))) (node (node (lf 6375612439) (lf 1080983766396960858) (lf 6375612439) (lf 6375612439)) (node (lf 499765) (lf 1022425976594284558) (lf 499765) (lf 499765)) (node (lf 17248805081) (lf 6789095451536813932558) (lf 17248805081) (lf 17248805081)) (node (lf 9445881521099197104318) (lf 8560036937906308562980) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 565253) (lf 3375425) (lf 7969840217733447778360) (lf 565253)) (node (lf 3959808043) (lf 8855355988668131672116) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1022425978070679588) (lf 14564335817) (lf 14564335817)) (node (lf 1080992018976014504) (lf 7969822183543728963604) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 783705509597364358) (lf 3375473) (lf 8191327254005001420868) (lf 783705509597364358)) (node (lf 3959873587) (lf 1080976068271833164) (lf 3959873587) (lf 3959873587)) (node (lf 12396716465226405969936) (lf 16845881436) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 140750240268310) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 1080966174076698682) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 9372026973210245202010) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 6936714439023520940044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 6789194540624220913696) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 1144039658738401380) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044462) (lf 1130500273425743892) (lf 139650796044462) (lf 139650796044462)) (node (lf 843875) (lf 1153011674090078222) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 7231970443788607258660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3342663) (lf 8191246182614638837816) (lf 204817)) (node (lf 11068532865974057385996) (lf 126455917625396) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 14698504331) (lf 1130522264866586662) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 140747421220884) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3375485) (lf 1044949469739319376) (lf 10805715085)) (node (lf 33538930286629) (lf 131955086458956) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 124807858061382) (lf 16174948497) (lf 16174948497)) (node (lf 141303419117745) (lf 6493974574551758274586) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6107127819) (lf 13690830855) (lf 6107127819) (lf 6107127819)) (node (lf 101717107974313) (lf 138554572243056) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357895706) (lf 7674674273965792755724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 8191183119025716002848) (lf 2089211) (lf 2089211))) (node (node (lf 8412526037914533249156) (lf 16912449543) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 1022407285433204758) (lf 14161600707) (lf 14161600707)) (node (lf 134705812644005) (lf 828740402936217614) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195157) (lf 7231952430489609371686) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384593) (lf 3227993) (lf 882808887232200764) (lf 1384593)) (node (lf 131404458762415) (lf 9298140897932261146678) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 999895880944042032) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 7674566193072293806102) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 11678031918) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1144034160575987796) (lf 134702591025317) (lf 134702591025317)) (node (lf 51132995510293) (lf 127558583386204) (lf 51132995510293) (lf 51132995510293)) (node (lf 679987) (lf 855785094605373466) (lf 679987) (lf 679987))) (node (node (lf 12684845205) (lf 139646433132551) (lf 12684845205) (lf 12684845205)) (node (lf 103916399583387) (lf 1022435872064864268) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 140746884349964) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1153029267484344352) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298467) (lf 8043699246124900122670) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 792718203456716826) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 972855591012335630) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227943) (lf 8560118009296671146032) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1153029268558086192) (lf 1335431)) (node (lf 12416524455) (lf 131953073193006) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 1022431475360464928) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960214593576) (lf 855774099086278676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 999917877283504216) (lf 7453250302387237781643)) (node (lf 132503030849705) (lf 125356808634426) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966907023) (lf 1130517868296405052) (lf 14966907023) (lf 14966907023)) (node (lf 7449927727) (lf 828744800982728726) (lf 7449927727) (lf 7449927727))) (node (node (lf 819738705199775878) (lf 100064484294710) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091763) (lf 9298194958719975735382) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415255) (lf 675616916093714444) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 8191291202118238208026) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375563279) (lf 14630838362) (lf 6375563279) (lf 6375563279)) (node (lf 12685107381) (lf 137998239498254) (lf 12685107381) (lf 12685107381)) (node (lf 17248805025) (lf 1153006176531857422) (lf 17248805025) (lf 17248805025)) (node (lf 17249050865) (lf 7231916400593078714404) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1613957) (lf 3547567) (lf 936853188446388280) (lf 1613957)) (node (lf 12550758563) (lf 1026919677798547508) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1130522264732368932) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 7674692292762348781588) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3482023) (lf 1153043563551637572) (lf 3288473615)) (node (lf 12550840499) (lf 8486466156383682871372) (lf 12550840499) (lf 12550840499)) (node (lf 1712333) (lf 17181728958) (lf 1712333) (lf 1712333)) (node (lf 13577312605488510992432) (lf 1153029266813255702) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 12483354682) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1153011673955860492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086115580952630) (lf 7305703374689027883040) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12013838499) (lf 1135033558995271782) (lf 12013838499) (lf 12013838499)) (node (lf 4094042145) (lf 1022424877485293588) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 104464611246116) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3539277) (lf 1153035866164822072) (lf 598041)) (node (lf 26941189316623) (lf 138550545711156) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 1022418282294476848) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 6493947550754970746902) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3473789) (lf 999917870841036888) (lf 14027071633)) (node (lf 93089501971846011145191444) (lf 139651667968076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107619411) (lf 1022435876628267088) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 8191075029336124031002) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 117656670355540) (lf 12550627475) (lf 12550627475)) (node (lf 101717040857240) (lf 1022398488668962828) (lf 101717040857240) (lf 101717040857240)) (node (lf 122610245001371) (lf 1153022669072302092) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020088513050675347548) (lf 846764697050382368) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 30239321546787) (lf 17046683655) (lf 30239321546787) (lf 30239321546787)) (node (lf 55530505183301) (lf 1022420479572934678) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 7674692289463813898254) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 846767995585265702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3359067) (lf 936852082760745020) (lf 1646761)) (node (lf 105015105904783) (lf 138550679928886) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062963875027697860) (lf 140754334122032) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893029) (lf 8560009908611962896406) (lf 893029) (lf 893029))) (node (node (lf 1220629) (lf 1144009971924451374) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 15435874388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 828747000005984282) (lf 2007267) (lf 2007267))) (node (node (lf 12684894349) (lf 1026938371710943318) (lf 12684894349) (lf 12684894349)) (node (lf 9224227824150620029098) (lf 140752723214348) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604055) (lf 1153002877996924942) (lf 8523604055) (lf 8523604055)) (node (lf 1720444884832075870) (lf 8191291205416773091360) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8486322021408760414342) (lf 1080959575597416494) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736542807803314182) (lf 124807321698330) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 140747018567694) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 7305757426680649449520) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p39541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e434c874f03ba46843bd88e511da1ee43d988b7101e09944f48281238146ee32c8447089e46ea8e0c75b0cde129c33884af221b0a6c36046bd8e66179c34c874f03ba244435e82af0e161c5c88682c5059a01ec515811f23821ec4475877aa38316dc40f88a1063a17cc08a83fb1492161c29c46bd8e6616dc34c874f0eb607748d0837f070e0e243bd88e511d61ee43d888d7114217c4304860b14a616f48e086bd14bd47062de86750eca1d84408868f02ce28e42b78a4aa3431a643a78231047627a414891a10ef51af6394868d0bbd09960f781dd04660a443608265095e02b425341ef83de297c34186bca35b469447246bd8ca6197435e8221043607bc52f88110d6229848d6874d0d2a1dec8dac8e50f72235c1cd876090231c6c38e85df14a51ede3db881083df1af40f786b114c246b6399873714ae07c451541efa3821a9c52d874f0d7a086c11091b514a619fc34a829b0ef6239447687b90f6622dc40786bf235a182c4f481ef14ad471646888a0a35b1a540ee91ab846646aa35ed1c50d7a47021afc35f0ca11af635e8a4b0ea246b40ee91cf23a615dc35686a714ae296c14985b70d2a19843bd88e511d623b43dc87b10f6622dc450880f0be6098c13483fb0c8202b425291d5895e1b028e9d1ad239e07743538a5b0d2a0a443bc88ed0f66203c8e8c23304c5473e399873714ae07dc51551cd8f0246868d08262a397194444288bf1161472647687b3101e0a3c13146bd8d7a1ab452b51bf856e0da28ddc3f10bc1445e0a2811e8d7b1af439991c08d7b46ec35e8a5f0bce46b40dd86b7239246fc38d871d222e294a8e4c6bd14be1d3434a88d70f722394358877b14c1471635a89e8a37f179c35e8a5f237e15dc33a86b70b6e46b40dd869503ba472488b8a530c1617c444f87b9112622dc8e251c98cc2197c8e3c7010ac1445e32e8653222d46fe2db869503ba471c52991bf0c1217c445087b111d61de48e051c78d7a297c3538a5b0cea16dc34a81dd0c161c742f8889f0f72224c45b88d7238b172c33a874d0d2a1d848e1c24b0d7d46fe8d681bb0cba194c8df85dea3831ac453051bf8e02198432f91bd8b06158235ec5b7235a06ec34a81dd0d7a17c430491b514a6182c8dd51b58cba194c8da46bd913e1ee452086bd23771a9c52d47798e9e1de235ec6b70bce197432991bb0d7a294c88bc5df222e179235ec8b7112616dc34a86610ca61c8c35e51bb916e224c2db86950cc2194c38d872914a61af630586730b920f6c1f18a3908fe12bc35e51b9a21629028dbc4dd148146d639485dea36715ac52051b190fe239c42c51af82a20d928d6c6b512221ab40fe51ab8526098a8d4c5550eca469e43f91a591ce235a8d1c8bf101d468640788bf11d9467e0fd86af03fd46760758110a337018c4139199916a1f028cbc2c90e3203dc1a05195807a086c0dd81d686130c941ad42ff85fe1c0c1845193809a087413781faa3230c9c1b140ef81e203bc38c518f857e0dfa8c6c11f0e960482878c74921e136ae09c813d1b55145e2cf859d0dbd143e28785170e31462e8c58f3704323d228c5c215042e3d628c4c03b029202028c3c5fb085e149a8c2c1bb03aa074c8c1c72d060546060dd81d4a2ff0c0c17f872d044e18ca415c395105545f68be8f75083a3e028bec42508423dc224cc49922fa104424883d108fd45f6214842b08fd45ee3569179888e19ba000c00b000213d41f251778016000427b83e48a4f01342935175809a087c040517387621acc1da5171889619ba293c1ff005a1042290c5270a421c628b7c04f085e02028b6cf930d763e0a8b5cf470f163d2a8b4c75b0769459e2df87570e821c628b2c16f02e60c1a8b1c17b02fe0c1a8b0c4390da218d23f7c8d50fdd4576026915ca2bf086c02681bb03fd45760ff80170101456e026821d04012136469884ca2b3133404051578e9a45542ab836b10fe1bac3dc88d70ecd45563a6882910621ee43da88d7110e15542ab86e90c7e1d9a8a9c6f70ab11dbe3aa868d0e521dba8a8c74f0e6e1e028a7c4390101453631d87672297235c3dc882911860da432686f88c7718ec32086f906d2452646388d11059451e3ac85832259451635a84aca287239c41451418f5e23a2879d0f30ad144762da87250cfe447289fc34b078944f615f83068bbb16f42ee513b87020e0c381865b0ee944e63a58718a26f1d54348844b0eea1c042b351358f6e20f2899c15906e144c608a81a2a25f1d64271858d225b11442b0512b8eb2138c2c684510ad144a63908683073a1d82891c74f225120ae3a791230f72235c88d882b0f5e23a4894c77d0efe1b9431c8760a2370dac375911aa24f23a4892c8db1055448e3a7882911ca0dac378877ca24316342b0511f85660da288ec1cb0b9d446e1b686410ec1446646b87b911ca1df288bc4350c6944563a7887f11021ee43d788d711d21d7c31c8778a2270e1416283b8a22311442718568a21f1944474835f91b622ba1aec35f00f60d72886c2c5059607fa885c75109ba15b42a951098ea205641b65107851e1a841e1877b220b20dc881c8e711c9440634190ff87361d9287ec7370ef943ee443877d21f31ed447750f78ace1c5c1c250f58ace43ce27484eb005d43c62df86af03f2181a877c7450f3118be03a807b055918b6316807f0c5d) (ReplayFast.packedGroup 6 0x47dc911c75d0f41116e3a88a4108b615b42b58a5f14721e6c3cf869114c2296c34c81ef0536489447287b9235322dc914445b88b60aa47e79089077a4284911906488b746a422d879b245f47d452f4ee585521d6c488922f24620eb4359879921de1c2c3a18a2b1dca0e1a918c2a9054a404c1ba8ef0a45f08ec1bb82a51de1484e3ad823b075a1acc1bf870b0f31116e8d48a612426297c3cf8a5b05361d4434c922511d21ebc44088e50f7222dc0f782a9074648a432986550ce21a3434886bf0d82294c51c860908b6182c916c55b14ae137c3008747149148a63ad87750df61bfc3948a530ce61afc304860b14ae1ab43005213a3ea46a69148a5f1f9e1e7452d867524261d44154875b04760eb435987990e161d0c1bf8a490712137c8d4522b91ce21fa8eec75b0d2a1a5c34d8a5713d21d041d687989f9f0aa49148a5f1f9e1d4453091dd10fe1ee446b92250c7243fa8eec7510aae155432391dca4531d44154879b0f3e298452d8699244a23a4913c7af110246dc2aa522585521dfa911c3ab06b9488620790f0a2771d6c89d52198d4a1e5a909c9e9241f1d34341839b051e1d94904c3c723cb236446d88389fbf486c3374fcf8e9a239447487b90f5e235c44085570aaa18fc374875e9dcb292408a8eb5113f03cc09342a9913e090411f866d0aee1d6c488890d0552292c0b390f285530aa42be8a609d0708ac15142a9913e08ec4f48241047e19b433386630aee1d6c4888e8314960aa41be8373075628ac2bd8a490e86484c904879104063b943cd839b14bd0aa64f4857712221e6487787970e8228ac52b820303c61e741478fcf054b0aa403b82a49d07227c11d89e9048208fc33686630aee1d6c488890d21e60df40b4879921de1d0c3a08a2b024e292452b8203022a078c741489f9fbe227c2288a4a913f227c2bd8a489fbf227c5248fdf0af6292a7efc57702ce1d6c2b2489f913e292c2bb8fdea25b180452b4fdf89c61d6c896489fa43229843a185770eb61d4435887990f220eb41d5879d0f3627a45158a5b14be0a4c34d867523ca48247ef843f088e28e42b7922121fe235c3dc880910fe227c13480ad033e483c3778558a44322dc45c87b90f5e202440d88d904d21d7c0d086e523e5479652d8a2b13d224442de85bf0b86294c52b82030c5a078c3058c5a9fbf1d443ad866f24123f7c87f856f14720e6c4504fdf91ae236447387af101222e413491e5015a12a2772cee50a9e3f7a29bc167149514c629b87090a61487e350921d8e9e1cdc3bd521b88a6113c01752198afe29242bb875b0afa292c22884e30ac1485e3a7875f242b46b49085213881e1d1c30384ad09460a0406a80b6a4231d3c399869d0ef5483e90491e509560fec2078a570be716dc2f951e5895e132452d91e505261b02904c1dd03c6482452b520d8aee15f42bf8a4b22222922905c5bf0d5a482620787470c0d481e3b192058e3e2902901d1ad0ec948061d68792a3ff0ebc3c951fd8b7e170c0fe51fba21e1de28fcc7b9115a194287cc65111ae239c4564887910e43e48a847b58f6a221a8e4c1dd23921ec28fbc3a314bd47d62b68a40a3e71bac18e51f191b622028f7c45723db115401741ef83de06ec486821b03a547ae2268449005d47a63bc9141a28222028f3c67911ca1ee445b91e185361afa8efd1c511d547763778778a36317042e1802e914329043488a5f0e3e1d823d8c74f0efd1eb645f885a8f531a443b946bda36211c2132c4af095107be14d81ef0eb61af452b85bf114227a411d91e50e9e1a640fc8a2b0e6e1dec47587b1103e23943dc88d7116e20dc1ae826503ba477435f86c10c12477c3d4837f055e1c2c18e91e10bfd1ea64f4823b084a18243ad8a570b7e479435b874f121e242c1c483c70196018c3df87c30f521eb443288ab0c3617140658389096a0e8c22c8a5f0d2620443b051e58ce219dc33784471471478620781151491228635e8a570b7e1a640f781dd0526478439887351492103c2ff86091141478e46c88db1171478634c874f03ba1dec47687b3101e46aa8efc21904263ea28eec34f063604b41e442658d7a295c2df869903de077413287310e6a1cdc5248a2b081e0ea42ff89e90c120a4c45051d9a20622da450c67923561afc40488e7116d099635e8a5704ca294c4508673239e23b43d9880f11ca1ee445b91d914961a640f781dd235627a4140829b0d8212bc8edc583095147668e788ed0f66203c47587b110e223943dc88b70d3207bc0ee857d235627a414081f914560a6c36084af094e0fec2078a4909be475e08a850ca34311043a791ba9143473c47487af110210fc22384511472292c3a7857d1482188e26e856b0aa509968e788e90f5e220435e8a570b7e07bc4868265087e1964223844f08a2292c2be88a10c4646841f885e4a37723a43d7888111ca1ee446b856f0ebe1ba42a951a18e524682450c6590b7e46ec2ef84090df617fa132d1cf11da1ecc40788eb0f6221c440f85bf0d32077413283fb081e46ac52489e90afe07e45158115063a1bdc28646bd8d3207742db8733239e23ac3d888a10be21af430591d38b7a294a8e7c69923831d3c3bd46bd8d7a1ccc2db86990e9e07742f885f30c12182c1fd8a530ef60994474843f0cb211443d785df14962204394857d234346e452f426583de)) (q (ReplayFast.packedGroup 6 0x454e22d8a6103de28bc3a786710d1a1a243488a5314b628e42da8699046a0e3414d877b11ca23b447388bf0ffe22c412b84610ca11ee632c86572379116e22d879b14bd116e3dc8a4b0b22116c51787b914960e3c3a986710cae194c8a98a2b21de0ebc4f4823722e220a48d4c8e7237145c63a986590cae0db40a98564a2a71d4c33886590cae0adc520871f0ec2235c47385651052054c1b5512da286235a43fc7090f311ee622d8a2f0f721e6c52f90fb11ae239c414887f071e43fa891c753237d43fe3a9815922120dac3279152a1f71d4c33883950ec93f3e03f82ac8f73116c51787530ce21e6c52f838f0ade28e445088d7046a1ebe47388292211116e2c5845a8a6f44b40f7858b14c10aa689681ef0b2229820f7cfcf11021ebc474887f0f72235c0f78a5f0a6e27a411d874f05521d6c87e912314560e2416283a906fd3f3e0f78a5f0e9e44b415490fb14723f3c923864721fe45c452585530dde1df28b8cfcf03de297c89682a90b1a47b452450ff8ade160c5254fcfa1f628e47e7867103de297c3a788e50f72235c87f857114814466399869d0ef143ee7e7867103de297c3a7868b14b60e6c34c88a1235a48927e7c1ef14be43ec7e79171223216f42df8a5314ae1c7433d9216a2331d3c87d83891f9e45c48d48a4b05521d6c29b89e90476489c2a986ef0dd207bc52f91190ec546a60f78a5f0a6e27a411d874f0eb648b492388e50f72235c90351718eb646a45259171240719943898566a2e346a452581ef14be14dc4f4823b0eb648b492388e50f72480c33a868114b628e43549170a45b1a54914c4510cdd480e1c481ef14be1d3c8dcc8d7240546de08a831ca35307bc91750fba1f63f3e0f78a5f0a6e27a411d82a90eb62444486815f02ce058c52591b11f9d43ee0f78a5f0a6e27a411d82a90eb6244448683850e2a47bc5258fcfa44e46e20f7c53713d208ec3ad83a303de43ec7e78384a1f70e8c29b89e904761d3c154875b23520dfc1d48a2b0e6e43ec3ad853713d208ec0f7816714962434488815f02c646c491381530e9e0aa48db855aa44f10fc8dac6b50cdd46a60f783a30eb63f3e381877483df0e8c29b89e9047644b4154875b0ca6195432c86710d221a243468a3914b6294c34c81ef2352292c2208fcf236a0dfc14582850e160b141468a2b22a2127c47286070f72295c45b91c98c161afa8dac15303de1a6429b89e90e9e0aa41d48a2b22a223a48f387af0c12182c440922c9f9f07bc34c853713d208ec154875b07060e141d4870b14560a6c7e79150a3530e8c3ad816721ed236631788af84520d9229bc74f05521a848e4853707121d3c46c83a314be1a0c90147b391ce20da29bc7b30a6e1ecc0a9874f055222bc91386a10e9e0aa48d451138982129a457c6a10e9e0aa48898671115e297c2b78a390d1e294c38e91b50efd22be88986a10e9e0aa492688af23931ebc8d4c8e90efd444e350874f05521d6c8fa8a5f0ee61dfc472879f0f72296c45b828f03de48a23d9c6a10e9e0aa43ad87b314be444c3ba87730e060e143bf823111ca1e7c3dc8a5b051e47248d451138f66297c89d825d0eee1d6c32d91128f671ecc9259234a4a70e6c928c28f078d493e223847e901f10d404047b38d421d3c154877f11ca1ee446b87b314be1d3c88047b385521a843a7877f11da1ecc40788e90f5e22bc440924b14960974896875b249a1dd43b98a410e0613741c2855504621e7c2cf8a5b054a0a447a2819104cd493633886910d1a28e45298441046616d4328524b922224348f7c75b21ea0e1487b82cb059a47ba924d19900c543d63ad866d047e090487a52478e9e489291ad1f5149544b691a8a5f225a292c22d82a923ea43a2922c4df0a15490e3ad83ad0f2d49062fd8632a47f1ee43ff523d8d161b6291dc70b06fd48d61d19234a47322c432852378d4a1e4291ad12d1496116c154875b0f5228e4520856b21d148ce3548284a4631aa433751c7a38e1dc2896c1672259480e9028760a3ef1d0c3c851ed8e9a1cd43be51dd8eb61c5c16582cd23da15a28ddc75b02ce15942b1866d0e2e0e1a22dc45b1496059c22d8a4b225b1d6c228856490231ebc46c45518ea2110434091ba88b7204453087510552116c51c84410d0a44b452f856f0aa20e243b288d70f7221fc8dc512d88821d44154879f14b61a6452092252282188a7e7c8e50f7222dc35f86090c1644b22a8c2a90736422222dc75108b6054c4088a611f9e1544348868b0f413f3e154875b0b7a16fc333871514a6295c1c2867f0e661a741c483a30ef2297c472871d0f72235c3b045519022298422d81530ea23f3c2a891dd14be1a0c1cd920324494776154875b0f3e0e8c52d877505361c0c815838504760a922a8c81114c23f3c22d81530ea21d6c2a8922f0f3e0e8c52d8775244a19e4381872911d20e1452987af046216d445786509f9f1d6c34a86a113d2111c456c23b0cdd204622d81530ea20aa43ce879b14b6297c8ee86751dca27a41498fcf0ade154451c82a5073608cc63c8c770ca222b43dc87ff116e235c12a86bf11421d840e3860910213f3e3ce845b14b6054c77289e905260aa4152902a9dcb1d6c11d83ad0d661e64385838688b7116c7e78a610f3a296c14d8ee49f9f47dc3bb8fcea3ef47dc52d879f245d47de3bb845b0d6e) (q (ReplayFast.packedGroup 6 0x12c09041238096048a093c04b024d04960258124816f012405b40ab807202aa088c03b0221047e025811e8bbf16f42ef45e38b7a178a302c5bf0c09180e2df86028c0316fc30045ff8b7e17fa0e9c03d03a5076e01e81da83af00f40eb41d9807a07621f9c03f07e50fc601f83f087ef00fc1fb43f5807e0fd21fcc03f07f10dfe3ad837e87031d6c1c043838eb60e0a1c2c75b070944a63a691288bc316f42f045e58b7a17923bac7550ee91dce3aa87728edb1d543b6529f807a4a7a901c759240547f602691fc9a7f093c1258d3e8f471e8c00852bd819a4aea7c9c3c11f254aee20b9262a57302dc04b80990cdd4ade512829316ad4ad620885c107ae1c62959c71901fa027a958c667048208fc38c92af89ca139c017409f8cce199404f91b0a55b3f347f4830f1d154aae7b1903d0782402a7d6c18d030e023c0554f95869622640e58fad0bda3e522f8c69d0be14aa611d83a905114a9e33f81cb04a94a9602785308f031a7c3998780943b1a8434e8a1ca4b3009c2299258a5471a9c950c44709514a7e034801f03ad4a76025804d068d4a6e76e8e7b033636b294cc6a7252f130436f5295a206224a949c5b70d3e1cec949523f846e48fa949c1e30be148fe35088a78e9a229a414d23f10514a4638e867b0b6a1d34449881311ae173c17284f70ecd4a3e38e867b0ec31d343b0528d8ade3102945c817100b22fc4024fd79f7a391416d903c901300ec01e8bbb18660b6c64047b38f662022452c6a7099212aa411c2b1069616d434f873b03c63f5c18b8609104617c441f88a4a513078c7ea5287846e448a3b1c74d0ec5447e11b911ea50b1a9c26486dea34b0a3c0e58fa6914f1d848d288a6a50315e43bc521591c644d41e150978e9a48543b045118a221c6244cc1cb113142560e592808f731ee493f48998cfe16d4392839705620d2c2e582e1113222fc40b4eada12e42542838eaca50708d41c69122a5031c942da867f051e08cc1cb85cb04aa200e44b88d11005474614791d0a4ff0ac41a58316a4fb198c36f483d907a194441f88b2a4f7468c4175149a2921be293cc8e7101149de1038c5aa4b7496c031527584da09d41c352738d4e132436c52718d5208ec1d4828aa4df01b403882a29faf00f401f8f951fb2171c7eb526d8d461802935d143106d49a6162833ea4cf22fc44c52658eae1d6c13a83b68bdf1a742f747bf919a1efc0315263897648369068062a4c30fec253525f912e234446e525d84de07f23efc8d30fbd48be0a6922e918b236c46286f88f831f0403147d791aa1f5a92dc7c90f79496620884aca4af135c0405255863223ac40fc8d1103d493639288c791a2231c37c4877919a21da3e8c8d30fa1492e1da8284a48f218c3e4c8d50f9148ee1db833ea46b053c917c0dd010148b606f80808f831f0408388b50fb5489e2a1919980c6466443c520da41a1efa912c877241b233443247f1919a1fc2903c9b5136e0202900c0d5010146fe88283c2a37b054404051b9846a0e541b651b78d520a22285c12f027a142a8d4d10b0e3e18fc3af51a186da20cc2ad5171868e0cfc0798143024144863ac86b108a21e64384856090ff1d642b285630cc221fa87dc1731ed122c616682cb23d5228e3ab86b3240120ce419883f1111228639e91b683df07bc29b8a2e90e30e6c8464793a4761e4a22dc8d110e10aa61548a2e83df228452585831142292c22d8a5f0d2228e43468a5303de196432b890d14820f8c2b088a309d20fdc85f48a38cb2195c4508a4b114629240f786530ac21c243c8857f14c1228e4508a4b0cb2195c27191209143228445185871491228e338875308b6297c3448a5b0d1a294c2da82350d2228e422088a314c2162c450c45b14be1a4451c8441046a1a3452985b50d12296c3a981ef0ce2195c32988a1149247dc53086990ca222c445f88ed11cb15f43d848a188b6297c3488a39088208d43468a530b6a1a2452d875303de19c432b8653114629843c888a10e8220bc52b88bf0d2e48e2451c6990af21cd48fd48a1846a1d4c0f786570ca61e443a28a2b056e0e341b4485b907e20ca3dcc8210f5f22fc451445b8ea619c41ca91a9046a0e543a986571052239422d8a4b0f5e29841b6836902a61bc4906877c8f5f08d40f786570ca6448c51587450b221e423bfc28f04cd116e4148235072a44220f7c45b14c207bc51787b914961dfc52d868b0d1228e452f8395046a15bc87d87af11ad1dfe22d8a610efe1ee42be8a4a8eff116c53086990e9e1dfc22d8a6103de28bc3a7867111ca239c46b885b14721a44450839514bd216e47688bf1162116c53086990f72292c0f78a2f0e9e19c422091a114be1a3452985b5046a19423dcc45b14c207bc517885b0d1a1a443b487b9071a294c51c8a4107c6196432b890d20ee0fdc27491bc90b7216c52f48a791ca20a43bdc74f23721dea42dc45b14c207bc5178235072a1ee487d88df117e216c44c867114821c7c8b886470c861a6434e8a5b0d161a1c51c8a5307c611b42e485cf08e2031c21282130c3a229c4668865097545c646b88e71052116c53081ef145e1d3c8b891b98de20da28b8c8e508b6470453051538e9e1cd43bd47b988b629840f78a2f0e9e19c43dc84e31492290439a915314be15c451c868b14b60e5434c88a111ae239c472857f0ef1) (ReplayFast.packedGroup 6 0x1bc41b8538f872622fa9c6c6a10f614e2e38f876291931d1435988c8a713072c170538789ba15529c2c6b3075a1e629c1c3e30b9d4e061cf82bf241a4d8a9bfc39f231d4d8e1cf9362a27f0e6489f5369856e4da29bec7b70ca14dee3af91ad0ef94de69588384a6ef12fc223931d8d5a4c729bac72d0bb94d9e390868326cd4dce046802ea6e31cec5a7536f8e7a2c829b6c68125b14dae09f811ea6d322243da885b11de232c3249150896f109425b5367873a1d9a9b2c5b70e76231a9b1c2bf07014d863048600a6bf1c7c581535d8f86235a9adc2b711414d660ee88a0a48b04549225357822a1cf49225355856e0daa9a9c14502494d4640c86f8a69f087c100534d8c12177a3c9c6b304761e4a7eec1e31fb94d2e1c68880a693059c1da53478c9e156a9a2c28f0785155e8d38556a68705341b15341857e0c0a99fc7430f314cf646b914311654cee0a0811ea6731f5c3dd533787421dd299ac16723dd4cce38f9314a663059c993532f871a4cb611a836ca657136c27c532986ea0ed2993c44b0acd4c9615f8718a41b0e1411d83b8896f483425b532391d220443af53218cf61c743af531189ba4c4298fc44b0ac14c7620784a2a6370f541f853198e821aac3c8531791d2204498ac68307361d8288ad1150aa618fc323875f235a1de2988c71f0ada236c88a855311d24c42989c83f10c94c463238778a61f059c1c2530da35a1d82985c6af0bfd4c260df81d2a60f21bc470530585660e4c981c761260344b41b552ff8f5a21b297ec6ab0e8210b421d85fea5f7063c75b52f9844207ea97bc0f323194bd68f88552a5e71a34394876ca5e30e8c1da4f87a1ee129a7bdcf871ef6141c74052ef8d1e0fbc2ee47c58f6a1f12917c3e3245d4bb604a80b6a5d7050c08f52e9845a18d2973c39f07094b96114835aa5c71ef43fd81e4a5c305442a452df841a1efa96ec23b06fd46ae33e91aaa45f15ac9178622a5b71fd41f252d9a34e1d9a46dd1f11022236a96bc027016d4b5608b87df0f554b4e348876ca5a319643b652cf897e111c25152cd8d6647da965c6b30f2d4b26341875ea58f1724962c4f910de226a961c6810ebd4b06340856f257a469c3af52bf8456020295ec4df0ade4aee2208552a5731ac42c58790a4eb1d0c2c99184a4bb0fd424152598446076a91cc22b0c6148be27c886b110547fe079811ea39b11042ab51c78a6214bc273811ea37316042718560a3570f8c2e451a98446074a8d0c22b0c6946163588790a2e315b446d44a58cc212928a6c3d10821188e2208622a267011c95e511f808e4aea88dc7532341441e3a791cca20308941b050fd8e9a453287bc049257143ce00d925891cf4a748b848db8e9a46a246ac75921e518f601e91848c7718f431d48d38e9a446a468c74f220d233e3ac91c68f271d5c3c94499809e1262466c75b21ed232e3a991328be316dc2f847818e9e1e02464c75723fd230e3ad9274917f1d4c88f45ef8b6e17ba45ec04d24b922d6114922e91671d4c8dc48ab8e9a4402184c143061122a634d91aa912f1d3c87e46238ea2188a000c41f0001225606c82ac86db1d4c1b645c98b6a1722082c0330209073601a81cc87cf00dc1f343e5806e0f921f4c03707d1029601880a4822f010c08b410980660422058c0410161079e02281e683d301140f441e5808a0792085c03302150fae01b83ea83d701140f541078066041a1ffc04707fd1006023840087fb011c1fe4403808e100a3bec74f0ef9200646d88009123236c44a47c391ce1f0a0dcc8e70371206e473881a909322d442447f9916a1fe23f9c8b50fe51f3645a87cc90cf22d44544853916a219a428c8b510a51e9e46687a6908f233442347f7919a1fda3ecc8cd0fb120fe4668850903320fc40c4807907e201a3f4c83f0fd10f3e44883ce90df2244437485d912221723f3c8910fcd223e45f9238911b22fc45e481591a22052435c8d110d5222e4688896906b20d4446484b906a212a43ec83510f921a641a886890af20d442b473f911e1cfa422c88f11551fee44787fa8f4b23543d2484191aa222a3fac8d510891e8e46987a28fd7234c3fa473f919e1cfa37cc8cb0df11f1646486f88f87230c37c4651916619421e7c841079d06e63f581b880c71f1403147bd8f86018a3ddc7bd00c51eae3dd806280231eac00847a78f4e00423d2c7a5002122062be815906d61bdc3a7836d0c9e1bc4324877911d2236c440855a86d31d4c1b443718ea60dc21b5c75306d50dbe3a9836e8ebf1d343af47678e9a1d9a3b2c74d0ec9155e3a885568ab71d442ad45538ea2154a2aac7510aa915663a885588b9716d42e545cd8b6a17322e7c5b50b9d445e0259116a4db16fc93652a389824a8a94cc68b253148663ab9218a46f1d5c91b51218b224482921c6b3248547de3ab91f6a31b012c8c6519f809a467a8cec03b2339227e025889e8f531d543d451118eb244428c7c75b231d460610d9180a30f08848c35161845a45820fdc04d03f507f602681fc83ff01340ff4203809a080a208c04f08211e563ab87948f2f1d5c3cb47918eae1e423ccc7570f3143be3ab90ee8403013410041d5807a07522b2c7590ac9158e3ac8562870f1d6c1c345698eb215a22b0c7590ac1159e3ac85668ee31d543b841c58b8607121ecc5c107b1181e2df86068243)))) (q (q (ReplayFast.packedGroup 6 0x4b4aa3dc69927b951e60ac93b8a4d749ac1e15477857a1c62a3ac29b078551ce11a8368a8e306ec0fd546f897e493a448c891117151b6161810d060551ae30585c8a8d31c841c98760a8cf47643bc54658662445aa31c4bf07e10466014802302324f92a30d17b0821517e07b80f50e31517606080a50f9620fc1fe545b847207d43578284a8b300a401280d1028202dc0f9811ea89351243d5540b828a502aa2bc4f501ca0422244c4890cb21202a2ac2cb047e0e12a29c415079a041ca1483e4a8a3219425a544f8286087c1948360a89b17b40f3840310ae1ff2a25c3f507e21a3c8bc54498fd6079412e80b6a88f00c406387aa8ba310d4247866f08ef174423b83f2a88b17dc28d8410a887030c018804301ca1f02a20c65b0cda1212000c001014950fe17a8110a87b10ec31985e50c6a50ee3438632a8731cb42f2543789ea0f341f244ab81fe0b6c27a8305147d129625284aaa86b1aac3cc543387ca212c3e7543180fe4f5a9dbc07b276d50be3a29184a85b1f2c05252a18d624a82a15c6530cc21212a14c84b0fb9509e3058b1ca84b1aec876542388361efaa10c07f0555507e33a872107321d82a0ec7490d5e07e4300541b8e561dd223dc47308f619ba1a2c211006a010c0979248867b0d14385833ca83304dc0728507022d505e2238484a82b0084040541385920b0c1b04499819e1262a08c0f90e31503e113802901de0bf4a06c5d703ad502e28e8120a8130cb41908718a80f0ccc38c5405a776041aa01c5d907e950060738106a7ff001c05253fd861e06dc0f447d38f921f4a9fdd3bb01494fe616d81050fb61f343f980a5001207329fac08501614fbe2ea83f48ef7440c8a1877aa7c320e441b912522061dea9efc7150e0e0d0a9eec75327aa223c41788ed0ef54f5637686f527a347049e6d12706d1497611181d6a2d3486c9e24ce1844a0752170c2b106960b8266ac1b7039a07a42e285e70c65203e01f880e994b492403187e310ae045c00683fc993f108c638c0cb24c514861cd875b0eaa12e61cb838d1461126604680aa86f31a9c260868b088e4f3424c84a3095212e436e822d06f21d6c3ab852122de05342d5452181660eda1bcc6a709821a2c2238499094612a425c86dd045a10bc290866f18e218cc1bc827f0f3a0eda1bcc27f009e111c9e693e106f20d749ee872d0f0e4ac495a4c718d4e1304223849909521a2c290866f04fe025c25184b90dba10bc206862124ba033c05b4c6d8e461c945204af589be136c57a4c578ea21d3c59d4c55a4be172228bc6f106d112e635384c1088e1264254868b0a42499224cc5210d16130435384b90dba499426086a7088e129c26086a70d1612e436e82290f16148422384990a2e0d8c03a916927a9145e193832324d912e6223868b09821a9c28b84a70932130422386a70a2e129c217840d0c4212e2621c0bf017a3d0261fc14905e20d925d5c0cb0182368225cc4c10d16111c9e844b38966016c25c45178f161484223868b0d4e127c28b8bab0c0e1c143a4866f04fe0ee25d5c32305020ee228bc49f009208b49f786d30f161484260868b088e4f3422c86a70d6e145a290c4470d1613042df85bd1756130434586a70a421b725dec42319cd14865de85bf088e14849ef4c3b97ce06545cc4bc382920c1a290c7070e1a16fc223849f01a614825dec229088e2ede9e784a6975f334c62a85ed19e12eae1168633086a11fa28bd3f50eb619ac3878711076a0edc28b8323016602d4242847f086a02048c48633025217641f681c5005e038c07e8179175633546708c57187e31c4104803522652eae5d58c9f18da092c61d4bab884612cc43287d910ee2ebc5d58bb709e6041465282dd18852ede5db83bf17792eae083853f1786141c5d54baf984a2ebc9fbc4f3020d4fd6337809704fe02dc0678484a4cb034c13a926521ed4fce19281248c3f1ef4422861ea7e301dc03a8364a7df0c949f6c14306c54fae341871f0ec14fa61cd838d15514f9e530872716114f969578532a7c3025c335831f064e013c9e680b700ea033c1b284830e5a4ac48a645ef8e6648448ef85eea7bb111c24c84a90b7a013c9e6835d06c61cb403a814327ba4f849f1c70b0e2e14ca9f0d3e10e0a19bc13f90f6a7c314cc387866f04fe4ac41d953df893212a29eed14d08fd4f6e11b82668a4309d4290914d09064f6604680b6a7af01f41b1514d88524532290c229009e111c9e684070102050c29987010e2e1c4c29044998b0e12629eac66f04d60a8a290c521279e12a29e9c72927a30fd423f53cf84ea034c15153cd807e00e424151398eb60b1489c53b5858a4ed29e5c14102494f2635681f70c0d4f1e08287d70fc14f16356866ea787196c1c253c1858a0d029dfc34907894ef611d937e91470eb411d88a30e160e1a9c1c67d27054eee3e687daa7730acc1c5836aa76f01d415553b587524ece11d8386a76316d439188c6a75f0f5c27653ad888211c29d5c287051a0f223c9c3ad0f254ea60fc8346a74f1a043b253a58c8e442a9d1c0f302414e861a582b106314e7e47788e10f621df431c86e50ebd234e0ac88d2a73b198c1c348d3871e234a9cdc23722114e4644487b510b623bc9c851078d42441a9ccc6ad0e8e103c2ff5397887618da9cac1cb0e4a172a9c9c64f06e14e463d8877d0c92) (q (ReplayFast.packedGroup 6 0x5c477555abab564012ad6c0c708ca0292ad5c17b02de350c77595a9818e119cac4c0870149164e3a185932add20fe4328863107e1f24ac495a7882e0ff2ad2c22d0101568e0bd8d42ab430a047fd559f8342370aaced45f0241566e19883390e31566623183e4ab2f14241fe559581d60482ac9c327063e1c62ac8c22722dd563e3588796ab1b1694805558b845a0d92ac4c00b0149561e10582071fd20bd47cd5423808e508aac2c015003a0202167c1bf059d0bde009801b01010ba617b82e90e31560e20b84b4ab0311a4052557f87a60fca9ffc86510c61f643e493ff020955f6116863285d7044417582f90e31024e356860081230244049866eaaf71464ab955798bb20fcaa01c4352805533e10d94cea3270cd48c947c180661f02abbc033026e108c3e05575879a17b41ff5573828a4e8aab8c03901ae0202ab7c6b10f3155b62528447094650acab5c6b527b122fe1c588beaad3164c9c25567846a1deaab2c737069646fc8e0556387aa0fdaab0c68724e509e613682790cdd557e073955d89ee514a239c0db08e6024c055425b81ce0b6c082425384a6190412d51958bae4652aadc1450a320482aacc045083617b43de87fb03d1555e01681d6aaab039caa9c13709e6513ea278106aaa3148c07b8120aa9f03cc88b554d840e06dc0e6554b845a08942ef514f81c2453aaa4c037083e4922aa1d543192d551e2838beeaa8b551463083c1190155161de83bf18bd550e1de8c84aa8302548d8553f809601349ef4bbb977630c464082dd177154f605e8b98aa771aec60f5539975a04dc6105537886e128aa9ac2d9026a0412a99c5bf2a160f8c56b95318c162b52a91c0fd2361547ea8f8ccb083a339a93bd52324ee3112a97c6d30c5954b609d8133178d54ae19481feaa53033c9ec525d8b7a170c92e5527819a02fc5cc54278b7a16fc59094271629541ea838a56aa4b0b7451f4bbbaa4a2eec16b8bb0aa4b0b6416d8c3297870d745e18362aa47084c1068c2caa4300dc01a8c34aa3f10942108cc2aa3b030c0658b74aa3700cc01b8bbeaa33197433284a2aa2f0bd46775515808a01045c55513aa2631ec1048c5aaa27085c1068c48a9cf10b4a7355119782141c5d4550f80fa01fc1b2550d8b4e1db2a85c5bd0b7e2c0ca84caf90c162bfaa83c60b14b554165518a9f0c162a92a81c5bd0b7e08b4319807d06c933be2de85c319dd54068a18812a9ff171c60d54fd90921f8aa7dc04700862f92a7cc14329ef1c1c3898535092214caa7ac4f7147d53ce3278558a9bf1c1c38a94dea9e316f42e1822703ad4b1e33e83e3258d53be66684f519e553b660d84f5184153ae2de85c107e953a642287bca9cf16fc2e0851508214a4e1a483c28f731cec94981e30f71501e01d9406a9cb31145e682db1925538e64983c118f553866118c8f078231d2a6fc11d068553763f587aa99df08940eb4cd9985632541e08c7c97db3364677850717d9501e076808f236149063948774a33305940b0802e92df10bc920433380860ccc6c845dba33214fa199c0471be20ccc2ed872d29b637e4a03842f0852380c4b78deca80f1cb40228dbf008e37c402a8ded2482380c4b7d40712de36dc27a82fd1afd176e0238df10bb6536c6fc45dba33a35fc0238df112de13d46f68429233a35fc0238df107a2176aa27c7dd10fa14fa920c221248101561e883f480a7001402980550a7e0fa4487c84910f1176e19980451b7e513c6ee896f121e13d416d8ded1b6e176c1fa54db828a536628e94d7885a1522296c5fd03fd149e22884a88667149c6d88141008a36fc0238df1174e2e94199852d0bfa517c08f452d808a36fc0238df1174e2e9499d802b005203d40ff852500fe1042199c5271b6205040228dbf008e37c45d38ba5066a0cec1998329232e14940904527808a36fc0238df1174e2e94a6b85250a4e14b419a8dea8a5b011c6f88ba529ae2e9c0228dbf0bfa517c09385258a4a14b438c54d7808a36fca6b8333038653649f68ddca9b30f046e691931bd5535e10e821f29ab37341e08ddca30f1f5c0824527808a36fc0238df1174e2e948a68ded0a4e457c8c38db70bc6380ca03c5c7135d149e293833506760ca48cb81208a4f01f403d84110a4e0f5c19d9406a9a7087c0ff54d1a31a501c08f519d827e4672a67c1bb03a55336165823f06fd532e30392f90bfd53262f282270bb9531e06c80e10905531606892eca987112c2b251dd8e2e4772a60c66d047e090446a54bf875643baa43c3e3290d52f6116814d06c952ee11281daa6db4af42b7936ca6a34c343bc46e383964d42370c6e30ca61b82a5cc68b099e1b62a5bc141024152d68d38558a3af0fec8eb54b3a62a478c8f054b185621cf43e154af881e4e64a5485390c0e445c110802903f552b60a18124a3bb15a422b91dca9571a3ca375261a4c21432a54c40f0e8e14ba940c735250147be2ae91eea2f716fc8bd54a782b239b2a52c3db0b91528e42d88f12381528622884a2a93f182c34b91e0a93b088c151549b8b024c7aa4cd1c10c920da2a4bc29b04a95256162837ea3c319e48f054938c421a8c36c54918d4a47daa47c46104ad52362c59318a6a30b841589350a9174c6c1f883d10a5d52269338884a90f1724236948590ba226aa41c5850f21520611381daa8ff10d41fc547d8f3e) (ReplayFast.packedGroup 6 0x515e28f95ce8bf700a40158047008a515c7ff8fcd023a10bc2fd8410ab0f03c474580f30356061aa2bc047008a3ffc2968fcc8baf03c47458413066e3ff420f841d200640040a284cb2b0903c60788fff085e0cdc7fe85d7083e107480190010922460e80385fd032e3ce22fec14f01be56122ebc0f11ffe10bc713812b006600a401585d7288a515c03a85fd03a6075416191828bfb008c00e80150052318463185fd2b9e0c2c95782e906c1515e00a916f281f053c79c93ed832e401c24f95b88baf00a480185d703a545fe03a957101be350c23290008baf45fc2eb85c51c4e03c47ff83371ffa13d4095804300660174011801505a20b0ca2b83030fb6212492483eb017211648b780ab029a350c0618f38a2ff03c47ff83371ffa10bc713812b0086044c019805d01c600a40eb82d10586515c3ea87db0fbe1fac924940f22fe179c2fd8fcd255a045c0f58505015e4fb2a07c015017245bc0a682f99e72032c05e9001092a370a078ce2700560be40789003281e5752a7ec0c72001503e283812b00520f3427a918728ae0b440eb85c507d217e442151878a0e1f542fcc84d07f903c617c80f11c4e10ec19b8ffd0bf20c2c089801d002a00a405c808102a2053c9568f3903f602f4ae345f9879a0c2c0958043022600cc02e80290f5621342fc918703fe0d8c95651878876179c20084ff0a9117e6185811302a24ab40ff85e707fd0be620a83371ff903c6713812b008600cc02e82f9200610ec19b8ffd079a03c42849007230e018c42585f90b8a0fa48cfc4f72009461e00e8015017202040a78f39019602f4800863d892e370a078c3cd01c603c22fec43b0086017407181512b0a573c05c84ff25a917e601481d4866f00aca0142f9805200acaea94190fc21f5c09582f928ae171416881d681e3045c3f1885107f9017602e8fe9043240241088f9b04163f34102802918c2318c078940f0bf207fc19b8ffa85f313d41e6941929fa0fa2078c0f100ba3fa41088f9b005208140e942c9829e55c2078c05d1fd208447cd820b1f9a0814161863c80c317d40fe86a90c69017616491871d16081401580611ffe467c16882c30bfa03c471382f9060e500c02e42f981e2389c2fe919f05a201847ff82c9230e3a2c102802b0e5a0cac02ecffd00ba575c80140f18bfa467c16182c9040a00a46308c6301e20be4ac387191f9a17e40ff405d8a0e0174a2b87d5109a572a2fec029059201842fe8205201208347e681ff0e82467c16191870e12084c7cd82f501fa057c1da8ffa921f243c29f55d982a20d828cfc2c906b917f61029009041a3f340ff919f0bfd17de0cd8dc28a5b17ec0ff40618592461c74582050052318463195d92006576c2968e2726860d7479c82d105860c1c0309009041a3f340ff85fd0e3203ec0c78eea80c3461c745806100ba00aca018ffd09ea515c3ee887d0a7e461c745802b18c2318c27f85052ba2401c2fb849f0e32370c07d819b1dd514b6164820500523184631814901de0d84ac3852d1f99576e164835d0e021bec6308c6305d21cb47cd820704263f344b79008abb30b2410295d782a20d8aae9c1512b15572e03083cd07f90b261648f9b040e572a195c43507e90b2618591871d160174071802b05921d24195874b1f9a083480495cf200657447ff8507022e1f843eb87f52ba60b4417a8e2728ae5756a018ffcaba70184102802903ae17142ec8ffd079a0fa427a8e270292562aae8c42f08210b261649009041a572e7e683231ff50b26ae582c8ab9f0544ae655cb98c2318ca078e27061600ac16882e906b2139c07d94031dd63ff4ae590032b9b10ec2a455cba30e3a2c02e80e328ae1f543ef8117283214147ff95c983364fb6803849f1b850b266308c630592461c74582050052075c2eb871901f63bac9f6814d2b87063c79c53ed840a0d928c3c20518c2318c8c393ed1fd20ca41968fcd041a081c80495c11f354fb68c395c318c2318c105821104323f347cd9009067657228c3c205230e3fa40a193ecab6b007400a84312459461e0758e2700ba081407180290056082c10882191f9a3e6c80481ff0bf63ffca018ffd230e01f40a2900309ea514c22c95b4a30f086480482050052082c7e681ff0bf63ffc01582111f36318463185f928be4654a018ffd079a0b442f380eb1c4e018402e80e3230e400c27a81090faa213420084ff0249461e01582111f36086480494031ffa10ec8c38548ab934654a2f5187840a13fc8c38fe927db4fb41b0518781d6389c030805d040a038c0148c6118c6082c10882191f9a3e6c80481ff0bf617e42f38fff28be0f348ca840105a2461c42755c3a7da3fa41058fcd066a3fea9f6d3ed2012570c1028c6118c6572419487491f9a57041038f9aab93050c1028362ab8f56846e153ed840a083410c8fcd1fd20ca49f655c3840a00a4ae19009041a08647e6952b1fd1570e16880eb1c4e018402e8059040a038c6308c632b86517c396862d0c661adc21c843b086a40048018ffd09ea04243ed95c590a612eaae1c0eb01ea081437d830302860cb41b155c181ee00a4a2f82e9281956fe0ff8fccab6b04dc01595b501c6041c3ee887d2b7b01842a155bb81aa56e66e195b7832a064474580f31dd556d627a95b387e23ff21e5c02b0796048427f83fcab630f4421483f0ab5f))) (q (ReplayFast.packedGroup 6 0x24014841309a6400c21d842d086640247ff8ffd079a04340bd95ab200a350c3e58467108e0b241f344d3801203ac74580ed1dd6134c7ff87c7833a5722269c00901d63a2c098841305f2400407180290a0e210c7fe843520121f1c42687df022e0c2c2698402908703ac745850708260f342fc87c78f8e56aa17cc009028e03ac745801d002a0be406f95b5200602047fe8131082610e421590091ffe141c1e68cd510863294278900499ab00240758e8b01c600a442687df0802045c18584d2994b002401483e90b8a171c7cd810d03ad18f60438183814a03c63e78869096900260c190031c4e4fec0788e2701c6041c00490090306400c21380f10bfb1f7443e85428bf7492443c85408baf215c03145d588f20fc2269c5e70bda56fa1b0c45901490b262e285c703ae3e6a13ec491093e40040608dc2830709f479c82c91ffe10b41b08e8b028a56140c195b886c34fb47ff4183819e3ce424f9007032e3a2c0798182859309f479c82c9200210dc1b08e8b028a56ecac2436184fa3ce41649001066f065cadb863d200d0b2607880092012389c019805d04fa3ce4065841b008e038c92487db020a0b441648e8b0f561fac0c781972b6e3bac8038dc31ff6057c19b83b5076e0c2c12e82811f9a17b40f543378f1646bc95542c984fa03cc0c3427d84fa1664803427d85923ffc13e8e8b0086002480482f9200210940a780f100ba142419b84331ffa0f341fe884d288e350c0ce95ae866f007400a808101a2567a164c27d1d16053c00e8015085a02040688dc30b320684803427d829e007400a827d1ffe10b40d9808084fb03cc775800920120be4800814f01e2389c019805d003a0054015827d1ffa10ccab880811a8602e404394230f96029422c83f084fb03cc77595c72abe4012078ce270252017c099812b026e04d479c8e8b20063fa40798eeb01e2350c04382c91ffa53647ff83cd04fa400417cc4370bf90b260158c6118c610cc2eb945f07ea1524396811d06c109f623295ad0f96211c13e40f19c4e04ac74581351fd204dc80181331e72017c0948009201200740149571085a10cc21b8fff1ffa40041e695c701e2213c3fa827da33e0f92078c3cd2aea0ffc7e685e72a550026713801d001203c409981371e720b2480140f1801203c47cd8e27003a005413e900308760b2479c82f90102033cadc42f9803a0b2479c843b00ba038c014814502a23a2c7f482db020a1f543ed87eb0fe64fb47ff8ffb05f20cdc18581fb050256e219bc0e3020a1f543ef81170a124aac2cb900685f33f349568cd484fb00242fd8e2700ba038c00a93fb020e1f543ed87eb10920cdc269845904fa3ff420f9549286e0fac1f28fff0b8a003c217916f12de18cc7e685e703d20be40a0814d2559134e0048e270bf64fec19b83df804602aa19bc05d01c602e406d9577200109f607193fb020e1f7443e85fb00ba007423c90012aee108c06080b90196370c29f880f1e72050474585050a0e401c24f8ffe8013389c2fd8d43194a002419b9003026e134c07181070fb6017401583df04fa55dcaa490011ffa1754ac3427dab0a400c06180c701763ce4800827d1b85134e02e80e3082610e4a7e87c087bf038c09b81070fb617ec02e802b017255dcaa490011ffa175431b84d307e50cde2fd805d01c6007400a802b08764fbc7fe83371d1604ac1ef80810a9202e43e08415083a3ffc800851523050f7e095805d029e503c79c8fff082a510a19bc43b0bf60174071801d002a051404080b9066e1f0420a94db1ffd0cde0798eeb010e005421d801d028a020402f8133026a3ce47f485fd22fe0344ae790011b8613fc28e8fff079a5172004ce2718c2318c004812b026e04d474590031fd2515ca2f40099a86329471380e3003a005408380090172030c06380bb1e7240046e184390bfa0204801827d82820534a098e8b08721f543ef8023005200ac6308c6328320cdc95683cd016e018413e85d11ff900266a18ca501c6389c2fd80f11f36017401587c10826002422c83df083e56ca1efce2701e23e6c6a18ca5001211642fd80e300ba1f04209802b200656cc209802b18c2318c20a841d1ffe4004a2285fd28be3ce49f68e8a8017116420985c507be0fcc7fe40098bf6038c02e87c10826041c3ed87f30f9a007400a802b18c2318c05280090016021c0428eeb1b8603cc07d80f91d161c64a289003288a3ffca2984171ffa400406a808102a23fa416d81cd0b8a561e31b84c107e55146071805d020e55dc19b9001282712547ff4ca59c4e329480193fb89e640129fcc7bf28a117ee02185fb1d153296713802b0876401427b8ffd27de0fd41f885c508b210ec0788f9b1c4e01740718c6118c6561c745812b194a053c0a88f391fd2030c9fc4ca59c4e318c630843b2b0e3a2c095845901e23e6c011801d002a00a4ac2854901724abc2689001194a1c6407c94131dd63fa404393fb04b5329627f8e271d1604ac02180f100660174014870b0a361d1c3a583071ffe07fcaec8417255a3292ac3c145230f517c2ebc51f0a910b2621d82c8866f10648c340f19c4e03c40159403233e3ff2078ce2701e23a2cae085fb2b0e3ce40a085d700ba038c00e8015066e1f047fe80b9010245bc21c8fff2002514cae3c463200957066308c63026e04d48018fe92b82) (q (ReplayFast.packedGroup 6 0x74c9ba81d4a9fb01fc03c82a30d520ab2a6cc04d005e07dc08f546b8d4e1b74a31c6590951505635a84a683af17640eb44d7899e135ca0a83f0a7ef039c09b93f6a8bb04f42a1545781a64bb2a28c6630cda12b2a26c7c90bad511613f866ea88700fc06d8479010200841f945d581b617528a7c22b229d026e04e809b0cdd468636a91a0a86f0b040175423805a075246ac6a7088e1a2c337416991aa05a4017522d828248b2a0cc41d09e2118c487c90f07c94c963ad9324a8270b04161921aa823058c0af91b0a81f1a2c22392a327f709e49f7c0d321ed4cae2b8932aa3c70a6c98a91e30d814fb614986be9fff3ffc1f852ad8d36099a920c5b70d2e47e28cfd187169544ee89d8383047628a28c3c68d2481460e8c7872b22ff196c3ba4fffa882512a7fed1310fd23f36478915089031204242868f00a9350e93385ce99ab0b1496e4c638ce651aa428c4e30b1e1582422c7e711dd210e345822b0daa203c23f483f8d4617fa3fcc1cb1f351f1e1e695968c3714a409040f9907e560a02fc143064a047a007c4a5229a56c422386ad0951002e1f895b107a6128a004c00900fe01ec00784ff0ff203e474580eb1c4e002c9fd805e8bfb031c31e400b8832002c7ff405f80be03e474580eb1c4e038c2fe81068ba31f24ac4405d8d0e177a007c05d2006003c7ff80f91d16002c0758e2701e63bacaaa900485f313d4574408b8b8e2b9202ec00f00ba3ffa005c0f91d1603d407b800900fe00ac17c90010016402421094631ff9002e01580f91d1603dc07a82f92002016c02f80eb1c4e03cc775800900ee038c0118221044e08b47e68f9b1fd20b6c02e900327f604243ed87cd0fe655340059589083e350c2ea8ffc80bb03e4a6d8e8a801f03e4745800900f601fc0158c6118c6003c20c84150836400c7fe900927de461a007c0f91d1603ac713800901163f3410f8fe904363e6c16d805f01e63bac03f805d0056096c3ea87db109a1fcc1fe800f079a186c0e6408b80be03e4745800900f601dc02e80230116370c05b825d0ba21f1c7cd8227201217b42018855109a1fec43981eb0616049428c854120051f1e0458dc30012174424b900110863fa402f80f91d1603ac713807f01c600ac16d81050faa1f6c42687f30f8e553430dcffd0b8a0fd22e8c8431fd2017c07c8e8b01d6389c0798eeb0012186c1138f9b04b6002430d82271f3603e474580eb1c4e210c7f482db0116370c03b8023016e1ad41fd807f0056318463187d50fb621343f983fd2a9a0f342e28ffd1ff60fcc13f84470ba2128a30dc8430012077402f80f91d1603ac713805d01c600a4804822f0bda100c42788550fae211408282d10c3617140ec48438116370c011800900ee02dc12e805d044a08b47cd9009036e51323d2c1931dd5022e07c8e8b008e017c0758e2700660174071808b001e0ff4427884d0fae1eac05e80c11e72400408393fb0b46400a045c04700be03e474580eb1c4e00cc0798eeb00120174045840307fa17b41e690091ffa089c1168f9b1fd21e9492487db04b51e9600480770046030405d90011a86175623c80aa811703e474580f31dd6022c023805f01d6389c019800900fe0174071802b109e21343d287ab079a030405d8ffd200217546a1405f81f23a2c0758e2701e63bac004807b00ee01fc02e802300be04dc09a90031fd2087ca6c8225045a3f347ff8f9b201206dc2a484ff0a32401c13e819f1b8509f605b825d289903e6004807b00fe03e427f827d02621fe213ec0f9001201fc27f807b04fa1fe62a490028fc7024c208433781f6504213ec0f90086017428385051ffe401c13e849f0922370c8008423066e3bac0768e2700661efc3e595b722fe3ce22fbc4670baf02142eb433781f2141480385071ffe127c2fb40f981f20cdc79c85a72015175e05d80a481f30cdc79c900101f204c4ac6900285931a3c2ef40f981f2389c1648ffd01da3bac004807700fe008c0158c6118c6066c0ce8dc3200e3fec05b84a119a90b263fc80f91c4e03b4775804300ba038c01b82c90fc6175c08b47f981f2389c19b8f39018e568a3e3c3cd2b4d03e601980430012017401580f90fe61f1c16492491ffa10948048221044e08b47e68f9b1fd206dc16d81cd0b8a0caa3e3c3371e72031c6a195af01f221443fc80c11b86016c004807700ba008c3e380b71ff63ffc12e82811086569c7e6800f03c903e6004807700fe038c011802b18c2318c3ed87e301f203046e180b70d6a041c80284f71ffa3fec66ac27f289503e607181170066175c77580fb01f233522ebc043001201dc02e802303361f1c6e18fff016e105c2eb884299ab03fc01980430226017401580fd05f21efc4328cd4a2ff40140b88d4308ce02140524cd5866e3ce425a81711a86119c80248438226100cad08fcd255a17b41169008866f010c089800900ee0174071802b025a063c77580fb01f203b47138033066e400406582f924921eac3f1884d022e065cadb90071ff6370c9768281093e3f349568fff045a210c2014ca5836e0792421c5ed20110b2601b841d2491002600480ed01d63bac74582c92b85134e216808085f3104c212841720123ffc6308c63083a108c7fe84d320050b26004814705920be4ac244d3a7de511438c42f981da3bac0758e8b01a217da164c2f92002) (ReplayFast.packedGroup 6 0x59060ce8e88a2f30e24b1f83c31076468c1ae8a15854a3fd47748ff3033e153c59a9179142958fe52f834b14fd38a61528eed26c6162c809819d03263a348ce8e28ac7b12fc254563b9fea372c02f81951d213ce67fa81971d11389e8028f390b4a05bc7139002ac670eb4b0dc23b07054fd62b185650e2e19b41c247a58f4a401a9d9cee903263fd27f4c3971fd14646384856888eb11d423e866ea2f308cc956513b875a4eca59bc72307c62cdc7f8c4dd1fe1402677f8e9f031e3d527f8c4410ab11f4e3e993f49c4b3fcc7f884f31c493f9e8198feb077e3d3a62bc8910d7d2d1e3e1889286230c443d04b37a912173a3d9c7b3078d1f1632986bd8cc211fa1e9c3d307ed0c46b0d8311166d0c4e114836286231af41d182a519aa18bc5a391830e5609bcac387750caa46440b3815302be047cb1d8b4b0b6a1c8c59d8c5715be2a0426e83e308823aec7f3855906260c443e24b47854a08ec3ad8167168e1a44ac386ff0e064b7413b9178968f0a9466a96230c5e22bcb1d963920712cdeb0d86bd07460a9411d825d0c5e44ec1c2827704ea1c0c15f82cd0eea044432c81870b3e169c2544adb8d2251ba35ed63302a60e8c0b3900923061cacac387750caa19c48c8963d168e2cdc56d84dd07c615ac22090772036156412786bcac7b0a6c5a58b3b15be0f8c2b5901aa3230afc1fb956307f200b4992807d00fe07548c88300ac772cec2b58adea0132d64b1c829b0eb640147fd837d169640243058b3b16a615acb1b8adea0130a6c80494810c5a3e6c0e58a4f0ad628f4b1bc69122f558ce1d196332c6e58e61cb8a60ac6f0e8ca2a81d916b20a6c7cd8a612c6b072c5a55633857e1cac8bfd17f070958c634d86beac37586c8c387a0ac3b37847af81951d4d31ce26e856b088231ccb0e4e2789e6389a66ac3a919a930468d186790d3608cc44792ad1822066463b537d8322064c1338c7726f958bea64960d07e158b61e983f0a41b48341c0562b9e7605bc71456298d1e589e2ac843f0cdd38a68088e291e7613cc2d2900eac4b38a4279900eac4729841a58a80ac43052c08847f9872e1fe2b0fc07f0a9158768e58558ac370e8c3d056198ce6182ca4f88912729585e35a82849f0f198c333866d1f0d3f3e3178fcf0a914ea611582ac94470a6c1478a22a2b31d249d45063a2b2158282ad0631d3a142482a46af8d5e07d40e294810c013f3e03c8fcea0c3418471c84f5209d585626e8558ac27038415656119dfe13cc705560f8c6a177ab06d4c900fe10d40e985deac17525433190eea37716148dd56098cf2095ab03c46701f158161b18304a983034c15651dda98247741c354c98bca53240e956038e6a2ba28f6c57f23d94bd62be877c90434a0426f857925ea23a218bc1e3062e098c8d18820a387499c44691c30b9558060a18120abff182435f55fd8476463aafdd3f3024a04fc18155f9822a15ec76952cd8b124b32afbc7372206450c8e08649224557d611c81f303891bc694788d72286440c38e867b26060db43788649238157ce39b8a6eabe319ec38e85caa7db1a6c9f655efabd646642b1856509d6115c01755ed83ee0712af5c4e908aa1582af4c03d00e200ec037836305fd155e220856f0aae4c825e1cbc306014566389866e89a313448ac51db8d4e476aaf3c71d160d57761c586732bba57964149378aacb1a641cb829b2ac9578e1cb828f2bc308cc95355df871e08dc947912d224557760e58235292d576e1c7876111ae450c39b91230c924c32adac6492b69446e2be81590f621df432486470dde446a8e4c2932391576634f860b27d946b63b091ad112d575689491ad2719526e271949aa8e70b141c248cf8ee61964467530da61a470292bc4d524ad4e3ea34912d271d4de6159839128e545a62df91688cd31d6c9bc409d8cd20272991c675264556ee33a95ba89af00fc26b490f883e243a07cc0c701f15566106955885d7052417553d38d224f4a64fc13b193d4ac63ad92b0a56b013c95a54a38e6e528a995c71f2655478e33a91e2a7db19d49f65567871a559a7fec57f1ff944c62bf9130823301bc08c543d845a50f29eac64327a9572e3ae93e8a45f1c8c91755c98d324872a2ec42728b9510e2189442a45b012c916425b826a096aabac4212ae901861108060ab8f04cc08353698afa4da246dc56d11b506e62dd81b8ab8710cc2a443cf8b720f3a0ebc22703ad11de21c8476a34310e48d0541b874a506a8c1c3a123055036113940cab2b04fcaca5579886a55e2296c2210a5955a63a19568a87f0524a1f546581ea5192a49c68729254f263a493c8a7eb02ec9fa556b84460752621c0c118852eae0668baaa7e7050c9f945f18e6617c245ec21d117951c6067956a8437086ca38433380820cca02ac42900a9570621994eaa86b1d04a1a5181807a4602a51d4a32245027619b809d02d956de1c582932b6d56fe0ca81971bb148561cc8293242a507a991d323243950de1619436916347ac458815f070956ee986921cab7320c43da8558a89f04dca2755b7a4d622faadad14306d14bbe31492eea7a320cc1b746398c7219049e855b38e92181a8dec229237956be1f98027015556ae21c86d52b4708ac31b55a1918a207418b559f87e20b241fa5597886e1522ac6c3a90545561e3488774aa57010c09887bea6eb))))) (q (q (q (ReplayFast.packedGroup 6 0x95405081c7114243bc59c48a193aa276435985851d160b0411c81c503ba09bc45087990e862c8a877ca9d21de2b72830c26f03893a2e2c295ee9c673a2c7199060a6b31d4c0ac8f3f8ad6110479f4aa78e8245e243fc58510fd1946223963c8a9b19442a6821f0f3a1e6c5538b5705364d6453f83af10763bb42c2815916714d663ce879b16ae0a6c11a8679071a27544ec82b7250620bc4168805103e582412a80a1038e4f9459c85852bde44ac1608239038a4d6459153e58d661e6c3ab8159153a2fe47768add0f1612fc22384a3239612243478054a737065c1e251cb888e5114b1e46518a9a087c328516b847207d40e246518ca22a9c0a986b30f3a1e6c5ab838d046a4cbc14d882f100a582405090ef8b1612fc22384a318e7122421484808ca32a9c3a981530f3a1e6c639858502ca57ac41d89d913aa2d5c53f9199286e0e3433c8235265e0a6c15b8239105e20b442d8805103e09540e381c503ba07d44508b51164616dc34b8851087e1942639caa70f362b7459c8b35871a08d454e4aa78f362aa2510c58b107527ce0b680ed031920ee35983af21dd153610f96450f361e7495b89f3155228942a685850aca591c21f883b15b915363cd8aa9071a289459c8c730a9927ce3ce879b256e2a9c5108237071a230459a8159153a3bb456c878b0f1227cc77884bf088e0f1c25181ab032e16aca6d8e5e98e708dc3ce879b256e05649cd8eed13e620bc3c583c7234631cc7784c7789022fde05480a7016d2a7626e81590ad61104adc91089183161441ec4510ac920ee1c6869b046e1d4c33b8bf70f664df463b883d078d153634d82370ea61e743cd92b70a9a2b2c54e867717ee162c3d98c771076372c133849910161edc6a5835f1182117241dc7b320261e2463b80ad03220f1c8b5883b0b4e3bbe254843f111d1ece0cf81930f66099a5fbc6770d3608dc3a98bf706da20bc402888d111e582422ec45d0d81153634d879b02b23bb43c58ef10cf21532639c199255915360ac8bf7046e1d4c7778c730a9a472c9f28650ac8f1614a615645843e054c3cd879d15522d5c51292b70ea608dc34d838d0cf24cbc41791432346223441b92ad0d820f1c05684af03561ac42c584a9087e3042acfd1e10d82182425785e32b3e10cc2d5563b899a0fd2b15d6090142589625f941693e720e4892883b23464adc9978aa713e608cc95686b10b16111c056963cac23449499755bf805605b29f2c85b27352a761c68a9ca3970e345454d5ba0b611946ad504d8cb21b72813c43f0ab13a3e0e58b4c966f15ac59b4dc99e8a37240ca8e8e9f9f01ec03a82a29ec303640554f4389921b7279fd1cb1fe1087e10f879d1e631e7c5ad4e739e8e3b5c0ce8e6e862308a4151421f843e0c426d2cda51ce606847b04ee3877e3622754c0f300bd3a2e83084f309ee4132744d6111df938de6e881951d2d378e6d68e7b03423e226c4cde31d5206646c44de3832e06546f14e299c523a22719ce3309e238da744cf571ce206846d14e29ab7e3a840cc8d869c4f3b647ab819d1ce1370e77181911b650bf61de800905f9087e3cd821f051a4adc1d686b31b86162c8774dc3875a08ec9bf86b30f360d74b1f8dc31c4e484c3cc904502e61d0c7a7889f032e3a5a713c59f1c523f9c0bb8e309b870eb4772913b1dee167c2c482cd1e9e049c50ac18f1d2d087e3cd8a15043e0eb411d86b326fe370c31788d91c4e58fc162874521de0d042c493a29c4f057c1d6823b26fe18bc08888d90d6638c471487990e86410c7e78e269c53165c8218e2789e641026e1c3ad04764dfc359879b1b86335487781772022165cb124dc386ba58fc7f5421f942a059c0b1815f0eb638a41ba837b07560df410f42fd9b860bf402f811f1fea01d40cc92ed1b810bf679c8e8927664bb210fc78b054a1e6c10f8dc316720bf4aa7811f028204fc7a28f4309e6384217ec2a51c4e1e6cb1f83490f121e1c3c582fd0b4a169c0d9817102de0c0c37f87010e5a14cc745848900aa55b2745c6930cde0f4c745857b16453a2e815902709e2407217ecf45182645acb15856b0af64bb403c8075019e03540c68d270b563d0412880f90a923cc479f82fd0a21370e1de9007032e06647458dc31c4b047c03a92ec843f1e6c3c587870f120a94712835d00be57a49d992ed1d1258ac2d285a702e24d0c034821f044a46c48b281c50e5a00bc9f2963b001e1222b1dc693089e19bab15d16b1cde06846d04e89ac76065c6c2c1991b0938967fa8e251d123ce40d08f37298a3702712d54f023e04fc712556f83ba22a2714ca151c524fd63a291798b1655ba714c2a52c56162c8098593113e065c7464a158f3628541d68ee5276a44ec9b18597059a0d74b1f90411fd6410c31784f3022238c250ac79b1c521e2c1d5917927ea28529d9c07700ea0d8a50ac79b1c521e2c1d591790f120a943ad8a15057e0e1432d86670cda4eccb229649030e3b5c8b5810d021e067408f8e6eac8b0ef43d253b38f361e2c50a8789054a4eccb2296472c93169c0d990f70951591e0c38ed722d604340ce805f1cdd59160d58187021a043c02f836300ee43dcb1d8193032e397a9d9cee91fea4ecc0cf8f371b82590e0d990f6942b0a941ae963f142a4ecc8d1883b079145e6152839f06ba58fc7748ff522f244ac2b184eb024e) (ReplayFast.packedGroup 6 0x494c1e1834b14b60e7c17e461391ba1d8a308c1530aa90d361478a10861b110423741e980220c348908011061a16143d2871f0f1207a453283af13e20a4c34d93150466478c46f84af234656dc13341e98f121e1c008830d0b0a1e9449f893b0cea1c7cae5829b262a153446f88e3069622344549135145e27c41e381ab2bde57ac11c82c103d22a8c0fa8601038a181c2178227039e18da0f4c29b0d2e527c54f872d03d10c363d28939127a2a6c1a68aa715464fd453295cb0d2e1c7c33a856d0ebe237c44691e10c22184c8f1829b0e9a137446e93650e76238c89a88d724561ebc1e3854d027206bcb24830d0f7e17cc4329582869b1c7c33a87a5153615b43af88e3226a235c91588df111a201449c893d0e9a1e2c1a68a65107627c414993ed2b960a942a69253043206ac09c81af2c92496c608434d8e3e19d454d856d0ebe238c89a88d72456237c446880509ba24e449e95cb053615341e3834d069e06bcb24925b2216064c2ac525b8536193c32384452c12478436080a5084a496a454d1a311524d840f18aa29dd728ac41d89e88f4b1e943d9c16711811e96ada87a52666237c46b888d24561ecc77596670ada13742c594352ade3b9441d81532c522284536556fa7ea27ba775c7b30692162c99988df23463bac53a8745058a55bc19f4eeb8d360a4c99988d72456237c44691a3100a15b426e8eeb0e8a0b1419f8f3103ba054c2ac864f04c53baea1a869b0cea1d34b32965e8f67162c3d9834b2666235c7758a13277a292a775c34b053613742b6922b07363bac11d96552c4d3bae15289e9073e3fea3d9c25d054a162c99988df234650d477587b3165d3bae149856d20211ece0f188a88f4b1c7c3c583ad07560a943d28a7513de0a6c98a82330ada137434d88df11ae483c8d1922b2cee099c0cc85548f4b0d2c38f87b313d20e6c14d9315073e238c89a83c705fb0bf43d247b386961c7c149869b2ce2292c1cf839b262a08cc80388e30f6644d477582fd24a559c634d82930cea1c7c2b684dd0ebe237c46b88e3234648ac89a96712cee0e6c1e35677832606442a9864f04cd59c62ac85550c9e099c0cc9252ac4f1acc3ab8ee5270a054c3839626accf4fd453a56298eae29ec4f7949f0d6608ec9c28ee514f21c1c0a99628accb19d4149869b0d8212bca1a874d14f60e6ca4f82330b6e29e48fc96090d1e10fc05084830d62164c8a684a2acbf29b453d82330882599ab2ad37f03dd592645081930c45582e1cf9334ab6f02b4293533f8d664cfaa6ec31906360ae402294dd03cd56d638f854d8a9a4c52acfc167225551d61e08f68a7a3039c082539d806600dc27e526b90ca211c1f34f3f8d1e1782798c2c507564e74a5f488b87564fd2361d1350bbf064c1e3454d91c644d42a645bb8756582a2a6c39b28e900462a68f31002116e602a84a2843f16dcb244011843e153455585b916b200445ad829b046a19e4530838b0d221d549bc95dd105e2d2c402888d0b7a1ca412a96092cbe071c05085df0bca182421a86c28b7315345ac80111ffe2d6a0f4c1cf2b3d004610f854d1556222cb388a6107160acc56f93e713ba27843aa829b0022289c0f485b90b762d2c34690628b7759dc8d58a9d2b6a224a2dcc54d15be298410f8aab07160acc59d823502b24f420f4c21f0a9a2aac530962324d50046530838b0cee277c4ed82370d3656dc45f83492c460d2c41791430022468c44688371676098c36083c703ba12bc0d5914708a2160c89787170e1215942d595730685004622087270cee1d4c11b869b2b6e22fc79f8351105e056c0ae91a3111e098c2db85b90b7607a43fd8010abeb0b1cafa519f88a25952419c159114220cc9dc423d847a08e40174c578e7a231a54ec7230cee315c8d5488b8536087c2a68aab2ce21cac1d2919f0eea1964b32838d0e4616d456f8a9d23722c9426d967515020af4b3b91ab111622740e3913525260c02b3bc6090c1650745a956758ea60adc941873d22912a7611a838d15be2a7459d5665871a0a94b32567387c61c8c2da84410ad619dc93387ad111e46ac35c846cace315343d044fb81fe13eab37c23706d94bbe39692eeacdb19fc93388052cd2095cb35c3db01421222b34c67f0b91599e2db91f8a90b52149d65665876e3feab31c4e30e315986915914321fd4eb62b593acacbf00b41f694c8a0c71ad422885832bde08e4831565d83220f1ab2dc7490c0948a635a9228acb307e419f56578e9207e41a156558b0615927ffc6912835355e35a84a29177355c2318d528d871b0c35f84af0d2a3ffa445c6790b96227444588071176095432486beaca7201412b56518e02451a9e8d3d1114149ae1c6926b26f1409e8138484ac9f12640c2564d905a156432588c6ac9718bc18953618d36468c44688a926c24782b24c739118d59168d1888d04c61afc9b0c1dd26c158f6a6d84a49e7f137434d82370ea619dc4508f3f0dda1bd487755b98d561d043004a218d6219422a6c21f0a9a1e6c1d3879d15522d5c52f838b046a0a6c9bc882f2286468c41b83c3078e58fc51082a5144a3fec956878b0332401a9f2c0ed022143be3a988831112231c42d864d06e13fc621983f0914315ac7f8454d8f3a1e6c10f854d054a2aa45ab8a2114fe08d433c838d0d660a3415b9283105e20b4402881f2c12)) (q (ReplayFast.packedGroup 6 0x4c42b52c6a123815a8e3a4926cad431a0c91f569f872e2342b08c1cb0cfe173aa4cc43f09822354a0b847f015201547c346f982b24cba326c64d0df2231c42d88eb29314f56b0888e88c9b19349ea569d873e3352b4dcde503323d8a456c6a911595a66843907b09ea3912b4bc68307364c32b4ac43529d55a4e2be9310ad230874151568fa81e4a62b46c68b007e00e4b4151378746059c89b542180f25082b45c59123095a2634883a30ee543d60b390f48b1f163c8fb5687a12237940d08eaa89d3188436e423d88964c9c90184e909d608f433754178d161304a0b534587364d12b42cde71d6606547b456838982111c241568188620fe2b3fc02300ea02aa19bc337013605b2b3ec38d06d159ee1d18cd4acf30eb496e5631852658c2b3bc43307f159c60ac88a0accb0a3c34d86c0aca700fc01e85e4a45f18249cc4e3789ba48ba608c1a11cc10f1671b8f4e83d3553c714401180221c7c0f4879d078a3044267868b0896121405089dd13c21d641cd920f20c6289a608c3c503d21e740088adf2ca62aac38f86810ae21d7c46b91431822467ab29cfdd07894e96032802ea563059c11d92e6a41f1a0c98a828f0466594c46f4fdd82ce467a1e2c1e90f3a2cec0088fdd078943f6310941c878b0f140f4879d1675315e35483b8878b0f140f4879d15550f161e28c56a04f1d2c95843c589ba00442b681e90d16133c3ce86b70e3e409c1cd876311ba238c87e886b226a4ed41e2871f0ada1d8c267868b21fa1d6c907824128820dcc0bf80a91e223da405b81911bcd483e38f856d0ec6235c91588df23461374b328a27051e483cb3b81932749599e1478a26accb15b460488d4878b4e749da82c508b241fc1c2866d0482510423f80a907b602dc27c84fd1bc2108c07f81370082030425e818710ca06ac3df83c7042a0f12918c7d910c943f646b922b11ba21ac26e856d0e3e054c2ac956f087e15dc242847f02e20f6c2d5853b09f1409e0f484dd002215b434584cf0f3a1c7c918835d2c460e6c3b1903911ae48ac8138eff0e3e15b43b188e3226a235c915835d2c4640e4647875b20860f141b996650d5219bc21f90fcaccb0d74b1183b92085409e0a98179204d48c6008856d073e0e6c83980110e3e15b40f4879d07361d8c46b922b073e328c15f84dd0d1648343ad815306fa15641dc843f2461315e0f4879d15be07a43ce8c571675597e0a188ae98af07a43ce8aab002207a43ce965518ae00440f4879d0e3e1a043af88d7245622840a993b5144e5924907565d80ee18ca62bc1e90f3a5974008965507362b7c0f4879d2c4607a43ce8b3b00221c7c62b8762acbb07a43ce8aab03d21e7456f80110e3e07a43ce96552cba1d8c46b922b073e0afc906815311422ceab2ec39b002159562b8856d159958ee8969378ac5312148a5d63b090d18ee1c7874d056e1cf431d914b0ec156de15b871f2b6d589e21385faac2b12fc2d549ef871e27baafec6ad0bfd572ea1b8718843f1c7c3a684db043d1bd632686f506d156de26d95fcab6b42242cf8f5ea67f109499f556f8ada4e1a9b2c56d2c294cfe0638182a5cf0afc973532d884a1efa92dc7010acd466e35a84a8a24708cca4b50fd8326442a746c4250969315e471913511ae48acb2483c489f716ac0c3853b09f507a6008875d03d21e8243fc4af23c520f61528e8c83d300440f4887f071e1c7c41e858518ae2cca41ec38f0e3e448c3b188d722860bf4599883d143e20ec53e935502a60adc895856326de136487e483d871e20f4b3751238e3e15c42b68ad71666530c0a988b320c344b498a502b833637ea7eec38f1dd71c7c62bc56d13df56d43b1487f802207a42c5887e9153466c1aa487f90fe22a441d871f071e19d43b088e3226a235c8a188df13de284c41e932c93df468c87f487f8e3e0e3c33a876111ae450c91588dd10fe15dc2c4858513de0bf453a49ef871e1c7c3a682b722461934327910b161a136c62b487f8e3e0e3c33a876111be468c44688d72286238c89a956f11ba27bc8158fdd10fe448453a487f871e1c7c9aa8eeb02a6136c43f9627267e2c327eec57125063f72815d4350e3e0e3c33a876111be468c44688d72286238c89a956f11ba21ac402874d0ada13749ce8eeb124e29ec34b823505361534b04825523c649041e382110272031c220925a9dd750d43a682b726ca43f450d87310d661e624f7c71f071e19d43b088df2346223446b914311c644d4ab788051152572cadb8925125227bc53a95ef04723bac16082350536095481581c720c13bae77593b9107b054c41e5627856e284c2b1912b09b2282cafec73d21f9572e38f838f0cea1d8446b91430ae256dc7eeca751fba29b2adbc71f071e19d43b088d722864a0aadac2fd11ad55be33a838f046e0a4c9c7869b27b64fb41319123078e0f0c3608041017a0834491813906aa10948cd502b853640ac99753f582a64cba815c3c7032640aa17ed14324560e3c17e51bb809a013c30350ff85261a6cb37965d27b53f76a618c1182a622ca49ed66111ad22a638f838f0cea1e963b088d7228648ac17ec56d21fd07a600881e9154a222c38f931511c644d446e839b05fa1e948dd8b328f4b1c7c3a684dd154e29f45a793650562296c9bf839f2bfa08fc50f82031fb90bf61cd8a7d0f160eb450f82a5051e) (q (ReplayFast.packedGroup 6 0xbf45558169167615b43d0887082d30bf4555870126622c2459f8adf0e562d6c17e8aab16b227844ee872d0e021bfc37e86fb10a2237c93391ab0c12182c5a984510d5a17fc20685830ad205ac0b4823f0d2619ba87fc5712356497c3b342fd8e562d6c5848b59167e1c041c7928f11be235c47192672346450c17e913521fe2cec51395d92d422b7c99388b2ad4315c48d58609283a4e6454095b7164957665ac872b16b62cfc1c7928f11be2234a4f8b52a8d3576457f4b3f8e5a2cfc5a5977b15f12cfe39697710e362cfc50b93170d4247b44728b15225e2caa59fc72d167e2a7cbc8969d14f12cfe396979114f25dc438d838f2d42285c59f88e9102251a259fd1ed24222c549108b3ea8d31cb4a348af8af235dc41cd872d0df62be4bc887772e0d5e4639697710e362d2cadd8b452f22235c98a57918e6e5e443968af92ee21bfc37e9103243e285c11d88d515a25e4cb5a8b2aaf2744bc8f68b14ad4f1cdcb5357918e5a5dc438d9061153d4d169a29314af1f181c2ff94cb03e218dabc6c3a919aa0bccb2c578b885e089c31b57898d5a52ba438c39f10e15e1e4509785a34e2142b2cc7030df65962bc1d15929b643c2bc0c40b0a715dfe3318798aef71ddcbbd577d8d4a520abbdc0112ef31bec95c57778d1622b2a34d4692ee15dd62c1931eaee7034405b570780224ae2b7fd7072dfd5dc6396872b1691231626d8735056e2312bb7c6b70f415db6548906114dd5dae26f81590ab55da63bb8010a9d3182c5a44247848e11c230ed4e90c395d9e311948927055d9635884a2aec7128cbb0c42d08215d7e22885910ac15d7606e82acaeb702540b657598e3a4c52babc5872b29569621c95a4aeab38040ca8ed2aea708e491457518f625d3e46d88e8ae9b1a64472574b8f364b4aba4c433007e012406991bcaab306dcaac5747833a3a7a084c13701ce0422b54c68b2d515d168d583e329095d0e00892d2ae831aa4a5c56d58aee5b5287ad0f511995cfe0a992e6a47b1304353923ca36b08ec8da55f1abe2497c99052978d164a5ab9ec0e50f8141868309282ae77110444756d18b7a5b42b60c3a32d8122b63ad88acad7b1d54b5e52298eb248a28edc4c923b50466033811889d31a1c27453838e464e0ab63c7332d8d214638f8850ad071a2cb4151ab8e4646aaaf3c7232bcd57b616395eca72b19fc9ca571d8f365a2a466c3a302ce0e14381971d11995126022944889570d24255427d841a09f2b9cc1330f815a2e2c297390eda5a2c37d866129055ce62c286530cb2520c3848560a3ef16248fb57378ae256da563c56d0ae22b1ab9ac4dd0ada0dc2b99c4cf090a1224a158449065652e2421c68b0db2210c36f57318b121d0cb9457058982128a9bbc4cf26ee16a40d89704ae5f089c17f572d895e1212b95c4cf26ee16a435e9234ae531e448b98794ae4f12fc2d7572584de5a42b84c3a52e115c8e3cd92f2a5ff4bfc23857218d1a594ab8fc6210bc139362788e4cae3b19643ba54918f3a5242b8dc5872c2952462c49490ae334494b8bc23706d14c061c793010ec511be0a9846eade31d1cb7857158d121e7c3b9571387a20fca9c9d12523e24e4ab88c6a7094d13a635184e8ae1f1b74a52c47f0c1252927efc6a71fbd215e42b83fea7274e4c2ad570d88a2159ab85c7530d4208dc44757098e561dc2b83c1b108a2160c35384c9225e128ca6b85a8ae0b152435ec68b099e10ec21986bd29715c0e2b58972ae0312647b0845309515bfe26496eca24f161c2d4511b9102449c88d56fd8afe2c3ab7dc85b11e220c43da84df0af21de4323855aadf340fc82184671aa15bde3548286adeb19b41434109a6720422b79c6890f3e4a12b78c40f0a714b462b185650e024b42b77c0cd0f755bb62c185aead4f0adcb5356ebadd205442d656e98b5a565c2d7562181da5882b73c6a30c054dde26785ae89f7161c9bb446f89f60624257846eadc3029c2268484adb71a3c8f5802f07da11fab45d6db0ed9593600e96e086e30adc3a8815921de59341b851918b2211448c8968aadcb03d409348cb8af6232ab71c7010cb2159aaddc6992b75597603c965cadc3019c08856df84524622237c0a108dd5b7622595872db71c042b056d9846a528a993c153264d44ae271858d2daa44aaa79d15f05090dc6a798370adaf08d41ca9469225a0da2b6ac747081e52a4aa78538a293088410048cb856e1d4c26e815921de156c325c64f0c96452446550ef856e056487756d3a2824a02b68c5bf0c5a3402afec67305224e5440192a6aa031d24afe45cb856608d40e5836f2a020b92169c2d30b95154e46388830aa55b3e8a18892847b1aa43ac868b04794cf61ca933d27155b3634385dcad9707cc19f56c991d2204489456c78d3a17caa34c39527d54d76159935d28d1583e0c3818d011e05b2b06c1d32c1a583a428c5712585163e42886610b1d5b1606a92ecad87559c3ff42ed85da1c62b60c167070a19b42b356bf807a00ec18356bd8e5651da9a2d1e526895aee20787470d5a532ab5ad6b525e95ae61c3870b0f315ade0a988a0a3d347a431156b591d247c42be8622ad6718849cc539182b215f49c88554ad6351fc1fc84310db15abe1149342ad5b395c87184f521795aae35396a989821b72326c74f0c995a9e31c95daa21b19e488653118af2) (ReplayFast.packedGroup 6 0x2cbc2bb8b0d263a52a4b78840f08a6113c2a3811d29b2181a238c2f30e5627744f08aab08e2582c59d44718e562c2459f823d0cf61c6c2b6875f0e5608f4584856d09ba00444ef89db167e19ec0b486b70e36237c46e92670f5a21ac1cd85c915be11041f190ff270613f4236847109f2084c09b8425018e498a2e4c6ff02d2132459f871b0dfa48f494c88d50c120a34118966c85e71cac59f823d0cf61c6c1c7965105e62c243d28b3a85e708f41c78b3f0cf61c6c91f928f11ae440c8a185170aee0bcc88d8a128a2f1ec43be86490a2d0bce11e8b3f071e19ec38d95db05e6446c53a42f3847a0e3c179911b15e50bce0b486a9047a2cfc1c7928f11be499c33d871b212e1bfc37e89cd283a488430490ff0b920bcc4eb868b2395275e564930115810bce38191592cb25e0caca82f320e213d471e49cda2362cba4e4c6070c65232e2b6856f157123163ce977c8e5723140b4423d8e5605a411e8b5b118b1bec3c0c79d25711cb639e88ca875f1e7491b423d82d21cac38d8b3f0d6e274c4eb8b07075e1e0459c857d0c3a2b7411e8a25110e130422386a70d162cfc396871b0dfe1bf41ed8055094e4fbc36e8609271a4a54b3448878982111c345847e90e318cc37047818e561e0455489d513b2582a3c0c72b10e21e044e68b388f031cac11e8781164615fc39a877d11d247c458384db02d221c4345872d0dfe1bf40ac94990ab51e06438872b047a28944438b390afa0564462878109f62d42462c72b160e13740b4868b167e1c6c37f86fd11da23a493391f10ab618fc21f86a709825c3c2c3940e910f526c438c72b15ba1cac5838701167e16d41d7823d144a1a8433e9359228e2ce227ec4dd07c615ac27e436d81ca04ac9e3423d82d20db4345872b10e22aa459f871b0df6111c260867f047a2ce4443934a847b1cac1b6816910e22aa44ea89d9118a4fd411e48c58e5605a41b684c1167e19fc223868b10e22aa438d86fb110f20bc93394a510b623c4416881f110e48445a8436d8e560db42be857f167244bc591436d8e562cfc58383af15ba21c4554816913ae274c35b871b0e02187459c845106da2d44399869d0ef223a489289c9265d0db63958b3f160e2b744388aa90e9e05a42da871b0df60db493391ab0c1250749cc888714fe2c8c462881c86db1cac1d7845110e22aa4380882f071a0db44e4c1530acd221ea0e939924da29fc59181dd26b521c639583af02d22cfc38d8871110e4ac459c4887960e2b744eb89d30d6e15f430ec4410ad6137433e83e30e9e16d4bb386231c6e221444192670f5a223c43591ab08e211b434e84fd0426109406381370c3921c611d81690dfe1bf446a43af8e562c1c11886490c9e0ebc59c84dd046a08cc5548a25073e4b9c66a815314fe15f4443855a8b1b0f8ca429382875f1cac11a8aa9073e1cac11a8aa90e0608c4987416990e205a41d78b0315e61a644e491c32c061ccc2c68afea3872a4459f872b160e19ec4b689710e364c341c49334939305a41d78b3f0e562c1c33d871b1392576c53749c982d20ebc5818699167e1cac583867b0e360e3c91f9097261a280457f92212c050ebeb28887102d227242bf8b0d16664a0459f871b075e15c48e18ac8875f59444388169139215fc5868b330d322cfc940867b0e364c8c90b8a75075e2cba8e1c6990cf613ec597860b0e66484498691c311d94a06438872b2ca22ce2917c62d21d9475e46b91030f61272643896510e562ce40b489c90d322cfc3d8912b91d22044bac49c990e205a43bb8b3f0e5a1cac37d8b331392237c46b9267220644645a7912b15ae0f8c8d586090b061ab42ff80550f4242fa895c871166627363809774939321c459989cd13921cac5ab8b3f251e582c1c78aa48b1b1ab4228872d0e021bec2c6912b081e4c74a549221279210dcbc7487182d21cac37d8871160e2d5c26e8699245e2c8c39a8579250223b4475888d08b64c445a886ad23ae4d8451251d78e564c445a886ad0df64784304941d0bfe475c53f5311a93e2cfa917cb3f0e5621c45ab8169160e1ddc3d0872d0b0e48bc9888add09f618b4993c57d21d94c4626e8b3f0e5a1c6c38086fb07c615ac963853b295214bc3168055218148be304860b27322d42438c169167e21c42b6932111be235c933910326224c9c472869d0d322b5c5a7922f23554c9e988816909f64c9c34e8699169d4c9e0b48b3f10e215b499088d722062392988c16910e24c0459f856d2642235c881974d16414c0639a931090e31c6c0b48b0310e229bc34c8b3f0cf64c0455c856f0882485c4108aff15d20ebe91083aea6031c6c0b48b030d322cfc33d839b2d2e425cb0184fb15fd21c634c87372d2d0ebe356872d0e021bec2c394a9081e15149e4978e85fb1a643d8416990e2111c0b486b105fa1cb438d86fb2572162c8bc84bf0ca2128c02a801109122fdc1d683af2ed94af6119829125590bf639582fc90e31cac43882fd85fa2c1a438c1690e020bf455c88712ebe2bca438c4410ade1c6c96188df11ae238c446922b226a15a457481690d622c0c59f867b0e361c0c38086fb0b1645e443885590dee4c0454883ad07562804a57946890e32c0c3a6815302b22a4489d92e714020a94118869b05264df492945698af64af217ec0112ef205a20b5c2510ecd05a6584872b16b6)))) (q (q (ReplayFast.packedGroup 6 0x15f40f08b2104c20c645529369056e0c6c5a7869d22a223a43f2939286373b9c59984fb15ae59c45814319843e3b9c599857d063607845908ee71666087c2be8319169e13ecb2c8ad686330c6435a81e11642161c7738b33043e15f434e915111da1ebc18e96c707f614349678ad6863b087c18c86b503c22c842c38777063a06ac2868ad7088e12fc25185af0816101c3d083a327a6561a286c21f1dce2ccc2be873723d22c0a18ec1dd1dce2ccc10f857d22a223c489a88ef0fce0c6411d86b504c2068c0d2830f015a4eaa18cc1e11642087c39b830b1dce2ccc2be8777143e1a843be88e911e247c41dc93d50f6e078c5a7426183c22c842c38ee71666054c0ac8aa504c2087c1858ee7166615f43bb83b927025812130cee71666056455281e11642161c185821f0afa1ddc11d973f06ba296c1a5826107461e8483642619dce2ccc0ac8aa504765cfc52d835d043e15f41cb903a83c3087c39b8ee7166615f408a81e1143e09840a98159154a08ec9738a5b05620d2c18c881f11d652ba130c1151dce2ccc26f821f0afa09840d492170fd2191c7e642619dce2ccc26f821f0afa02b4130855b06371ed4153c8ef295d09a622384bf094d09860f08a1f0d6a04547738b3309be087c39b857d087e191c220915115ae23ac25f845b24c1078608a8ee71666137c10f87370afa272c4e386a10efa23ac47488ef08b647c43f392450a1a106413081e303c209a47fe855b035202f409d844310ae018a134c21f04ba13fc185877707723b9c5998159154a0c2c153883c84c3087c39b8ee7166615f43be88eb103e045418587771396271c9ad831d154a0ac452d89d7022a1cdc2be877d11d6207c18e82bb0572137c22d831b0a161434922841911de1f9c47491f10d423ff42ad81a9017a193c2218445220e1e8c10a87aa843f2d6410f8aa504c2287c6e2858b248509864448b2116b2087c552888b14fa04549b78ee7166615ec26f8751160609a413080ad0d62162c9298651169e2b5c2db8623103a220c52d881f23e617ca134cb59043e2a944458a7d1606078c9298b4e84c32c0c4458a7d04d20a3c13042699dce2ccc406880b103e47c4408927f0c46296c56b816922e23a1a130c2690c920982743d74b16ad17ce0f185e7057e05a4590811526de0c2c12e8ee7166615ec358858b2b9617cc56b91c32bf63a1c8af934f0601470e1c483a126da2d5a444cb590e861ac48e18b02903b0ac4393834b2b41087e5ac821f14fa1d146e292b88fcb1374581421f96b2162c5ac87e516ae0e3c8ef8ee7166605649aa882d056e0c2c1b393192e62087c5a747e5856e0c2c7738b3302b20d9c3cd93192e525cc49b886fb16424b4c26f857b022a2b5c9c984410fca20742ad81a3063222241de885b26a9087e590821f16054a1e34f9286914f0e5411a86a1114d598e39a96faacb3188c581560594fa296c1ae834b208957662b792c2a7ab3b9c59996bb09f62c0c9ac96b715ad3b9e8cf81531dce059c55293d5225e2c829eacb590afe1cd49ea877c9dcf11442c287770ac22c0c38497069b8b1ddc8ef483d9642045412e828f10790a9e12e889f024a049c9e5935900f601d401181fb016e0a9c6e28ee703223cec12f8f349dcf3b9c12f8eec9b8b0a3c6e255cb9d6a227c092812727963c4c03a80231ed602dc8e2c1911bd117ce34f8447097e128c8e883fb101a47142f954d98d6212b2a57c7b1112e1df490886a114fa1cd45a78a1f24422c823dbc7b723a1477e0088b02a337111c8cd45f1a422477c2f854a588561042a4cc6eb0ec1115e0b487590cca115cae5464d89b61cd432654858e1215743c8546983ee56caa07c0d305554fd60538486a1f316d433d90f9251d4fbe2df85bd0c650c36340856f06194f369339394a78f19d434c91c1846a0e54453c8a723821bac9e651c1a3821b94453537d8cea1d823b3c56f0ecd4a1e94381e324f6098a9b0c22703a94d66165823f070d4d360b48307060608949a1534b9d5606546f2532b9b9e065474a5323849a2d92990c769269a1afa88ac4df0af21cd488a5311811e00ba987c7592cc54c3611a967ca60f05a401e803b06094ac60b4946d021a338489e529582d201c401e803b00de5812940c68f0c6d49b60e791810c0e5e2c30052538022523291fc4472e0948be6ee8ea5032a3d6a90bd2170ab522ce1ca88b3225a4a3a90fd319245d479698a91e524a5485e44487e90351479e80f85c71f4d476e06982712d21470e2c480110f2144ae2b69320a0e30f8c428930726553dfe2be857f15c538de35384a2967f2cfc2d085a31f212cfe86d85a51efd275e0a99380939b102c25149278b0e14ca2e4c45123b511c634c91e686bf484459742f3888e1a9c267868b09460154a3742478c9e091a11ec23306bd05a611e871b262e172411e847105e605a4548857d11ca191c3af47a5a4222a8a0b4c5c908e215f40b4461dade2103c98e93c9023a486a0b4c23d08e244642e481690d6e2cfc38d91ed271a4bd447288970c92191c30e875f14025e3457f475f8ada442c3da939e8c3b57cc493892314f629c430e84fb14d91726b28847105e62a6c11e8b3f22560e7c0b484c90d4e08f438085c9142608ec66a92e714ea48448f68897165e5b54586472ba7322cba2e4c99b0e021becb5286a1243e48443d8873514ea) (q (ReplayFast.packedGroup 6 0x1b465fc8bfb07822fca04fca05013e30e4883953f015e477c38a85bd0dfe1b4418289df014205e41c483a7276a2fd462f8b4d212a28a262fd1290e42237c9079267272a28625faca5514c627b438e920e93bf30e438a86ff23be02bca9f8a05013e1b441829107071216f42df83a718be2fd46098c2f176a0b6c5908a5514b2298c1ba83a9251e277c4f688df03221a7c8d1877e8da3441c01d81812332538466c86650caa317c5fa8c7b16d61b442428c6b08ce2b84b2a8abc97eb0f049918c0c97a72f4c5c2819517e5277e5fa8bf9049a2d8a04fca05015e477c04f89df18521b4c61549df9ffa0ef464986d31929027e61c953f0e0e1c5437f89df074e4c1c1828177021a060404f911324753a3e10e91fc93bf3a3c937936d140a30e4a9f80af0cce1c542de85bf073e49e41c3936905464f3c03c80d9013e03ac31989dea6d308ac8ce89df988a16f4a728a5514c6277c0508184a4f354fc383871506ea504419f806d2d213a3e1c4953f015e477c33385bd07524ed49bf94112d1a278c48b89b512ba1c8433d90ff12e9281661c85bf0b862814747821d03fa49e49b493d382e64ed29b4c7150dfe0e9c0be8304a4f3477c5028e8f0b864db48c98c39015e199c38a86ff06025254743839b1ffb32a43698caa9d0f16f47438a629d1f281406e8c392a7e02bc8ef87070e2a0cfc7fe82a30dfe30e438a91df140a1c1c19f80af2a7e4db40a08ffd24f20c0406e830b04ba444c66a8e8f0102495c9b493ab87360e345565369882654546548c33190231345c88c9d087600d410881b703ca030465087eb027a1eaa93cc0dd0e2a1bfc0be83052b1a0e9a7fec1ab0cce1c542de8071053e08ac1db9411070a4b9c0be94e514aa298c4f6871d23c928168ef8655140a4a12747c9e3122e0e6c4044a058cce2814a9f91df0e0e19743328715185a169c2cf8e8f067e0d0c7fe93ef00e201dc93c94df236212a405a92ed070a0eda93cc65d0cca16fc2e095d109453ff62d386650caa01e421784351ffa11fca5b9595004603cc055818a9d1f167c33285a723be30b432e85bd24f128168ef865d0cca16f47478a05185a169c2cf927992de128a502c7150e0e0cfc74781ab18721c5437f817d060a0e9c9f383a9240200448f28a049d1f477c32a928498bf317c618824d16d93a1e5568e8f26d130e605791df0b7a170c7e6936129c630a4616c65d0caa1b6c2d386dc93bf1c740e589ed0736483a4dbc5bf0b821474208460f985a171c62840afa38616fc5a993ab1f9a3a1c5ad89b70e2a1bfc057830118660e6453040af9d0e2d6c4db89dd2a7e199438a85bd0caa170437f80af074e0c140c08b092c5231048cc9654815f3a1c4db8c312756277c4ed860d0c1e0a344ee953f23be1adc1cf8a6106a650449da8a270d3e578c11987ff24f2099c0579263099230e2743c9b70e2a1bfc0e393d51d0e4f4a9eac5c7038e2d6c4db89dd2a7e199438a85bd0caa170437f93d5074e0c140c09199161258a4b2a83f7198d4f560e387150dfe0c049e9c1cb14c14eae9b891dea72709345b853718c12195432e9370936f18248ef865d0caa26dc9b8d2610db526de93089b723be182432a865d0db23f3462385c7199a32fe21894ea936f477c30486550cba498436c85bd0b7e2d0c4db8cdd0bda31741918cbe936f16f44db89b501c208a438387150e1a16fc37f842b240e46f4a7c92b4a6df50441c2536d8e0e1c542df85c3068222f49ef523ba3b648ea9b5d4ff18194da61c88c32a6b703ac04691b0a69f199432a93f4a333170c2e09198a4ff195437f876ca3bf07848ef926180222c22929cbb509ea319a922c6550dfe05fc3ba51f3a3e6078290bc22123f9480e2de85bf00f201dc318520180222c2a8efd6d10b7e477a8ccd199240547ce2df8d0123bf470c3058b52a38716f45a551718d7631f28a8c0d30556444e383871504ea09c419f5107aa8a305c60a83bb18253ff638387130b3e16942974fcd8b7a170cab54ee7985254ec6094e87873e0c02582c0111609371633285bd0caa1704218848507ed001e00395c696b315ec9b64b4f81e655025a2c51d09452cce21d86309643321463283c11831131e32e866500fa131c0908407094d2c0e356840f2b652b5e16c82db1f752a9611995fc94b710e49f74a1f81ba0c424ebc4372401272e7998f45049a34ba4e3c65328c5222621a800a91070e3c3b248578df61c04324483d9bfe3b3c0ca8f8c903b1144a6c480d8d4e013c024844722251fa6355874123751f96033806b0a9112363538659091a1b623dbc42d2a6d08f6341823c8f5f00f4ac846ed84661a0c350874f0ade110445588df11ae223c88186ed2d491dfe119877e8c93012c02785388be712fc244450da322134ea42914688d709e487b44438886156a205c46b08c2223a18ec5010a0e3b4a18dc0eb26d50a9e02784d284c303640709440843f22fc41495e283c30c6c5ab82a714b6087c7738b330afa52bc0f08aa50716446a0f0c31b16ae0a9c52d88ed100a078453e82612cf6461c50f95e316890c6e10f8b031dce2ccc2be974f295d0a9e0b48b031dce2ccc10f857d06362a941d0958715ae0a9c311431b96063b9c5998fff166a2b5a18cc4bf0b510a9e3da8ee71666087c2be82a684c3087c7738b330afa0e8c5ab96c9295d078610f8ee71666) (ReplayFast.packedGroup 6 0x28ce5198b43897e1262590c0c9018a0eec60d8b7102fe326252cc0c716e228cc0608b949467199432a847f0931286611586d30c6127d61e08c6693db082c18781e4925f195437f877491ff02f40648b8c9013182c0f046db93ea063c0c88b8284c72ee41e08bb4815f1b4c47f409f813e2a04930809f015e080c7e6892f0e2a1bfc64a8c5d2c460c3c182831b17e1080e2df85c3043a07fa057c09f015e1b6c13183b5040627b41cf8a608db7202430486db26e21e824facbd503362e1a4f6c9ed10120b4436d892f013e588c3d0937119251b6e32e86550db647ca4f6c2d129e224bc2de834b2c6a30c248dc03b0b86170404a80ed005d098e32e8667050a0ecc65e40af815e080c48d839f0b7a286449785c303b2098c4f6491b815e202451485bd14321c7483089f49013080c1d2892f10123214101809f25e123fe90193a89013027cb1143b38b7e170c11081fe84070ecc64b892f190223fc48d8203101230e2101c09f125e080c64088ff122e30e2101c715190216fc37f82029237027c1da48ff8096013462643b3925e16f41d988ff003a019c94f891b02222eea47fc3b3072e245c1c68c3914650ece37f892f0e2a0c042de85c30766202e03481d487671c5433380af07660e1404f85bf0dfe24bc180915f0cba0e344fa8fcd24950ece04f85bf0dfe24bc38a830122be0c0c983865d0cce195407691b1012a202c1d983670eea0ed41458a28876724bc38a93070dfe0c0c07691b1013e16fc180915f0765202e4978715260e1bfc18180ed2362027c2df830122be0e3c1d9c095013e1974333941113ea0ed4145420386020c0c8af831b189902be04f85bf0b86097410180af0766313c743880b071a325a405c5bf0b86027c12e8203015e0ecc62781e3125e32141a58a5910160e945aa480b8b7e027c2e1825d040602bc1d98c4f0b7a078c5a195df1d0d02be59088ff1f9a02bc0f185bf0b7a2d0c38a8667070a24bc1cf8a5904c70d2c0e58c30815f1c5433388ff070a0e24590828d0b7e170c04f825d040624bc2de8c4b06960e8c1cf8a5914aa298c119869f04c602bc40548ff8b7e170c04f825d0406327412e809f0b7e23fc0f189c128212c8612e892f013e3d0c7fe83b916423194a62825f17253ff604f825d0cce1c541dc83869e8716fc2e1809f04ba080c64e4c4d97be0c3c6264e879546078c4fa4cef8b7a17047ff83f699b3336460e492f925e027ca1894ea977b2ef4213842519bd2ef65de8cf099b3303c2f68c28995311641fb4c9d8772313a63dc421084e3312623cc352a9a3142619c5bf0b86534a5e7ccc10b8e30da4e2cb7116ee13d45af492fa4c224bc6238c33013e197432a86db062605245e78b08925f311c619809f0cba19540a889c502a2197432a892e938b0c4c36d492f8626168436e48ff925e27140f188fe988f170c2de8ce118f6195437f87750f42311a63dcc470f42027c1d2835c98c353b45d64c5fa6d630a2623cc331a02333462385c7238531269298c6e9873199c38a936e986716fc04f822d0b7a4f5c3194c2fa72a2fd6b679378813f027c8ef879f17e92fee21d8b6e97eb49fc04f4a5b845a296a5b7c22b27dd2d361288c9895c32dc42338cc293bf304c1258c16815f2044947409f95c2480404f80af1a01027e57089df013e477c2de85bf0b8608b4a81863314b610ec5a6956b2a5e1c5437f91630b612d361168a5b0cba195490086de95c3027c05791df169a16f42df8b6f045a296c61f839b1872197432a8ae096df197432a8b6f04523d0a5b7cc3f17e92d365a680af24c234025a6c09f045a277c2de85bf169a18cc52d843b24c205fc2d84b4d813e477c116865d0e2a16f432a85c30dfe540c52d83072ad62b8693086de93bf027c2de85c313be2fec1ab81d5013e277c5fd8357015e19942de86550b7e2d3461f8c2f0c66296c21a848318662ab4570838d16de32642328c9c986716f42df839b18662dbc1268c61187354bc6554c2f96fa31141288ca8969b027c05786650e2616f432a85bf0b821bfc5a68c2f002216842cb84850ac22bdc1fb9201157a15bca1e8cf6985f16fc37f8c2f287a3402617c5bd0b7e10ccabe8d00969b2d346e294ea969b49844ef8bfb013e0d5c0578b4d14b634025a6c6650caa120c6748b7f199a2d345e7d4ef179d2fee04f80af19de540c1d38e8717eb0e6c65449df813e02bc4ef80790b7a16fc9f8957d16fa01dc2de85c303aa3114128839f1951277e5fa89df013e02bc8ef83112cce19742de86550b7e170c63d8b6b045a485c9b08633085e10d421d8031018631246178413087231a46338c6f008a081c36f8c6b079a04ec3dd801108ca4b6a5fac7070e2a0ea494e93b5013e477c33385bd26fe059ca08968d19de245c4f189b5134a25740e5928c93bf277c9da8cd502ee05cc04f80af0cca16f432a85bf18522d945d6822d0c6610d421d84391836120ca768c1f169b119455e4a0596ca304c1268c0c93bf027c3338715169a0e140af816317ea277c1888b65182e093c60949df82be058c5fa809f23be1c5437f8a1f140a30b44ef916497eb170c2e0806d27492d3604f91df0cce1c541cf8bf502e60e1c1928a0500da01945a64bf5813e0e7c057950318512d3638387130e2a1c3437f817d25660344502c311297a30b24efc5bd0b7e00f4a08806b2af9))) (q (ReplayFast.packedGroup 6 0x322410a821118ce3f3461a4003800602bc644813503ba2f8c07281e7020a1f8418441e7815e32242de85c305a2079a184c0e50086330c0578c89026a00cc2df85c10faa1f6c3ef92490826547c20b8cc1082213fc08b830b061e0ecc62841dd8006330c0578c89026a00cc025860d104e1f6c0ee89f5172a01043dd87c9061230d416d825b020a300c0718a1914b3170c2e0803926210c260018cc303ba00cc30680af191204d44fa8b9500821eec3e488270fb6012c2e185c1007a0c24168810501c6039c0178c03011e28665b88b210bad27d641387db009602bc64481350b7a170c4fa8c35007a2d3c60180e7020a0b440ec49f5904e1f6c4fa8c67009602bc644825b18062d3c01c939293eb012c0578c89026a3f3461a82db04b6041460180e3169e01bca2b9113023d07760578c89026a02e406680c1018e032c6338b9516e2306c0ee808d18a209c405b482780061f8441348bd843a09c48fe48278066000c661860d015e322409a924910a612ec0208b95008a314414d91db18cd18362098423082e18346624003815e32246278c1b13ea209c0018b94904f33345c98cae869f09d41524003989e306c001819118050c262de85c303b1079e16d81d91869000e0f38b71061230d40018b4c861316f42e181d9015e1c5407f86ff0606000e001882683cf000c0b88c1a800702bc64485bf0b860f046668caf18ce1b5c45e8c510006097415240af999a0d3c63380af18360324099830903ce00cc2df91610b42332c6628cc7042e31ec279973d0bb61f045f184ff01c6050c50c8122815f0d3c057482782e6306a412c27525d90d3e0f3822901c20ab436b8ccc861301141a78c3318a1079e0f38c67104a306c1df830919322dc4332865508fe05e424c8c0303222e52412c1e7015f319c05787d706122dc40b88c03198e4fdc61843098b7a170c1268ce11869079e0f38b710612306c7e6882718690c2652c8b95195e20940c88be31d52300a0f3ca59172a079c0bc8c0302fe064460d41e78b8616f4ab58c3514b208a40f380af0fae03fc32e86670e2a1bfc64c830705ba2d140478c0301ce0414099812b18362f8c50f830905152d16332865508fe3d82590cae1198d296611493cf195d28ce2de85c303a9209e5a68b71015e1f843e481731806331c57095888fc3296466140af815e079e6198323195d02be62887e117c604ac4138033008a079c3dd80af14662dc406280c318ce5abc60d4a33807231443f08be30256209c019804503ce1eec07f87130e2a32bc4128c67019202fc60d8b95009202340b8952283cf2f8c2098a3314b6079c6654a338b7a16fc59047e18fc228cc63347e1815e050c333865d051a311c1438125189a31441048045006616f42df8b45183604cc3f04b45828602bc333865d051a311c1438125189a3144104804500661c1c2c38b45198a471c09b84950f76108c6614b458b0e197433285a31689313638380cd0192330c60d8497092a168c8e34c47988e02e406280bf16e24f645ca4c4798a2082465780af18a2011401985bd0b7e311c3f0c7bb08261f82623c667026e3314aa783b125ce0d72590d57d2a3d28ce0a18313015f02bc50cc325195d209e104820d18ce2c8466547e1989a55f466540af8616314402287e100661c1c38a8be3068e04ac0728117104a319c1048a19199202bc4138b95032a306a057c827183603243dd84971986127c0574a1989fe16fc2e085050a123314bb08cc0904f16642ce8cc51986108cb774825845220949e78b94904b06540d08c1b1992167c6664355808a08343dd434f808a010c628832917c50776001825d03ba0c2c1878be3195e050409283b929220a920eecccd1f9a28640ee8fcd104a332ca90820b069201143838715068631342d38cc3069e0d544138a592491286661a83490e2a16f437f8a791432072c515817d0601286661a83490e2a1bfc5df830505b628aa412c0dd000609741158ccd0da60aaa001cccd000604e409e8c1b0b4a3312001ca33000620941058fcd008a30d4a9081b725c5000e001830b061e0c6c5f148258b7a16fc2098ccd143231745f18ccb2a3e079e20d8cc10922125466481a1172902be20b8cc08007000c60d8fcd104a0c3c5f18bbf186a0b6c0db81352a36082c0ee80451466333462e87bb0f561fbc3f58c4703ce02bc66585ed0c163304632842b085a330c64f8cc498cb16fc2e08411136e13fc2fd8cc498bb16f42df8413189a28646654c4d882631ec20d860d936e3302001cfcd104a0c3c5f18bbf186a0b6c0db81352a36082c0ee804518ba005400e80e3028204143ea87db0fd61fcc0f38c471466000c924914f0c1a332a412cbbf026a082c61a81b705b607943f5882506a90d3e168925d186a0b6c626400381ba28cc1a78002986333142d28ccc964316f42df952f1999000e661820b008a0d5441288270fd6079400181b7249230d4a8f8417007a088c8b78cc0869f03741058045061e0d3c62e8be3002a007407180eb177e546c08287db2492104c95f951e94672c846338a33172a03046188cc298bb0c2c187933b17c530c66188c1b189f169c6664c4d85ae2efc0be8c98946702e465787130caa09d49e792ed054a08acb86927314665a0c3cf8a13198e232c5124c31817a032c6578ccd172a330c5c9c2750dae0a925aac27527b1) (q (ReplayFast.packedGroup 6 0x42620d92488007000cae0810896d716f42e195132ad649da412c0d310492c862e887ba951f11645474af181ce1f02570c4ff0a0e56545f34a5989e6513caaa80e314b2302a0f3c04b03cd2a3e21184b5244a14fa084c0030b7a17041958003197e0422519c0c901862daa502c13b025a2fa2461c5070bb504260018109172916e6023804518a509f65908cd6821309f42dc81ab0e0e16ac0848a8f013d042600188c3021253ac03e8a050b7e28cc5a8827d035616ac5198003007e01248cc85bf165e2bfc9808587163928ce13e81ab0b5615dc0018049007e46642de911911d2204451997591656236c57c4a3384fa06ac2d585770212000c88c88ed24ce230c02494eb00fa281401f919914661c5432a85c30b821bfc5788ae12dc200bc5de810d060e0e241cf8b3922362aa25ded5e72c22297a570cae100052bc600188c329d601f450285bd16912a3e3c59178940b33bc1b249f5aed21e822dcc1ab0b61042613e81ab0b7204242d848c380fe53aa3bcc20523fa49da2dccb95000516ce065953c8a87199432e84a6821309f4001803f0b7a19542e18049233227d4a75807900fa01fc2a18ae12dc207542dc8b4f016e06ac0c3865d0cce1c5432a810911860e1c1d183ad0dba1e82084c1090356061c1c487150dfe0c142de85bf140a16cca84865d0caa16ac2c3858b024a027c88986dd151e446c57845b3835619742d985bd0caa16fc39385ab0aee161c2c58125013e444c3a786dd03c2509c34c84db0e6a1de447588c705665412502cc030f3e0e9a084cbbd19e233dc6498c0b19b6339c5e68c4529ca011c065803309e6084408445b98092000c01f865515c25b848d880e30e2a1bfc2e185bd29d601fc0ea83051b8a27d45de871301fa05e45fb8bbb140a300c6788cf7179a16e4aa94a0584fa197432a86dd04ea550a2a1c003009253ac03f803f04fa06ac33285bd0caa17041fb84850302150c61c919d140a550c2d5919d0e0e1c541a1878b0769281638387150b7e170c0fe81ff05020d022dcccf12a8e336a1b0cc6b0782322a13ec0030b720d8413e45438e2a16f42e186ff060253ac03f81d486c3197433285bd29d60154218859f094509f65df80030b7a17045c3832b197e30a45f28c0d042600d4024803f183e10942a195c1184209f46098ee7019a0d84a958bd501d646c40468a0497c70b448ce4361819a21942de85c1195212f213ec5432b82307c024803f0b7e170c2e088bd181e0d840638b65011a00bc0758bd504fa30549b6830f14f616ac24f8cd884fb150c02485c10b8600fc60f8361018e2d94046802f01d62f54ae08c2117ca303445e8c0f036e034c6148425045246242148c1d0a0e09f21b0cbe5181a22f460781b701a6150cae08c2103ba30a460f8425042600d4024803f0b8617041b08b65011a00bc0758bd502625124185830f182a05241894361981e01145f98c29183e10946068213006a16f42e0808717c61eec3e4836107ed2f8eae08c21027a04c460a8bd5233a0bc41288c168a8730a460f8425175a150c5b280c717c62fc409a8137182a5d246104bf197ca303445e8c0f008a30a410980350b7a17043dd87c917e22fcc654958897e3034c5f6c82518312f8e2a18be51409150e5d68543026e2fb22a1cc1f0a860334609952904ea30622a1cc2917ca30341098035183e10945f1924910f257046118bad084a3084279854297c716f40238be297db57046104be5997e3f3432e86551dce2e9636e81e08b732efc61580032b82000cb4a800317ca16e45d294eb0b0e127c03f8bed2a1e195432e86d903c233746748cf31a02509c35d850718fa2fc48a893ca980716fca8391d297db53ac03f86650e2a16f432a85c30b821bfc1fb848503aa458a2dcc65d0cca16f42dc4be5997e000a5b7c65d0b7a19542df862d16de1b7a5f1c05518392efe0018cbf000602b45cac65d0cca27d42534b9382565cf25b8c19f169b16745bd46d58b7a16fc36a9238968b0ca46194b2199d6141c5f54ae18b7a17041fb4a8b8cf61c7484b4a199a0245c467449f58b7a0152497c59f19d1246e5f6891b0a0214145f2491b99a614245f4460d82824e8a184c04b01e62962078c5a719f5000e0018bbf0c1a300c078816f183503c60788cc9061206645ca40f18c1a300c1848b9501e21664abd8c1b032a2f8a306c0f10c1a0c245ca819f199118362cb8ccc861318345f1804900062efc48d83088c1b1834661804900062efc0788cc7007603ac8d88083011a2dc457080c7014a1f3c43495831982209e21689b68c1b03c42d08ccc8613300c413818f183503c64138c1b0612300c07881930322332424b8b94861303c44138c1b00062efc0ee8b95033233242cd8ccc81e333144138c1b198e000c5df8cc30846032c1848c0303ba05d45ca8b7115c203c42eb4309904e306c1848003177e00ec3064309904e306c66180cb198a108c09d8cc700062efc5b88ae1010e029418487cb17c621dcaca84ff0a81209e6638003177e199438986670e2a19540bd816f02fa159c2438c03193224bc1c28c4f15c21f84666859f1992153c1c78a868fc32b2c0ac8a8a8c1b0c240c88be3172a012c9ad44138e0e1c4c025804f0a690ece02493728613000c5df818f032a300c0ee8b9483cf03ac8d841dd8092246a057c5bf0b825292001c003015e) (ReplayFast.packedGroup 6 0x15c5ea817b02e205fc5f58ba901fa2f7c27b83b3170602fc0458bdb17de55ac5eb91630b8e5492045c057018202fc5f386d517b5015e17c82030172015c0bd808b0726307c0608b8716aa30621c9c20305f2015c0bd808b02ea2fcc36d85c30b7a55ac00183db02f61b5462f871502ea199c0c08385182e195437f87750b7e22f41d9849519b204345518a5107262d02045c2f900ae080c0bd81810b7a170c60980bf170e0ecc08681d913be303202bc2f90406015c02d8003011605c40bc8bad1846039427b81070faa21341fd8c13017e03345c38c1f092a125c60e87c7184d0fee1018c17175a000c1ed87150b7a170c37f956b0906303418384ab170d022e17c82030e261c5407e83b30fde1c4c38a80fd01160be41fd80c10b460ff21fdc7150cce05fc1c283b30b7a170c5c083fb2ad62e342d1952687f7000c1d98b9d09ee05fc5c892450e2a1bfc8b188551711022e17c80030cce1c542de85c30dfe0fecab584830bf2213c0bf924522c60e140458b9b17022e445c484f510ab0b7451683951485022e38a82f907f6120c2fc884f02fe1bfc2e185bd2ad6458c00180c107fa1b540458cf1178e30f46508ceb0b8e0b74a7a43fd83363012045c5c30b7a55ac00194f7015e1b541fe8bc9176254445e684f101150ff600183db0b7a13d41fe8cdb193630dc5e7952487fb03941fe484f84061fbe36d8bf28bf3170c2de956b00060f6c37f82030e2a05c40bc8c21175a30345c38c17060e13d4255c2dd018228fc60f86d518bd120e17c820301721c4c38a83b301fa05c45f643fb84060fec6098c21175a02fc06680e5170e307c24a8c1d07fb141c24143fb85f21c4c38a817101fa0ecc1fd84ab1736141c1fe44ab89fe030405f8c6b18de02bc2838c6887fb2e345cb83fd2a4d0fee02d83fb017e2e04072848317350ece01c85c30b820eca241c05b000613d4a2743fb80060f6c6378bb518920fae072944e85f30fac06280bb018e080c00183db0cca19542df82f909060fec2d180af0b2a2f545c38c13183a308c61386d5117a14242348cd9090e2afa1fdc0c704060fea241c3fb0e0e1c4c2d18595170e125429c43fb983e169467442f98e0e1c4c49383eb018a02ec101800305f2120c2fc87ef09562f542ce891b07f62faa3f7c0030b7e30845cd8c6f0b3a1b5445e891b19d62ebc2348abe8bf3000c1ed85b38cca195424344ab818a02ec101805700b6000c2de85bf09562e1c6098c1d0daa22f41e6850719b2100455f8b13109a0f8c439853e8957000c2ce85a712360fec67d448385f20fac063800307b6199432a848317ce334466f850719be000c67183fb88d213c455742f987d602ec0638003015e2f9c5cc8cdf093e3394282819d180a077417c8bc487d7080c5b283eb16e612ac5ba80c107f62d72255c5a307f90fee1f58b7307f6080c5b284ab0b4a2dfa255c00307b62dec5b087070e262ddc2998505033a2d8c0ee89c515d10fee1018b650b3a0fea1fed4f7015d0fee24f8b7501822d721f5cb610e0e1c4c1fd83eb07fa15dc29c857716be080c5b280030e0e19743328713095616943c8856116f2027c27b8f7e8957142400183cd00ae016c1ed89c516ee14fc2fc887287fb0fac00183cd16c2080c5b2805707b62dec1fe8b750b322de44e28b7708c6141c48743fd96f60ff424b8b5c87fb2dec1018b65018216745ba43eb96c2080c5b283eb0a12141c1fe8b7a87d7000c1e68b6107d62dd40608b5d03ba2d8c255819d16f512ae1018b6500ae000c5bc941907fb16645bb43eb84062d941f58b5d02de2dc45b143eb84062d945b081dd16c606745a64203818602f4101951d16ba0fac5b08497032e2dea1f5c0c3040623fca8e86d516fa02f45ae88bd16d212545b985ed07fa01245a783ea87fb000c2de85bf007a269c2e38b6687d7030c1018b630406030c05e8b5d2a3a125c0c98b7a8407032c10188ff0b6602e45aa8cb284070fac4db865d0cca12b42ca803907d6170c47f85bd2ad602f45c489b70406012c5cb80030daa2e8c2e3805b01721c5437f8b9b098a0ff45c5821d168a02045c7813f09562e021fec003079a171caba884f0fde1fd4aa683e905a213d48ce8b80840702f45cb84c5017a2e0c00183cd11fe1b545d185c700b602e42de85bf10aa2e6ca7b850707fa2c4c4c0884f0bda1fd45c583e90406087427a936d010205245c04855817a2e0c00185c711fe016405c85bd0b7e28cc5c595750bda21544d487fb237a4ff45c74a33809a080c8de936c936f000c47f86d5017a0fac5d185c30b7a55ac5c485c7015e10ac2488ba1000616f45ce912f14660c244db8b851736153c2788aee94672e840cb8b8287d7125432a88ff146605e437f877500060124a0387130cca125c2b08309007202348d880e3117a1b542e185bd2ad602f438385bf0a722efc5f883eb17522f2c5d88bb31782171c2f6850916252fc65f5819719e90fae02b805b000616f427b81070faa1f6c426884917e22bbc57d856f07d52fc600183db179e55d43074bbf97de065c5df4a3391fe023424b8a330172064c5ff8be584ea02da519c8ff017228ca36ac4390da928ce05b8275197123fe06488ff1466032c6358be5032e125c63c4be597b60c2424b8bf9032631e25dfcba3092e33fa003c7c90fae001c0524bbda77656225cac4172491)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe42fc879b003117e600988f70bf226b4b84890d002649bc01e91a48c6319fc31844838d4e13242c194a0807301c448380730ef617e431b893303c226b448089bb00725a9439a9399131100e63bd85f9135a24cc4768805007224ecaf1890d0742120a01cc90703c224cc149877b0bf226b4009806d00e20aac01e803f0ce623b4446963123ce23a489288050b6a08dc45f970b121a120c1c487690072095a480c6730d4247248ec921090ff3e641288d408ef721fc4ea4671807a00fcb2985e30ce257fa2f0c4672031121e16e82db1a9d11860b4913c88bf1dec3ff4039887e00e401f84871202118422f85e092030e944804907920e21fc4ea890d074a120a483c01324de24cc14782330d4221fc3a7803d072e241c39989d50eaa17e434489ad137619fc10f81cb0b7e1a8c318893b1f363e7421f83730cdd241e499887f2d4a23b440295e3120e275249ac03d007e3cfa43fc947126a1a644a68039007e21fc244494d8e361c7c38e891712cd251e4b68955126a214446b910305fa473c39a89890afa44bc4cd4935926a25b2493c687124d24d60f08039007e24cc99988df11ae499c88196a5242226ec39a89892d064e64b5989550c1246ac4d64933802623da493c03d007e5c7a48fd7850c45246e2b6871f0d024b6431143fb87c615c41fd4917807a00fc34785e4920746fc3d8484f8d321afa2f0c03f203513be34c91e087f74d9c92f911c85c7010c5c9403b8d0e1782009c03b12da1c7c009806f00da01c4039839b262a235c881914305c60fec481823b0a2e24ea171c013007625b438f931511c644d446e881507361a0c3a7806f00e224941b187372bb624ecb4b884f0c86243409182b105c60f0c463828d09de245a481c90303c2004c01d896d0e3e4c5446b910324560e6c3419119137616fcb4689550c46266c9148687135a43fc304941d112e2492481c013007625b438f931511ae440c037806d00e201cc34c94b32b921824492941d07f644644dd403b80762752255c39f090500ee25589071236072c4aa83970076240c01c803f2bba5a0c0f0491b92aa3ffc48649078bf226b201dc96d007600f401f8fb71c3a13dc7dd44ab93aa17e44d684ab12da0f8c038806f06c600f401f8907024624340e58faa920f00ec01e8906922f00e401e803f1f56354c1268fec920f0e9417f44ab92da01c4037806d00e60fec48384ab0bf226b4486899b03965d9a483c4ab00e201bc036807307f6160c2fc891b00de01c41b28917007600f401f8fc31caa42ec83283e305b6241a48bc039007e247c27b8d6d216e119c48b90be923f00ec01c803f1c9611a468a491b807600fc48d84f109e6392a48dc03b007e395427a90ba922f16842cb90b292070e8c49d48ff888215bc410485580864b52427c2bf252920ce0e595f083f34ed4162922103f21d2447347ef8b6a49323e3c24f1f451cb633a87648dab067c0cd8e7c89a736bc0ce8d828907120caf44123921a0d2c49240138026277200cc01112e9004e4b680190246004435980150026134c0b6412380321b5439689331192247c0378015259a048c4af81152322529c4b1472d919224ec49292cd13121cf439689d50e3e5cd44cd964712aa0e3cb9b472d8bf25c744d6899b0e461cb236ac01112d900664b687c7074627544ee87c700320044451401987120eb436a86b302ce00642c587968033054c038806f0d660eb411d806d003201cc4cd84dd0ada4e2c46b922b270e15642bb843f270a50d43a1915d0822585c25186d705591f1e4ee80110f251b563a282c519aa0eb4037801500e20e7c1b283412ad20482318c5b523f217ce3ff92a68acb1c8c96343fd8e9605a415e930e87f70ff422891b90be60ff4ac283fb01021b5409087ef0aee20ec4c884510eb200f401f85650ac21c0438b87090f8e12bc26489d10cee20cc95a89c10c62178c4da83e30c1642bc2848ebc8c6327444e086970c6217e44f1871f23c520ce0a9803d107650748ac96572b9e0ea44a380110b5a05cc8b288cf122e278c39393048f8f1ad400c84a308225074b2b95cf002216a22f9c3fb010217cc2bb883b12ba15fc3e3894c8be700e401f85f28fdf15fc22885770aca3f740a989350fde26342fc897f07c612ac4818bf522391fbe2b8933c8f8f44bc1fe470f87c6447236ac57710760fec04083fd08a225d42bf91b912bd0ff61fd80810aee20ec17b958507fa266c36a857d12ea15f42bb883b13c61c7c2b6870f276a27bc4a3470f8ada20ec0a9816d047652541c4817300224e2c2d788d7097e48ac450895c8dab0fec040958505ee59ec0b683fd133600ec01f8577107615f44a3897502b23c2c70684f71e2117e6394972089570e9424143fd87f602041fe899a890705a415e96be87fb0ff41fd80810afa15dc41d857b13221d2c4ba883b0752251c01c803f0906245c41985f312b9120e04f8169057a5af4b5f838909550ff61d483fb010215dc41d87010e1e1c5c389899b07fa251c35a89750906245cb5f838909565d0c59a895c89573bac4f144838022056441993b912ba216c969968f11c6278ca0f89d087fb0fec040857d13350fee2bb883b13c2013c0248577228a11442be899e876710a4b89439384e20874a0742f98156061205cc7452571022e33e948680af080c00187130e2a16f42e186ff05f2) (ReplayFast.packedGroup 6 0xe6c2c789990c2625aa2c7c45f07361a0c4dc85b712d61c7c84b89db0b1e00444c384db0d1a3f7449c468dacea02e4491458f93b6163c008896a88bf25ac4dc845f13a5173601880370ad6110433b92ff177d117e22f8999006200d401b85cd00221a340f0829b0cf21c6c4a9858d275a26ac42f876f100e2f5a38dc031006a00dc3d492f3071226ac129880317c91a3600889db006200d401b86a50d1a254cba187a929724a5c979871b0712182414689ab2cd2200c129468d806200d42c697231355173634e845f133200c401a80370b9a07843cf882d12a61a142c693ad135621643b795670d1920b63cf882d0f51173634e873308be26642e689ab0e525ad44a99587105b0e24416868d874624e222fc45f0d121a340f085cd1355117eb8e89db0d3a22444a9845f230e1dcc4d5879f0b9a078222fc685006200d41c483a3127208d422f825891235c744ed869d11220e244169137127120b601a8235105a242c0b4947d03c2559c3ff89a49123160cb6e45cd8b9a2244a4f45cd8ce617325f2c72318c52f5e1c48252979f5bd4a0a45cd806a00dc30585cc9797205c5e0d267223920b611a82b3006200d40199379105e20b4402881504b20b943728638977f13749ce4bb585ca4a2c12c46138e3e15b426e939d10d6184a5d9c7db12fd079e09881371c0d004e00981e693af004c4eb4b4f80262d3a5d8c01328212ea60098c389743004c8cc44578026115a153c013054d2e6600991dc8c3b004c30e4b958026582a5c9c01321e92e46009972a971f004c7ef4b8d80265b6a5c5c013204d2e260098e8a89a3004c2684b878026418a5c2c0132bdd2e0e00993349703004c92b4b7b802648b2458c01311612dce009941296e3004ca1b4b69802646f25b3c013229d2d9600991ee96c7004c8b44669802619a25b0c013255d2d7e0098fac96bb004c91a48b5802622d25a6c01324352d1600991ea9683004c8d84b37802645d259ac01322dd00be009802e8103004c04048c38262230a2f0cb350bc2408c232901a8bc311a42f04b359a92351c2318d449643119468f4b139ac609347de4aef8d4a315a55fc01318722712528c39f060128ce8eb937c92c7011c4b140078186001a320c74d21f1091e3208246945b00a495849b58cd626d24f7c75b236913f639184fc93c719f4ba2458d8cfa16324efc57b26ad172e1c885ca93bb19f459b497f825625fa4eac0e72a6920760698be483f30ea40fc44e1840e3292221c4e1088516462c8881c93a305a49a049c582d24c924e0c16928d90c060b48300860f05a4183430382d20c0a397c1690e5d1bf60b4940c85d71bf437f87010df60baa4ddc6b5239526de34597328d5f08e435749b58cb63e1a4d6d4eb289526a63a39788934f05a48b145cb8e4a172a4d2c679292d266e3a89672932351d4808409d8cca027226bc4d509ad2636a9980029313004c21d822b246925fe072810492eb5544a68496d82d246524b3c32925d5258e0658b9492bf3dbc85381991bd50d1e1a3833f01ee58024aed3cd11d924d649a818492ab1194692494d9d9e066c6ff49478322363249dc747237524de1d19186926b019400d80aa9267194c32c84a6926313dc072812b28a5249e37d87010a6924966978f7d08ca3dca490cd1b08ce3ae248bc4bf259e1294a38942a921b188ca4491aa91f748f494c822b09821a9c22384a32d1e10bc9f748f7a47a4a6411584c10d16111ca0b847f01b20f6c00188ad054522fe0798e249173128424e866e860b05a418248238a324d4a400c32506b91ee60a195512812047c092852b28bd19c600995a4895700c4590444d8b8e13d451f43e9879a10541f44291879a13dcacc425f8296570a11ec733165d048e38f8af280e71c849024071883a1094857406f84be3f8a036c679224500fe7b783c1209100f60b9814101e6047c30694c5012a3354897816c80770ea4354823b050900e638f856d25b24d9200cc027089a452cb7040139266006449d803904660a3c4a3839b00264a3c4d640138026235c4719143226a0da41e182af06924c1a01cc039007a00fc00981690bc61824a1c8687122e08cc147894707361a0c00c874d126e24c434d8671296622e43738811100208f4a478764807300f401f801328721a1c147894707361a0c01c803b20c21d8449088e3057a44d49499306807700f401f801328721a1c9af8946807300f401f801302d2178c304828f128e0e6c34d8671296622e43759718803312ac009401585225782009c039002a00ec4e8801913c619d400988fb121a0a4c1cc941f11be235c471888d245644d4b3284af00da25741e381ab12ea0044b2496ed134901b601c890d002623ec00c89e3002a2744a0f88df111a4fb4304880500de01b40388073126a578c903403b8032275400a81e1002623dc486941f11ae450c45f92150246222c49d4015921a00e400a89dc802f137c2ac4015807a00fc00a803b00e201bc1b289470f7226ec00b801303fa23dc4d6867b10462494493938f1275249e3a283ab24d11ee600988f70732249c4d6928f11be2014af14015802601c4037836511ee182400a90951359005600988f700de005400b803d007e01c434389270bca07f44dd86fb0e061ee44928343292204824a3c01913a9241e8058d4d04a23e9a3bdc237250d17e639293888033)) (q (ReplayFast.packedGroup 6 0xbfa07ec7150e2603f26c0c59702a2392ca6b8d8f09492dce5b9830099df3d147af83bb1ea9326e6778d81193613dc7ba8f3d0d763dc2737c4332c59397e03f8e5e9cd70b041824e6980f201d42a44e65887618d472fc07b0a913976008950884df09bc7034e4b82a238feb0f95d69c7b31147334e07a8424edc2a44d9dabd636826bbce0721ad26464c890429a97352c6ce86bb1aee065c0c78ef084df09bc13a95b9089d36066c08f7c9b5317043328da89c6b08ac61a406f80de379a712d4e70a85070e10e81c29a630cd40ff40f99f1e34c47c08f8b01f23de2710d4350d6620eca794e1da0260f047b542f7ab0a0bdc0b642878d660a1a70ccb4d094d385635d908a9c230eac9e04dc19fea3ba40cf8dc09c0f108420d90aa9b8f3d9480683c1207d364e6e38d931c7e0b6c7dc4dcb85b6416a6e3cd9305b20b5c7104dc5a9d22d42578c13315e1364e7d78e3505ba40d2696c0251b2503e673f846701f13446019803700623442682cd051a5936be80a83c1208d36a620897648a132d3425140f98a1203e2682c0c91a0934b668280cd018a34b26d0c0272b7d36766ce818f03263b426cece6b032e3caa227c4a5085a113a6cacf6d0d763d92038c41700e135066a0821104323f126c9c02902d903f607e8b409b1f20eca944d4b9a96063c0c98ec49b033d1435d8f8a9937326c6774d49833236026a3cd49206a0efc7f74c9ba2fa462c64d8d46889f1ac425484a5089e10426a5cf1f032e39926a2c0431a892eae0648baa988f352c6234cef99de38520f2c1e51755360e06580bd1ba535de72f81931d2135be0c781971e25354e75081931cc1352e1e08e2883cb03340f2409b813600ba677ce110d76386264dc4af19361aec6774d49877a0f048004d47a2fa0b8c73b4d45808e01147424d419f62084c8334d3f9d4606546ed4d3da7463bca69ccf4b1b9a06547494d2f9e96063c7494d279bd63dbc0ca8eb69887032c6214c35809230d2692c2f70155347e7a5900b077a3fe268dd173288a0ec268acd1521ba106c8634d15884a105c8684d059a0a030c0658d469a0b349c0638f409997332c6d080bb1a4d340e2a785729a033b846d8819b1d0133be7a08f491cde10941714ce1832a065c6e54cdd9bea06547634cd98092033c0404c478daa311a621c0bd1be92eae6218bab1b8d175621885d4999b368473781a11e8d332e06180bd1a0933260d881b30101331e0ce902e8bab036c2ea4cc590b2061262ad28f0e3a3152661c28d25560efc1dd8f5a83cb02fc6d441b5836a0792660c417219132fe0278429010132be0268cae997b03240668f80997302fc0628d029967039408b48c38086230a657cb71005e06ec18345d585ee1752654c18f1d3504260238108994b0a0410d4c9d8a52049a08fc9c1023d326e70c82e31cfd3266231955e957f10741e68abe992f325c64c821704123f6264ccc971f9608347fb4c978416086410a8fd0992b3f6c1048ff89917021455f4c8985b20b747d4447b88f602aa2afc66f0abe0cda642d42907d1320610c932c98fb0a9c21d930a97170b145c546d589a61b540c781931b1d134e63e86d509a531f66c98e5d03423b7a63dc1350f8131e663c8c7b1aee118c6b74c7b88ca119c85e4c79a16a35cc23490d898db084410a8fa698d33b3c27b8ebe920f241c589cd3f162520a611a838d250620a44d24c678b16563a632c395046a1a0ca4c836898c705649159143268e4422338c5ad0b5205360a680df0ce1155626f857b0aa9317e2b6956f234e4e2a176c16905d9317634188a698af109c10c85fa98a7118c20e80c7096a219443188470f9245dcac04c51804602da627c5d923013136a2f94b68e9b1d349ae4c4982d24cda36ac1910da9311e6ca8ed7032a397a0e1c1c303fd3116089929b031e06546cd4c399ee211a46964c379aba119482e4c3581a60202619c5d9290130c6832846720b930ae22386ad094d309e02682210101306e0df81d89833132c2628080895b19643298049009e12b252ac7230e4e29523e3c7c7049609446a547c78f8e34f25e5cbcb0bf1305e7798f210d763cba226c2dd0899303601b8035006234e2605ce69032a3672601c27f091e19ba410c69d10412ffe0b482bf074245fa5fcc6a70a4d24f67da903305b638f2441c2c103a9115e49e888288ab115422b4bf78afa44625f9c1c706920c025f8c3e3258a4e0a5f6c7710ee61c0c9e1445d8d3208d414d838d2ace261c9ee88b708b918e639b838f056e57dc31c88d71105193639382b30c992f962c18b8497af46ec4de4bbf8c425b32581cc6d14a61c9c57c4adb806203149244643818e56222a9c6470c86154a55fd5ad08ca50ca4fcc29b051e27e24edc2bd0601275e111830086d71bdc1b549d3a83a48843048b1523562b024dcca9f272a28ba4d5cb23144a488453f4987846a1a6414d96c32c11173e2da82dd05aa2d1c2e7496b95b6015448b49398ca61e42491d2a32a52505a485c4412bb215bca5a4891846e0e3c34d82930cea591441788df2e2e1bac9be485f821e0c1242cc091015507c60f886272d4518769cc8b03044207dc20787490d5a46ec30e852f2de204740a28b4d13ae12b2416c447298e034c401d14d094d1c6e3a8973a8d1b11e40538b8c87b311241ec4613806200d414d82528b1f0e7c55f445f88be) (q (ReplayFast.packedGroup 6 0x363e01f90169b0324c480f4d798cca19742544d759d3e375c0d090649ae7375c16d8db481f303e460b819129a935c616d8fc8977b031c5de4d65a1b650948174d4b8cda07145a64449a5e610cc22496769a2b345486a8d7508ca42ea68fce1d208930e61ed8003050609fc23a484fa39e476442749259872249245dc8bb08ce11a48254d159a2a35b42318d709a2b119c23490b2850b194c32d828499c3533c984833e9873347c61c4c47a8e60ee2615c0c1017635c2601d007211e1aec8404b7185820c02082cc2b020924e611182e29107390c71c82d71c4520a60998e389007118c2338d648bbb519c36042e39106076a082c4472856200c24440998d6e02642c59319020a052caca91852b1e1ac437d8e691cca565c2a494d7089e10cc3db92cf0cb2114c22880b7248609d414085dd2dd21db40b7817b05c6305a04ec829013a064c0cb8e6690533b7473d819d1f111a4e3498ee11d0206747c846939a96063c0c98ed28bc754c4568434f8ee21dcc37d893885c72dc463c87e10bc60d3c17145e3a1da067476a434faa121aec2b68bd315890b8e763819d21b5041604c858b19c20b8c04c858b2e4e04141a780d905c602642c593190d6216bc21b849921e602aa23ec199032e36421a7c47d097e041424c858b013204141718ccb069e02642c582e31ae511f604c858b05c616ba1a7c1791dc604a2171c2e3029e162ca6b891685c704142c580990b464c6424c844e853b05e4661426f818203346e6410584de02642c59727020907f6976818482533a047c881a11b61041608280990b164c6435b958f0252397cb094129869e113a082c26f05c61adc623826f0132162c98c8757230a563c35886fb0e121c1c3a2975f099607f424a82871cca5ba4b758129031a061404a92ed06ea0a046ce816d1fe2038c6888105053a4bcca84829b1665041635b86931a8a325c2f183a7038e0b44082829da0de3e4c818410590523604599829d0f761f5c082847c905329bc4148a90850f300c87b41fd8b1602648c287092ebe1d14ac7826f2632397c0c6818506ea367469683b12ec207f4a28828699c350bc9a94c47813209bc50cc58b0b5d0b8eab9818484df02642c593190d6e168c73282e31c0e09bc96542e3829e39a42a4843329ae1adc04c858b2632399472f85a30eae2864623958f0d62113c05c87b726a6575c32c845308a243dc92182811a8a325c17180e301ca039c0b68e6c85c72dc46238d7905c62ccc27b86bb21810b8e65e8c471a2a0b8c666c0c5018e4092171c2e318f63a92665cce1199903260648cca9b0b110401c4ce199c236147484d818842106c8584d7998f2417c72890d9218e42d409a955c9ae7134c36a8d4b9cda065c7964d2fa4f64f6a695c4370911347e23384631a55346e9a58f6283ff0eccabf84a683fb07fc46481fc9a0302f40618d0a99bb33747c1444989121a44979848508920fd20fdc1c103f5331609581351d4932e6223941497a7331481846db8db62f4a064c0c9197133167e985ed20412eae35d90a883cb2eac0f243dfae120f7c088494d929a3ca2661ccc31a3d326e64d8f6e997b35346bc86bb1ae5326e97d8f14988f311c716446b893a11aa623ce5b0d763942622c1911bd52dc686c902d0d7643aa599d02d1c5a13dc80f49479a02251c6cf81951cd9286635b85bf0b7a2ccc50c49ad9f82372c72749478322063c6c8447d9c360f0471d43379a5e3bca17dce3d188a251c94d406f80de404207cd16d1e950276792818f1d9902662d08e69013a052c358809901da05dc2c594d7094a128c04a92ed08a2484c0b640999cd21e6c04e959502961ac43bb86b70b16397ca6b85490b4a0ab496784a509464bf421d84330932026432c8189074e0beca1c8e5d1a9603e204ec5a11cd21e6c23e858b0d621d5c35b87e51cbe169415689ad1b3a0cdc04a92ed1076392c64d8787050209fc5b88b5f1d0a02725b8c447259e1edcbb087e3250245ea04ec337012a4bb46ce875716be0e9c5b88305013a2e245c381cf0d250276358975b013a03ec3db8c46993720ec6ce86b1286a4484bb0816d094600a433681ff2c2d0cde35887570a4e12a4950844f0cb219943a08b5f1d0a0cda4d6ce690d6e162c23e8e5f055a1694ab986b10eae1ddca5f8e4b197a4bb49c283ad242608ecb0b8e210df61d0473281ff02f200b44d68d051fe2178c64d8e5d1b5d32f62c58e6908fa169422794350e824e141ba92ed25422d7a623c7570e32459c6d4447d8b4239a42c5847d028a04849a9883b18a258f223ece690b161ac43ab86b70b4a397c156847d0876573c73293ef0c6e50d46238651135a1a3c4dd952888fb3ae473486b71cbe0ab43f285a50b161ac43ab8777198a111c32889ad1b02029ca948d8f01fa352c6ca8e731a360a04347847d2b72397465e8c9a998b1694b278e690b4a162c6624eb99cd21adc72f82ad0b4a162c3588757297e3b94aeb8c470ca254a44d64c47ac9e311a04ccee50d6252fc75c80b70f0e009c012809903f61edc3f184a2998b1ac43ab84a90cb219946624eb98f321c1c3ab8ee52d72196c87b4ea39e3a063c7614d959b2a3cea745c2d1074d3a1e81c900507823d7a4d6c4892882111c21989ad07a2128a742c169074d311e62384d29cff023c0554e7d80863b0273bc6550cca11fa441c3031106) (ReplayFast.packedGroup 6 0xc01b8cf1174601042ed4053800600dc1ed85db008a014c3078c5a99d3118c674444d80061c542de85c32ad605ec4d38c41089a2f22679c4f119e5329e27888c29927329c0014c4b992608641068c4a9927324c1058c5a995712e46554fb78496310255bc463156d2b1e0018415083a33422d9c1810b652ade55b8ac715b12ee6099813917712e5e5cb88bd0b71329e27884f7178d304e294812497bf080c60f80cd1825260600185bd129e25841f189808ccf199c38a8385233a12e45fe8bdf033a329a25cc39b097100160018047000a335c668941919a528165028fb6972f011c0208b969f87000c20e841f19bd3f06a96953898c3000c1ed8c609f6f30840988bd497b301140218bd8979f1ad45e74b73809a086c5b949838bda260a7dac06b00d24fba60ac22106852f765ee8c15025e2f525eec12d02722f7273cc6a51cf13d66a498e789e3f3944b884e71893a1a9c24b93fb0dbd39ae10d8e6b25f1325678f8c949c4b38947ac8da3033639c27acc191031e361a69fcd3f1eb10ffe20b83ff1f5f4c4c25d4f359e9e0c3c79a4fada6563d3274ed25b0ed9385670a90049cf31b84a1d86de998310942118cc09c3f387c74e8e791ea53eae2df875908a24f127d1c74b0685385670a907e9f43107493584bc821308340844f9d8d2258927cdce5720d20b6c7e342678d42099a6b3cfbf202209346b34ebd8cb649f24e3c6a7138e1b7a70bc6df0dc21a8c8a448299c2e04e44144e179eaa04d470b4d0d806600c46864e418e6e3af26efc13d026a390205fc0bf019a377a7ccc29b03c12cb60178b612f01283e507829316593e5e770842521c13e467c88a409d7b1ccc53d45118a361442725c6bb0979387e09d8ebc9b771cdc92a921c991301140208dba9837322470f82d71c6106fe60d81bf1c953e4e11381d29f230d2c5374f8f869629c27c3c1cb0cfe0962371c7250dc53e0e92891052d493e063a786a1046647ea689c2db1a2539ee26f8e7a9ef321a425e4e839d061b627b8c01115ed1ce639a8f708a131ce45a9440d8e4229220fbcc190a11024e3a49501012610340fb4f75851e08cc12a4f73899e1a2c2424f718e6e29c255ec01115793db673485aa9ecf292c1a58a749ecb1a243cf876c9cb343a472c84f7217d3d76a3d86c1014210fcb964b058f3e2c12182c2bd06093716a158489229a4b3a5abcdc516ad102631284089e931cd454b4f478e3e2a427a2c7b511c24e9a7a1c34b2d3d3d068438eab0a0a424279fc42527f13cf634187608e9b1c843a644098812540279dc23b054521c643886de8e5b1ed4470872c9e67216c471872c9e5f08fc16581c49a6f34dc2328fb69e57196433086d89e4b19b4b5c448d891a5c425d5cbab202d3b1e7638f6a9e433b2476d49d580664ce44ea4f1f841608547e94ef19a0202ec6d841bd837a1bf263dc215017e31ea174cf551c2e0b6c79942e385c60ba40ed4a3f947e4b22687c22503a5121e68784871a6d393e727905b05b241fa775c2f506c93b9e315862901011f8e59b87e29d6b196433086dc9bd337a4789819b1d6936263458d889dc710d46134ee1884e108c86b4edf857a0c0a76bd2f32d013b568208f670782403a763cec71adf35bc7314ed18cb6198c36e4ec9833a39d21ddc3bb1eb93b1e0c78eb49d8b37a475a81951ed53b061fc83f700fe555a729c4f71ca53af6098813d1ce13a7609c812d1d393ae68718ecf0a0e43321a0c7050e220d0274fc13b025a3b22684c0c3017a3422748c0e52e713a16390871f14893a0620d90c29cfb05a4a3b4e79825e39e251fc71f0e3a1c8451f4e7b8d325b4c2ad4b478b6a1d4c1598b4722392b9e22e8ae69ce704445af4e6d8e3e4df2732c38d1525398634e8e5d8d0647021ddcfe707763cea72dc0db10b13196892881118c9394632c86610dbd37ee35384c11bf64a6210bc217041e08247cb48718d4621c2725c68f299121c6710887096eb000c234846316e92dbe32e865516de1b6271ec151115d38e6766902b1e4911ee06d847a813734b46d080f3013538967308d97032a3b62711c683260535de7b48eb3031e3c42038c0711aed388621d84370dc134ae2198d2a8843000c210841519b537ee9fd84a69bc715f46e54b8f8092013c25241f783ee00ba161cdfb03223c92160cb4d09510a8614f82a10101090e16082c304862e3a6e5c8db0ebe23a432388e49b4b1a9c82684a29b1350ac36e4d6b8d165aaa6a4cbef032e33fa13cc44704f2466a605d1c51e2509de2338d6a84d709ac13b866e8dab378c6e58ecd032a37ea176c19f1b4d0b3e17682ce865f10749fc427b969a355a0fdc32f04f607ea269c6d509a6302c0cb8d488ef7111cbb2447d85261dea094c12908fa5d52519c4490911029e34c8a328033029c00c43478e2e0d1a62acd891b4926a630e89a88dab054c36a467b8cf6315233bc0dd2939117633b845c852310541484a2d873e28b2378c38f0de135e67128d789443162c5104cb3825632ca708c7451c213876353923e969f01245a74e1b8e524c82255c0c309552e1e3ac8b86916319b44584e079bfe3e340c88f289bdf3acc788819d214137ae0cc8de695432a8c3058aa09b97065c0cc8d8c97572eac84e4db5832606646cd4daf808e01046f74da99fe60b6c7d04d9d808e39f26cac433001535c672c8d7120d9)))) (q (q (ReplayFast.packedGroup 6 0x165433287130ac2020a07ec1a92da1014e00280130b4233ea009c005000600dc1ed865d0caa16fc2e08e7700a6004ca8f80fd29ce5d8421688271586151c02b8d7903ba30a460f8bd5131a118c25a80430dba3f34150886501a61de43df8b6917b9077600183db1cee35e402b80370cba19546a4898d0d6e1b747e682a1117a034cb80877917b22da45ba8bdd096e33940cb8be6835316fc2de85e3159e202456940fd8cca197425180130cba195400285970db2014c00183db1cee2e84041c98d2da1004e0298003000a00dc32e86650b7a19542df8bfb0c5a10ec36f8bdf0d6e55f49f78597040a08840098c1f181e1074200804510ca1efc5ee88270945004e00285bf0b7a2fec21d93ef04420814abe8bdf00a6000c1ed8e77006e004c4138bdd17b235e424c8b75157213dc13181dd0da2063c1978be68027001421d93ef0442081403d865d0b7e16f4316865517f61b7c2cb957d0d6e014c2dc8ac70e262f7c00187070a9214e488380fd09ee098c0c0801316ea020c1b08003006e12f443288630f7e1f2409c95ad16d903f6883800307b639dc07e818116ea2ae207ecbdf000600dc5dc826300c61f04578884b001a1b441f2830916e9014e0028c2300a633d4a8c8827032e2faa029c59719f5001630784c90cce183c00183db0cba195473b85ab000a1c3403e842f0dba014c10180fd18422d5c60f40fd800603f427881a884071c3403e8ae283532fa40ca818f196a2e6c4128c0681fb000c1ed8e7715722dd42318175180a2b8c0c78be680a7195432e85ab0e1a10bc36e800307b639dc649849f01fa014c0d440fd8e1a127c03e85292746131c7e4818480a7000c1ed8e771572118c61d40058b56000c1ed8e770cce3f44307879d0d6e19742de865501fa001436e8fcd00a630846148c1f26d613c42318ab280a7183c07e86550cba3f4435b879d0cce16ac00286dd00063f34101805309e2337c6788cd3187a118c1e685c71f41014e101800307b63f4430786b70f3a199c2d580fd000a10f432a865d0dba3f0c3838713052204fc8ce82a11f9a163c74792772b2a13fc1db81ad00a632d2148c20300060f6c21e8fc30e0e1c4c502853515d22abc1488be9031e301a200c46309790a465cb8003006e1b6c45e80d32dbe312c9318ae119a100167e180030b7a16fca978bdf000a308460e8c1f09e20f3423187f507c900165ef860900063f0c04f855709e204ec148959509fe0014200429197420a422abcc6f077e0f046508fc519190a4638987070a6a28147e1809f0522000c1ed8e770b7a16fc4874291813e53ec5ef840117be15dc00183db1cee027c01b85bd0bde0f342ab8ae107fe2f6c2f8911e81fb000c1ed8e770cce324c07e81a99fbe307a07ec0fd0caa197430786dd0cce16ac0d482908a87118c66f42919926000c38387130a6a0a4466f8bc719a62fa4231893085232e842bb800307b639dc2de82910a862094658855717c10a46b2786da81fb3f0c333860f0d6e3f4400185bd0b7e54bc5ef80fd183a2eb460f829108c61fd63fa8863097903f67e886670c1e16ac3ce81a901f9243e66f8c6f08c60efc55d8ab315162ad2200c003006e14fc2ed8873109a17bc1e69419080231ac2f8c2090be106a632e85c3035203cc5a78e188353000c1ed8e77030a12642a140fd8c12324c7e0800307b639dc5d08577013e1c1c38985bd0a6a580c07e81531762150c3be80ad2eb623bc07187e7035217bc2ab8cdf178e118caae45578a0e155a2f7c00307b639dc2df8cd10bde118c55a40fd830a03f404686da8ccf183c2648c2300060f6c73b85ab0cce1c3403e890f1fb22fac571c0eb0c35243e611890f093e2e740ca8beb01e6186a386c7070e2a1c342df86ff0b0e4ad2333cc2319d604ec00182031fa2183c01b83db0cba195466b866715c604fc18d830b15ca33dc36e843d05423f347478c412ab23162572c5bd0b7e54bc63a83c1191e3f14a8b8fb719452b8e5f5818f18122abe0ee85428aaf063c5578ae515d6155c57146678006335c1e68ce307b639dc675841f179213d4333890f169e0c245ce8c8b16f1243e6118c092c9e06445ce466799d6000c27a841f17d609f41f5460f9fa2000c38386650e2616f42df862d121e31847fb859b0ac2199c057849509fe14cc25f813f131a30646148cf1040a080c20f84f10276183a333cfd11fee166c630890f00060f6c33285bd0caa17047fe9629269e05d40c08b41021a199a7fec6650e2615842df85bd0c5a000c4c68cf109e23fba7fbcc610b7e16f4316800307b639dc561898d1fe733c46738b5789e23f7a561c713228d26362de85bf16ae542c4c685710ada2b0a7f6ccf50b7e16f43168cf719d61c1c389852f19ae1404a134c619fa216fc2de862d19ee27d4a85490f8b7e16f43168fd100063f046798c611926542c6788fed0b3633fc5d18cdb1fde0f342808459121d2e8e24a8ba29fdf33fc33287130ac233c4383852f19b614045578ae30ade2baa7f6c5bf0b7a18b46798c932a16000c1ed8e7719ce3f7e2318ab89fb3063c0ca8c0903ba2e727e8c5b10992316a679c5bf0b7a18b40018ceb19ee2f2427a950a98b7000c67d8cf318b53f2e024804f0a853f260118f6081c3038421b8b689f8b08b461f4c6198c2542c6144cab860632aa62dd50b2da12e8e0cc8ba28c1f) (q (ReplayFast.packedGroup 6 0x19e41c68235013e0a6c99789a507861b041e38211084a04e4255464d94722b041c5864d157126ee39093150e6e237446b88e3103e440c89a93a1112e065c89f482d824e03d4416425591c644d446f880504aa2fcc1e145bd8b7a0d724dac9a5038e386a4c6c26f018e54a46a64987a62e47b24c1c39b262a0a6c9044981942e202450d4975897e196cb12946f015201544da492f8a0e141482b490f9e8e2a249608a9691ab15fc2be8b0c8f6f10ec79587b691871a9c25448bda0da3d6c0cb8ea491735e1c58447078e0e1a4a456ce211cf121668538f6f032e3ada425c703067d211e0b48bc2905b0c6ca568302904f1a1c77386d88feb2d344e6802e8fc30e6451a41f589ce07d413147b9873e27423d2c57b15811de6356931d2952103ca3484e716991c9e2be87198c461ed447782fc8e2b15f4ba847138e420e745ac434d85360d3201bc7270562137401b91e88e1b0e3cadb4707a5da04a237fc71f0e3a2be236ec15922ad000600096428a23000428842e380020b8a36dc0012b351b4600097528cdf00046fd46678002396a332c0011cf9090e00082428137000404d4279800209e2135c00104d511ee000847a859f0004167465d80025672143c001050d11ae000846a8abf00042af465580023132324c00110b1191600089748c7300043dc4475800211d2316c0011171183e00089ee8be30004bbb43fd80020ff22f7c00127f5173e00088ac8b8f00044dd45c3800248a22e0c00111a916fe00089c48123000404845bd8002564a292c0010a4916e6000945e8b670004a68458f800251822abc0012271154e00092648a87000487b40ef800203ba29ac001232d143e000850e8a5f000433744f580021c62263c6831f01130eb308a94896f1c7c5844457871e115a21ec0010d4e196c336843c894f196c33186d885831ac4160443d9ce2129a209c413087912362288d56889b18e43d2443d964e15ec59e43618efa4e341b04421a8624ba2209c57d2df91006a0e8aa281e33b1c0788d6f1e410f960088b0686c31cd450542ed86c20f941768eda87cb064c0cc8d9886c3302c7b5434785060eda101c41d04050cbe7c78a488613109472542918af239ea13ec48d094909ee3928b4684c72e3c13d41bf8e0606fa0d4c4af1f2d03f63cd8b0481e3064c76440af81423bc2002c07d0009027e1c6898681071c241a340578e4a173a029c4c3105900de322855280271064461400580fe31f2001c72317e100060008005000616642d18b8e8007000401b805280030014001865d0caa03f40008057000203f45d080050006195437f80130106027c2788c9316ee05f40b784690eea2ea413e409f81fa001400180f11571020e3048005036203f438a85bd0b8649140bd817f131a324c616956b134e22bc5dd8a4080270004001801319e213c40418b7d08d2027a041c0010006004c67884f1083e03f4002924502f62f3404f8a5908c613fc67380af0b3a3fba009c00101fa2e8400280030b7a16fc37f862d1eca020c0d4826302fa05bc5d4801309e209f66038ca10fc20e3c2b68a8684c7000404181a91926027a0d4c005000603c62348b750b4e2dfa04fc0fd1571020e00080fd000a2e8437f85bf0b7a18b47b280030e2a05ec0b8817f19262ea400984630106169c52d8caa810700140b8817b0b7e17047e18cdf178a3014aaa84ff2ba23344280892f19c9004e5428abb15620e3c0ac8bfc800303c407e8005000633ac20f800119ee004c35b8c2d03522de404f816f1812021c041820388ca031cad681dda48e12f20d4c00502fe11346514013800233dc00286550dfe33cca85817d0eea27d467d4001800633ac20f80050b7a16fc31680130d6e338c0d48b7908ca031c25e886510c6211c3e48000835316fc0018ceb083e00142e0817b02e22f2460484f501ce513c27f95d119ae140467a859f19f503f6002800307b639dc2d385a3099e316a02bc5a50b46015c36c8ce901f903c600285a519f5027e675800500062f2427a8ab908ca020e0788ce280af16fc2de862d000a16942d1843b16dd000600095ad1792021c0b78c08802703c4002c7070e26001400980370b2a020a01bc0030b7a1bfc04f8037099e25644b8857107c63d944d94037813e3ed4027804d0096000c383865d16d600dca8584f1175e2f5a01bc42100ae000c01b8cf117de329c66d409f88263ed4027804d009616fc67b8c5919ae09f44c140838c921f92029c00307b639dc7da804f0842012c02b804d006e104c4c0827d12b2118c5b58cdf19a2329c5f340139f96001600183db0b7a19542df86ff000a1dd493f8f650f3618b404f80130b36168402980832a16324c0ee85b303510776a858c93000613c4234818116ed020e0018c2919e233fc2788ba319fe199438985610e0e14bc7bf40538e0e1c4c32a8cf31fda02bc299941b2339004e002927f0dfe3d9432a87750026165c02980832a16000c1ed8e770352118c5ba84f703022f12041c5bf0b7a18b432e86651852128c4138d4880a7000c1ed8e770b7e16f437f8f650c5a338c67b81a908ca2de424c8d788027000c1ed8e77000a16fc2de86ff1eca18b432a877500263fcc00183db1cee542c0d484f10a85004e00183db1cee16fc2de862d19c633dc67981a908ca06045bc40058026001402984c900060f6c32a946f0b42) (ReplayFast.packedGroup 6 0x167406f8b7b053a309c81782271de63f4c2a78fa71a0615d416d954d08d2094433d429d88722dec1138173120d096e3ee887d0fb61f3429d902d03063a4c81285b10846119c0a089d10c8613fc69e418380c2096c14e902d05d640a41718e2d204a108c779817b1a9a3334043846703050b8e816829d1de60cdc27982e320510cde14e8ef301d2096c81282eb205216a4211944f0a0e408424f819b1b990bae14e8ef305c71664663429d853a05bc716429da05a096c81282e31b9a0bac09580e505390b8e175825b204a05c46a6816f199a38b409580e505c6408420b902d08ce12d4918810685c705c424d82e3203e10a412d84812b610bae171901f04b605bc716902d09e640a42cc843305d605c4a6286b50016111c240891685d705bc716902d09e640a42cc902f03423732171c16f1c5a096c81281711a9a314c816429d853a50142fb429d82e2353212dc59d205e096c0d084951b99096e2ce902f0b4640a481690210832096c716819d02de3bca12dc50509e60faa0fdd02d205213c40a3d01f18fe001c7a5814703f63a4c075831b231a4674332817d0a4613942d4901708622dec02f81d187ea07444ed41fb800e3d2c0b78ef3033a161c81740619e96001e14e825b0356018419b800701da05dc0dad43f120d001e8168007053a35340d58061066e34e40fd8e93032e40bc24b9025036a2a1402182eb08ce4fe2003c205000e40b2167c3231949001e0308e931c5a0a746a6825b035634e40cb902f092e40940da8a8508ce001c2799029059e25fc16891ae859f1f6c42984b4800f119c003886309690a760308e93032e40bc0d58d39202e0cdc63f80cf28e254a40ba849f04fe40b471690211cfe116423a8d8084b706ac03083371986096c0bc8d4c84b701847498197205e06ac69c833703f6330c80b837502ee38b4072902d1ff2125c81281b5150a010c17580a108ce0a7412d92492e7240a43ed8b3312fe1124745429d86a24ffc25a41fb806600c471681751a9906d620b849f2041018619c8061035616b2030c339205206d427f85230a5614a481085f51c5a00cc0fd8419008e0bac03085db09e640b20fdc0cb017a409424b8dcc80c306d4291852b053a3bcc2fa848f18fe08142fd8ff9192a086463681bb206225b42d984f500fa046c03087bd06f607ec2af82cf0ba60b8a3dec1ab1b1d17ee2478c7f028618e44b381691fa60834ac590308beb31fc2fd429d867206d429490210a56148c27f848f18fe06446e6901700be17d414e8e2d0bf70c6c332919c853b06446e6902905d60a7452d45f59ff2081464a821918da06ec6988281066a40c42fa94ca853b032c0198419008e17ea0dac1b5204a125c19c9029036a409414e9595091e04840a18e2d024e0ccc6e680bd202e0cd464a825a853b1064248902084b700cc175902d09e6489a0dad595091e04840a18127067240a417581ab084606d4013802d053a0ccc6e681911de6405c19a8c9504b50a7606581432b2a38b4019807500f60bac0d580b7093e43c414e8d311b1d0a76810804721e20974814842300f601f41858fd3192a1ef488f87fb0d6e07ac31a8bd2836b405c19c90290846032c247812102863fe4aca8e2d006601d403d81270616012c17581ab066a3f4c64a80450f7a49243fd87db036a37340c88ef304b70a740658e2d00661efc3e58d4d0bee40b20dace2d05d606d401280951de6096c9e88fa705a2074a0dac0b7005e09740da448f867206ac0798ef30322373424b85b086730bac63f814514b2123c80b8ff92af6556c28c88232aa23bcc01480eb06720cd433281911c5a32546e68033092e127c812902112c61f6c12d8fa71cbe074a542c0cb14b7125c812448fa02e29640a2902f0332064c6e68ef301e647fc9d1940b0a26123ca94912f07525d6a247d02109fe40bc0cc8dcd03263bcc04a81ab1a9a330c1ba816d0ac240b424796072049296680b93f31d5214647798193205d0bae63f813b027204b409990291ff23a4c716831b01d65654196832105d6144c27a492f925e415251ac13d18ad28660b99212942f0bec1ba961c8987130c57b4a059a6e3ee24fdc38702e652520d1c57d034527d62649126936715c44b24995936625cc4d1890d12b51d7e4be89950ebe25824f7c04b128d277e06c949c93a313cc29f49cd88760204116972e936b36fc1878d90934b1ac428645b98b72445a4a9d2750b1602642d648cd899228623bac60b153d1b061ce85f88c9b012c952453d9a5e5c5a255c45d09550dae8a1815906d6318a221c38f1cd90aee33c829b100a22344da42b98572193453682c50c9a24dc5608735134a473c476888d100a59ec27786090bc61d2415d816914722b44af189fa85770e8c3aa87750ca6196c466838502be17fc9d784f481275404027809285732b044d2864d126e0ae426c84db09be0aecab28a3885770afcb608ab085732b0439a89a5239e23bc3f388e923e223ac22d88ed111a1a64326874f0cf2559451c829b09de1b042128ad115724ec44ac8b9317fe054c15d82b91592255c4a98ad1157215e414884430c2e277c89884450f4614f40d787aa938b311c1c149a58c9a07841d197148c9b2a244d2864d28361a240f049a5951226945608735239e23c489a88e9224a23b4446880512ae12aa4d2cac10e6a11c48e744ab8d32))) (q (ReplayFast.packedGroup 6 0x8cc15d41838b72147c9a941478d3212ac8f0412d88820a42084c6811b09037e079933a815f042405780df1bca012c4a38d2706ea24fa08bc4192aa504260278df101be37940b98d9f009636440be8d7f021237fa057c0df1bca013c6f8804b1b2202bc0be81731afe37fc6cf8109833a38042ce85991bea37e420b85072aa902be0258367015e3774033806500d201ac4a381291a4e0bdc2ae8363015e37740338069174e0c9c332836481bf0e6c06f8db1021205ec6bf804b1b22045cb848dff02e2013c6f8806700ca01a40358d2508b224c46f685d5071a25149738f3b1d7a08ec95b8006822f037c6d8810902f635fc1c480af1bba019c032801f00d201ac6878d251b6e1ea416e839b122504260848d0b015e377408b82f504a236da08bd64d0213342c1c480af1bba013c6f8804d1b7e019c00f8d7f04a236dc0848117253e075c3b78e030bda4404b2d8909073226fa08bc02100d60fd46bf804b1b220b444bf87db10ce01346df82511b6e04ac06f8db1009e37c403483330b8a1764701820d0bda106c56d8619000e042e35b975c8213012c6c88d0b04a236dc0278df100ca007c0348ded082a0f3408482d102d225fc3ed824f1092075400385c507ce0ab42328bbf2d9a46846fa410984a236dc94f8ded0096364409580e5009e37c42e2810b01d3321408340df803e01a4074828501d2012c6c8812d009e37c40268dbf00ce01a401a8207021237b408b964d1afe037c3ed85d512c637d2084c117021235fc074964c8213012c6c8804f1be2019c032806900d6349422c814681d3013c6f8804b1b22019c032806900d603a46bf81091a02310c2ea8d2508b237b40a3c9311bfd0426168804b1b2203a46bf897f0fb62124019812d009e37c40268dbf0042042470181471b6e500c6f681830b8a042c1f44183803e202a0a3c2d1009636440748d7f12fe1f6c3f98033025a013c6f8804d1b7e019c0348333040e06dc12881cd12c6492468585c51bea1054a218dec81d302bc6ee82f51b6e03a408bc2511a1503a602581ab02ea251a057c04d009636444da81fb04b602bc0c18d7e815f09bc685803103f6013c6f88067004201a408b8db1015e03a420d8415082e380c6f68df528060cac6db85c509ae06f2074c1fb009a012c6df8d91025e051c07483bd1b3e05dc6f241179a1607ec026804b136a36fc1058d91025e0ccc0b78d9f033a03a470081170fbe16742cc8df51bf2108ca23426f82f606041378db084b7007c03482d104b60a160e98db684df0ef46f2425b80960b6c16b8d7f1bca05f40bb894683f7012c6c8804f1be2141c6fc84ff0fc906f60268dbf036e012c6c8806500d226d40de8d7f2c9a0b44aa687ed0fd627b4126825d0556001a0dec2db03070db4659414784160c3c42a410b89ee37fa06fc2dd12fd01867958e3680bf011496f40598296565418d80eb233a4634289866480573aa4661400783063a4c003802b205204dc71680eb027a3fe402f90168057405c00381831d265194015959527e638b409a8ff88057001c0c18e9318fe147c28984f502d24674716813510023fe2003c061000e40a42d1859903063a4c015851d00b23bcc01e84a480b3060c7498007205200ac28e90210a26151428f84ff0b3240bc2d19025205a31fc80b819f28ca373427a80d102d246747168c99203e581c6a694712ada002a015c0072052166481785a3204a060c7498145205a012c63f860d1de6153c0158e2d006652dc092802901ee2e1480b86db066a0c940b48fd3192a3fe405c804500b20b6416d900b1f4e05fc37e8d4d2062119c6668f3e80b3291c2bf8a4e8057060caca8e92800f060c74980071c5a56540038e2d00c214ec0fd84ff0056016429f841f028d01660b781fb205a3bcc817854f10ea21042b9817b1a9a11a40a3402b83063a4c0038e2d00c205bc779853b205a56542ce84ff03f64094211817b0a7e353443a8467199a1742003c061000e40b429d81831d26012c02c902f0b5219c48188427005613fcaaa8ef31d52405a015d031084e037c81681831d26183477995550a0240842158143296e0494015832d0fc501660c18e93000e050c81684f3006631fc2ce8639204a108c12d8ef327ee039caaa87d50fae13fc3f593f3296e0494014830b06523f4c02280590f820d5410390310dfa3e9a02ccfd318fe01644c6826f04ba0a1424f84e103d618b47d381bd17a5001e81684f31ff2001c9fb8ef300c2042c16c81732015096e0c18e930b0e1832003c0611ff2001c6a6902d09e61f7443e945d20621f6c3f981831d26050406b825b053a10e45bd8c27040a089c7e98fa7008a0b6caa695490b8a407c23c95ae853b096c0c18e9302823fe40038d4d205a13cc3ee887d28ba40c43ed8853006614ec63f90250b52108c4e884ff0c1a52dc0928ef300560a741999249192a31b419a896d067614d214ed02d093e05fc810900b096a011c64c89d508b2407cabc8c6c84b73fe40038d4d01ae060c7498141205a13cc3ee887d28ba40c441a87d50fd603fc29d805b13a213fc3068ef304b640942d4826f093e54a481094b7024a05fc12e8c9900520c2c76f901f03ae3b8c7d384e11fa5096e816859d205e340c22c8499033e3732003d02d09e61f7443e945d106a1f6c3f9825b206210e481680a103063a4c0038f4b0282) (q (ReplayFast.packedGroup 6 0xd9e298898a86c70b4c09685ad02e612b43b9412d8b4210e2032c43d00ca0b4c25f812d08360bdc2b88961225e259217bc95106d22b02096c98f12b644bcb8189a280cb10f40a9841505a601940b384c9097e02bc4d189cf025a256a057c41b015d0196010806509fe054c20a8777009e013402484ad28a2451c2e18fab0e2e1c241db88e70afe01347f283eb10560d9a032c06700ca01a403582f6815f26cc4a840218b0610f4169859d0b36019c032806900d60bdc22483f50b0e00844be898f0ade2b02010c2d30b36167420a84490b2a15dc39a802100d60fc40278049009602bc7bd877d032a23a47658ebf23e213c41b189650ade252a1b6c97d06da263a23cd63f1f2215b47b3444980ce019400e83a32e125a24739443d887a0b4c2ce843d05a60124025859b107910f621e804b00921b5221ec41505a6013c010804b00d605bc2d185310b4e10f425f83f12d5a258221ec04f009615fc76690cb0a0e437a21cc3af095a1db220ac415002225c220ac41500ca01a415681bc88531674214442b8b3a251a214c04913dd106e2b7856d12950ebe033806b0b2a0eba20ac4c905a50fd625f82d286ab013c0258eb885a70b4c1aa83f500ca01a415683e887eb0194027804d009201a41568007051e2f3c47a43eb91f226fc0f1892a87d30a6c00343e78ade1b721aac3550092013c2bb84a4875f215c2a44367954624740f188f286ab0b4c4068049009e5c44228835513b225c44cf891f12b10d8e4ad89a30c4625ca1aac049009e09f43538933009a01a403592f30c66181c37d876c85a70ebc16981e10f3e2762169c06906aa179c5c7836700d61adc31a83af0aee4464476926711d61ccc3a7859f00ce013c02485830b0e24cc4cf898b13b2137ca0d81ef06ca0f9c4d886730c161fbc39282d306c50f9ea0d801f00d21ca4b0643af86ce1d743bb976f171e0d541b3857722320ebc2bb85830b0e26144be880d0aa2253a1d7cb8f06aa0d9c34e83af11fe160c4cf43af971e160c5c7835506ce15dc1f3843f223223a402780492e220eba1f3cb8f06aa0d9c2bb87330b6e25640278049101a32e426388f4875f265c46d896886cf2e3c2c5836686c701240258d3e86ab2e3c1d7879d0f3e167c2cb8067009e013403489bd06aa5b9c351862106c61824369893b0aee013c02680210092012c0358583101a5c445e783f3087e0ee44ca8dc71daa26443af8ead09e2118c4a543af937a1fa44f0804f009a0f9c4ec81e10d5a1a641d7860287cf1fa491143af83c201a403586090c6e24dc49f8399aace22dc277436d8ada25821b4d49b12b10d9e008897886ab013c02686a32b650d2e0c49621031908863cd93188437389c6a98197031e3c020fbc7470d5a482c897939903ee46ec110843b259e151c10d8c1901020ebc45284a3111202cc06780d101a626a4b798e510a26575c1dc834b1cd62dcc0bb80f086970ee44c883b91a3e371c4018abd0afa2b2c0918f67268a27da10dc1f7273210ec90582210e8e1ab48dd92cf0a8e4e5c60c8081094612944448659016626a410d87010bc907de9cc920b04421d1c35691bb27921874273854703ed046e9cc920b0442193408d8c190ef10cee1528a23000d0cde1a581ee85d70a3c50440db81b602aa132c4bf1b8908de149838f0cea1d4c34d823705d61d8437386eb0a7a5c5c056882f111a223cb32843f04c90bae11b869b0ea6237c46b91a3111a450c95696650dea02b42578eee85c708d41ca8f3306d10aae0d593be85530c6c0c541ef855629841548a5f040e07bcbbc876c85570aac29b8a2f0552297c10381ef0ee61db41c487011102451c52542db8eaa221c2e084c111f6015421e42ab840e0aa452f82ab149607bcb28876c8557216c47888310f6a14dc5178a4102b215f4b389663223228e452484fb14ad0aa61548a4b05562984171858305b50b8e2bf82e285b70aa45258537145e081c41590e902a6530c520857114710aae1548a4b040e2692154c537145e0e3c16d8a6102b20aa41b588d711a647d48aa42a9840e15ec93a8a4884df15a42b78f4484b711442e486a70bde4a12103c25b03c209bc12d81e1040e1e7c52f420785d628e419b8a2f0552292c2be8551040d09be3ce8a6084b70aac12d86b704de1e6c52f839b053622ac46b922b06760a94802433b866e28bc1548a4b2ad258cc52481530aa909be1548a4b14c215f41378a390e322902155c6b7066e28bc1d182ab0f41096e35b82ab04b50ce62c5961484b71e8412d82a92366292a19bc33714be0ce412dc25b14710ce619b8a5f0f3e07843cd845d14c10cde1c7833685571ddc15543378552292c88d82aa85530aa4155c01114810aa615482ab14be0bac51c8681122207bc4538b8713d10bae520826f00210aae3cf82aa85c744bc52442ab92222e4c51781e12e3a2984137845d147109be3bb826f0f3e297c1718a4b0d060e6c15542e38f3e297c16dc68307360a141cd88d7220615f488d8207145d0aaea4d8a49053b47b44748811050b01cc3b0426f8f42096e0f7879f0f360784530820d145e0e8c0f7820d145e1d548c38a53088e183c4f48975120258dc52b420d8d3219e414d82352ace0e3404f88b71eb9081e44b938d223228ac4f481f914ad07ee77a819d1d29075e10a82190d7d07367b78c451e2906f67cc8006836f) (ReplayFast.packedGroup 6 0x29202bc391010e11142ac400380da2c2426e805702d61c942da8751088219f41f1856b03960fec387858d2ece000c449889b0062028c2bb853b10ba21bc23685b3095e022c08080ff095e252407e82350d7247e2080c61701f903fe387889b10de1c942d9856b09ba072c001858d014600c4bb3857b2c4d022e9d58aad13ca0acc13d8bcb0a06315a036cadf161205ac39283fb03961c3c1cb89dd0b1a226c44e8153014221bc403881909fa578c17080ff00da28a49da8a8280db0e8c0c5405780ae2b7a031c57b2ed5015e584890d0af62c240b581c90ea213744f1890d0ad6159439284410116031c21191ab112648ac450889b10de13f42d983e30202021c44e88070b9a16d42a0887b10e621f4426819d0396015c03681df0f860ac415a806308060f3c3d18993138623f4910892c80c746ac449867300c5077e8d5854110f6224c33988990e7e018e34b9241048a2a7202bc84d103619cc124805705aa0b64920873f08060c541e780450f46077c03142978b0e07dca5441c99612072456f40fd81fa16a2123c8690975072626e844113c624340b587250ad6022c8d5889b0aca108c43781c910f216cc12341c9818e57120b5c5c5147a246448a8a4508820f8c2b58a5509ba15d42bb816b13c646ac2b2808b018e224c44d853b084612bc915886f114213f42d993d10fb6214c92482050392076c25d82050d6e0a5c2d5975d1f4a51fc7cf416b947a15d452284dd0b8a29542b583e302d621b444284fd09f216cc450842727a21f7443e82478af615020b5c609148a19f42b583e30882499c3d6938308da084c2128247148a0f8c33e87ad275a11042b5846d018e12bc93393830b8a295448a89190b6a1c6c4cd869514ba498c2b98a630b6621ac46e816a8b6713742b583e309fa04dc27c45758cfa29142b583e3088216d4311890d2ece22143da86090f5a238423684af048e1c6c4cd869514ba15cc8958a628ae703f434486d88ad32fd4387455989ba08d415985cb06de20bc41892670f6a447427b85588abf1cdc7a143a18aae1d2c26c86110101081e103893715f1081e1038b090f360e841d1879287431e6c2914291888e183a103caf30ea2081c220855f074215f4220829b0d3219cc2da875105222804119910f27190a4615f84410ce6171411d8cd5070a57cc0a9884f05221824a84939915d1157e14d8699148255941cb8a6f0c6208ccb3d8a008abb09040b183828aab1ddc28680111521154606e96130b6114f638491468a1b143429e88c914ca2aa439e858b26325ca455186fb0b6e5a2c54d875109be4bccb848771153e07bc1c486e28a1b1d742a886b30a19154654d853d155215ec27f8459121d14f69668a968a471adc291453980d614e2149c6b705262602057d5ed015d14de4f981888a17142c0c5432d857a05a4aca865d065a0c0a29ac74b0cc914ae35b88c90a470a6c28942079572081cb448522840f2ae4103852395721a441068a908a1706c40884207853624dc3488c490d6e081c57c801907460e5cab2961914de2bfcb3d8a01054a2a940048609012506de1c481b6850f06b428583c881ab035414343998d320e6228fc83b0b3e232208dc40f0b0e07dc08d853083ef161c0fb4513854a001a0fbc40f03ed13ee211842721891396331865b01aa150a26bc63f04ad006e00d89cc89a3006c3fa44c78036209a160c01b0581038600d80e0829b006c0a644b580363862256c01b165912ae00d8ee68487006c121409b8036026a150c01b0541126e00d8d4a891f006c66444818036306222ac01b0d19112600d8be4887b006c4c4443980362e22215c01b08a910a600d8b988837006c5ca441580362e4a1fac01b17210fc600d884287d7006c5c643af80362e2a1b6c01b09a10da600d8b8686cf006c5c2436380362e0a1adc01b17010d5600d88b0863b006c5b442f7803655c2171c01b16cd0b4e00d8b64825b006c40740af80362d8a040c01b0cd101ae00d8b6080d3006c5ae4067803622d2032c01b1699013e00d8b44805f006c017404d80360202025cf351ce9012615b82e28043065c6d3401d8d32177200dc01d00420b4c024804b0036013c4b0898f009a0d6c4a6836d0ada15c4a6182f6809f008416980490096019c215804905a60084027804b0a62168c269401b85a6019400d80678b42166c3264065803a262a026c0490096169c2cd84d280370b4c026869100361674256404d85a6013c025876d075e249a00fd0e5063a433a00ec2d3097e0d6c0108067003a01941f58111126a0b4c26483eb095a019c027804d009601a403585a72a1a4bcc37d870306ca18dc1a18605003d019616984bf06b6019420a873500420d8c2d185a7025a02bc1aa43638092012c269435b80420b4c2cd8428825b25cc4d196b512b5006e01082d300ce007400d97090222036c0c240658042467a00fc01f00d2074c033835b009e013449481ef137a3e544d84021882a0b4c027804b00420194096853106c61cd44c5436385a600840328363095a0fac1b485a7082a0fc42bf836687e3013c0249451009610543bb8ec50efa23a489283f1120a059c2e183b687e3054c9dc899f02ce24fa1f5c4ad28350d9e027804b05a604b41b3436980ca00841b1879f05a6013c025812d0a62054c20a84bf0572110420a8369052207821b4c04f0096))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee15a8e44808f035c7b1804700563aac02d8e45025600cc0218d1b031e065c7849075212202ec4129083000e423407380e907821efc9248e91207a21943ed84f702a225fc83d82d108660a54ae98fbd212608941848cd908ce358a074c0d71ec600ac75580bb2106065c8488d1b082e0a62073c209042a083c7f0903d059e3ef206bc02b1d56016c722812b0066010c0a785a30b32420c848908d2d0e06740688f0920ea53140b888250502358c0038fe1018e119c10493f9082e109483e90930f5e241a05dcf6300563aac68d8197092e424202dc05b01ae016c05d908300563aac0ce859d212102ee05d805b0b3200ac07440bb8176421c2118d63018e423423380e70c7a3c22074d09100b6091475540e782de016a06bc16f1e1102ee0bd805b80563aac7b1805b00563d8c07681751a3641d44128007078206d481e405b831e3c22028c42d03825d82023c0cb00b6420a015c0471ec60144848969b032641d478488250055016e06180bd1ac62d0c6f2405988ce17f2023c04700b201442d4405980b6011c843814100a2423402c8f0902de4bdc722817109e6358c25f8ab908d241ec218948a80b3014402d815322224234848854f008e421c02c8e4501762bcc8468047210e32b4278907b08624c6c07540bb80a24244023908700b6423402c8e4502a644442a78141195a0db4266919d15e613c4075831b20f60f541ab81d080b3054c888805880b7011c84380512122183478494b72b2a03dc722908d0ac60166279815c808f42340289091008e1834784854f028252dcaca80f71c8a158c57984f72b8641ea023c5a32106050427f85450a3a41f420b804700ce001c066805b01ae0bdc59b822d1fc2424c35d85ed09764c4c2014047a0ea40f428e907d0a8a13fc84685a32106050465680591c8a04d402d817105ee011c784405ba11a581c6b14047840a01dc65680591c8a00cc64c960720f6358c02380cd0182402c5aa8de4808f105c02387ab27f2213422c83cb1fe101460dd8599037602ec0288d63018e016a028c0bb01ce014483e40e7893e3794042c0c105a90146028907b03760e4481e808502f63c247229087211a04f464c805b8b3a420a028c1bb072240f404280bb02f63c2472280e7210e4234279805120164fdc3ee887d0282167484180c128ba379484984351c690146722805100b631ec06682588177421c0dd80bb1ac605ec8468e4509e602147848e4501ce0e4481e813d03d641f402384190f820854108820b20163ef483d89390b8a03a20f5c0851e12039c0dd80d7072240f409e8141093e0b6c19987c1040a086459a909281770e4481e9087027a021478481bb028202ec83e852905b6186caca80e31c8a1244841827b03d6119483d829f04161f0213dc031207a421c09e9699053e127c10595b11bca1eec22c944c817702147848031072240f4843813d03760504aa88cad008e106405d92490fb603ac72293f7211903aeaca8315063502ee0428f09010e0e4481e81bb0282085410c80eb0416402c849827b05c6420a042c39103761834abd816f09fe14a48438e4520fa05c46b1803d1bca423404280bb09e6421c20c80471c8a00cc81e8ddf0b3a176c841820b04f741ecb4c8abe8377161c1a2836f20fa127c1b7907d079e421c16d8f630b0e09ec199959503750f3e1b7907d2af63c247b18191073b127c6f2436f9ec60dbcabd8f09072240f40c8955b1bca41d4011881d0782001a1c8c58706890dbe2c39595210e10647b180470b0e09ec0dd8345a7e641d20ddce45210e06ec15ac4f32119082e81e8211056906ee7b18033207a0f04805813b244e40f410582111fc23ef40dd919320e90ad615a8fbc862b14d48ce40eb827e03ac656820b043208447f090931f7a25b432242db88460b562489082856b40f410582191fc2313c849429f808e0ccc14cc49f20f90a5614f829905290a7e2ca9083084a105c849907d0a2a573a14aceab0b0e0a5214cd57b0b32061c28c825e852b10cc14a814b0a910a5621985991ec609ec9708e45038e40f47eb8345176509ee06580bd04b3420c24b8de4848b05bc0ce8f08844f106420f907d07a241ea0f5cbbd2801077e564856d15b9072611385d92846500a0e0c7470a9106e61e8849308ee14b40e0848b0a5d05ae115812c82bb153c5794069843a01a20adc27128ad040e6f48103033e06746c541039b32068473141018d6a14ba07fcd211a16065469940fd96964bcc5ad408b8b8a000c584808b0d16133c223962528de0154b8895290022133c34584472e221a9c942923d0cde476c14f84350e0a2722052c79f05b5028e26086a70d163a0c94c408b81162c24008833a8117028c045800316120044b44408b81162aaa051c08b155629842e28b0914aa03f40fc8b5b014a028a07ec4dd0b6a1d445ad8a8103960e742b682b1252220cca588609014a4e6459240a38ada20ca045ca6100db57740f04057985e087c11a838b056613742da8751052a0a6407e8bcb0bf20f841ee88171026022c40291430f86040c7c3928306de01b402b815b0f961fdc05187a681fb0a6414a867f06a64de4045882f07c2350a052c80916a5028e05181b88007000c56f408b846a0e440e5867f0f7e1f2c04595e504b1028e2f581ea8117015c052406d846a0e4415981cb0cfe1c942e58bb502ba) (q (ReplayFast.packedGroup 6 0x1c5c299840287ab10a477287990e86100a17ac6b11e4a12a2160cee501a202dc35880972d7103ee07d8a19298903ee0af8173299a0b02025c2f501de162c02580fb1c520e462c9888b113d0bd602580fb01de06d67a78ef703223742025c58b036a03bc0258f3105ea16ac2c9935301e10bd607b82018d625ae2025c0ef0b2603ec3ce81b501de0bd47088095286a02dca2b96c5224201dc2d58201013229f40258391022a3ce41ea8ea10af6283a1eac11525123a842bd8a10872328249448b1a85eb222c45f41b5aad20bd42c5883b113e162cab480fb2ed20e442d5849515d206d482a8ea10a023a621c8d5690f3a02640f042f5aad203ec07793b522765b9477b8a151e9d03ee07d888b06b90a2614789fe81f703bc17a80fb057e0a244458a5127664ef497642898b160bd407d82bf01de1e743cd828914a203cc9758377873e16ea144ce2905120e7c204428984761acc144883b2c950bd60778aa70f3a03bc07d810d0b164dfc32d866306ee08fca5f87990e86227c1c882f51c5203dc7b692ec8723057c15f87b9031a4ecc21082251cfe4dd422a8390875701d48ff410d81de4ef207dd36301df1e2c1d583ad01f6043407783d7073e0f521ebc35d07ae0c6c0c29529083f107c6cb8f0103323b6220fc41f1b46064c6ec441f8322067c7ab43d786ba086a1eac189030e54a418d84d281df0d2408680fb075a1e1c3c5875707aa05a415f839f0b7e106c97387b901de062404084ed2a520f5ca2843d587560fba086c0fb075a0eac3c4878b0f3a1e6c3ab87770b4e06cc08695290002467c05b86590cb6008c25192e726760d742328659054a090495b834d07ce15bc63989f884833ba4b208ff4821b169c07d83ad07561e1c3c5879d083e10c42358169057e0e7c2df841b25ce4d340409455048204340bd802f07aa1e743bb846d00222ae2236c2a50bc234541a6857b037511ae152835d1f323702232c0111f2110f60ce819f1b1910c61d583ef01f6169c1a4878b073e51544e082c0883f1e243c5865088330afc9a64403854a37041a681bb0af60ce67808dd903363a8207dc3ad07561e243c5816706ea0dec07d816f298a037c9a6833907df5da47c843398f3a0a941ae879b0eee35d4008865115722bcc2b78a43256e3fa207dd7690eae1e743c587890756058c1be837508060eb4152815f06f6059c0a987870f362bcc19c85bf09b21024a9492ed2d8a03ec03c807700ea16ac0058ab9108e15242f084ad256e073c1f74409854a3154665839b256d0ce63cd83392a525b141a585aa88070a7caa7847b0b550ce61ae86d508f238a207dd5292d8a063419c80fb04be12221f7c90b2bce2be21f3ceff2e8e41921eed52904da0f721f0ce3d0b550f762e08498846318243ba8400820308c43aa823504662a244f8869102010f2e0018b4a873b0e1c0bc837e83ef161c08d920b081e07dcb5d84a50a6251642d542d38d8a1b2c2974051873a014471082bf09921b8472881690eb60b4c18195cf0a1e144471b42d38296152428785ae80a30afc1ce875b02d213242d7850f07960f7407683e7005a014416984ec80a30f2c1ce82bf0eb605a426485af0a1e0f741f3802d068a0f848c793cf029613d41f780512e210fbe0a595cd1e550f9e0768065057e13241a283e1231e4f3c3ad81690a1e052c73482a72e210f8615f875b02d2143c7348f3a87bb0afc1a283851e7603640c443cf857e0d1406993cf1e76463a1e5c2bf06060c1c1a2839d2bae33544ef818c873b13242d8439183aa211a1b7c497092a14c21b6c241005d0d1611489d68667088c9e7431586ae0d64026423986ba41a207dc4bf0b161dec5108447080e55a463b408f8b0625aca4d8583001f11443ac868f29864c7ca378917097e1214af5808f01f60fbc2c783eb001e08e4a94430f8b3e16743708cbd03c10b1e16396ca8613366c0d08e6685ff42840d08de685ef2b5c7d882dd20710bae59f90e9156e42fa171c0e900550b3e167908885b70a5416ac5710ade2bca167ce5505b2419214ac2950f4a2b3215ad03b1d2a06846e7429f81be0c6c0c641fb83f640ea0a4c14927c90a6617f8307057a575a13dc27b2d590a562bf8ac084f713cc726426b8d3a1cccb4b41f1881207c4247425b873e09661cd802a848b15c45794101888e0402113d301157108569cf8dcb0f6a2ae495d86810dd21bbc9bd4211874e12e4015420b84d60a92104c0b9076107aea3f96810dc10746353854283831a0422083e683770a6c17541b98eb2096a09bc13713a106d6089892e82bb0e3c28b40eb894203aa028c51b00a105363ce88cc8283106427d40f78cd61392002c079000903ae069846a81d3395c16c906881cf10f417185a881cb306c49e40d78df6212a06aceb71e2a067485340bb8d0e17bc27440858b32168cbb140478876309a015c047210e00ac75580bb1e82141c83e839d008e421c0158eab0176141c83e8f41010a035c05dc05b008e035405d908681ab011c843802b1d56016c72280e5025632b4a2781070846107c2138419044e1f54841907b212641f423b87df092632cc18581b91fc20c3c83a903d01aa053468d40d7808e421c0158eab00b6391407280431e82141c83e80d701ce55dc16a40e780563aac02d8e4501ca04ac06b81070fba21f402395bd210d035e023908700b6) (ReplayFast.packedGroup 6 0x6dc54d41b982960f7a004c3a3001103a60f78b2b0ad22a6a036c01900da1a240dc408f8b5e16a47288f2b029e039a03dcd131a7501b6036807b01d216042ce808e81d300649688173119d023e04782b9020207ac00c970903aa05cc0b78171119e31e401583f928fe3b0403f950f1b265d740748467061d075604782b9020200640ea817f040e1db432c85672ac631e2103c701040e159a03dc06d0b0601ea106c8bb1ab6413a03dc20d020207ac00c970906ce16b4124807b00ea151c0a2815103b635c42bf8707117a57d41974249803244bcb74420d8032160c9688177119d081e1e98c7883d70064b8481ee83ab1dc4b71877280db01b400c9709082a03f45558b090ad2298207ec101169501b600c875d01fa0064b8481ef15be105408080190f521a442258e9d02f226dc0368aaa836f07bc0f095dd1655051e00c970882735ac41fc94fd03d5040600c92f281870a941a680068033006400ec01100962c2200cc019074604e43cf81e1003a00643b483890d32030c17e83a506d223b454d801505760f9408041398f3e0a940f0829b003a006434c804b0eba0e8c1d289f1076e030c17e901311da0bd40db8014818715f41ea8a9a803b00643cf81e1003a1da41c48699046a559c22e820d05764f843ff88b712ae20bc0a3401d80321da41c4879f03c21a6400e8235013e0e64ab3845d2db208349f080310ffe255c56883c707864a9c30a86170272030c454401d8f3e3e6200cc01d2b0e1c043cf81e11ffe07bc8c386910032116434c829b072e0754998800911ca15f447688f11206499c402888d226a0d441a98613221a13bc1e384af084a06bc10389af27f1081e0e5911d2cd6094a004c1ef072e0784ab2829b165629d4b0c967b165e0a9400487f92902024a0eac79f03c20074348820d1ffe07bc8c38a9f002a2a6c1ea96dd08960bf42cd847f055223b200ac1ef2aca299454f83970d3223944769267100a26e400a823113e100763cf918703c21a6400e81d515a2081c54482352bba0e34a5181ef223629b41fe8ac8840f075400e879f03c2461c34c841515922394476888d09de18241de41d58f3e078414d801d230e1a640ea8415040e1c9c5958a9d0c16182439541d58f3e078422e801d225e0f9200ec01d0572160c3cf81e108ba0a6c2bb82fd11da499c47585970b36461c3a7804b07ca081c3938b2b161a0a1c2da87230e1e4e0c39a84db054a231c0f781c719aa0abc1a28846803b1e7c0f09187003a51fc1fb968107f2009c01695eb00f201fc05582ad03aa23543e38c02803b1e7c0f082b9230e007414d845d04920f94103872716562c341f1857f20f240741818895057e0d12124d187082a0d9c54f8a9107aa00941f18f61203900763cf81e1003a461c34c874f08ba0f94103872716562c342da83e322a615fc6b688ed20f242ec124840a87cb2a6c3938a90803b1e7c0f091870cf2105414d845d153e2a447a483d507c642ec00e84671ad90f6e5008cd515210f562bf912f152d0ef69cc85e2872310044f84377a74656540c242f5800e0bd4b7985830b0e15dc2cd859715e63dc4143c3770c121d3c586899d03c21cd426d91cf11da23ac47488f10cf2499c402888d103e116c8929135003a051c1438425153624dc1d18b2b0b6a1c8c4048617118e0abc1c8830303de400c70a84f122390e465978b2b07462c3439a89991ffe2ffc8c18a2d0572058c25893830126071c53a83b90602045412e834929b90dde58681e10e6a19e44274303872e07ba17ac5831671080e11695d6810f021c10142158afa0852176c04b0f410b06220846f2f0d0aa61ed8bc0853f55cc2d6406380c645048a94201853e0aa20e2ce971e9e065c82241838ade115a07dc55513e1012e3bb801101f6012c3ce879b0eae07845378a9107ca080415b8675038a280435981830b121d0c3cc82c115e6056422b88cb2606171c38e868f15f10b068dc911109c6054c21580732605071623e8aff0d561d0444841838eee004457481c50e821ddc00880fb14de1cf40258a910ea61e743cd820107ca1d5c2c5917905822bcc0c1826f0e3a2ae457c868f0b8d0b063a086b3228e10e426c871722d618ec9368072838b1e740f080990f361ddc1f286750096004454880fb0402162c57f85b714de2ba439e8753038a45341608af3030609bc38e8ab929562be2160d5eb228e467c20884d90e2e50c4262874d0b5607bc0b9816f060507162c586b30e7a4b3c55c826f15e644848a383690872164426c87170cb60a043a6863b038a07bc38e81cf15f108de1cd8e6484032a441c783e483070adc26f864b00c6137c877410da33e16aca62852681f71e740f080fb0b161ddc008879b07ca20ec3588237140103ee3bb80111522012e445804a81ef0d241c483bd077503be6f590a0809703bc07d80f70096162c078404b8b16012c1f780ef01ee03ec3ce85930306043497696c51ed9060e9de82a51f32332a07bc0ef0722162c07782011dca03ec07787570cc61e6437d81830b5603dc17640fb81de167c2d380fb05820bd2025c0ef07aa4d8c02583d506ee0f5e1cf816f08310dde1ea804b0b3e0dda1eac04b0b3e0f5479881730b750f56025859f01de0f5499d93cb01be03d43a1977f070d0f56025835d01de167c2d285a70f3a03ec772842905820f543318783070e))) (q (ReplayFast.packedGroup 6 0x39a405b41e38096254a0a0c39b077500fe108803f23aa16ba061c717059a0f64017408f998208840a090d2810b0a6c144400988721d0c02582f50f1e00242d6809903c20534004c009099206cc00482f5075a1e3c3c6804b0e821d0c2d4808f003e4b5c042401f8096132422785a880130bd41d6801f298a1d143a193cb0f1e012c0f187b307ae0d74061800920da06846ee400980123d9c2bd90e881870d7475280091d9d007e3d982f50e8a1d0c9e583ad0f1e012c0f1845501320f4c061857b1e5a007c0cd8e01092a16a222aca7d022a0f4e769857b01850c5e10880a280a30e7c02842f58096319a0f1c4550e8a1d0c0f1832f073e012c12c87430775078e3a287410e860c5c1ef82f507a6012c14781e3000e3f3c8ad83131fb50c5e3a287410e8629c458e8a0b051e08cc18b44558e8a1d0c38583ad2cf244ec1cf817306ba0cbc3a18745113e41243c281c4888b1a2c2c38291124507de44688050536193c32384452c12443499f91e0802f11042b7872d002d04e609c81f688971c7c55c443980964ae2218c6b7042249d2215d6e107d5095612a93eb15e50c5e18b86eb268910a67618b211d7510863e784251ef1099613286b5052a365463c405b82f6016a20cc06103c1016e12f85a50b4605f4244805b18f20e6c1de43f987f2144a010c1a1004109164658245159110561da85f1077106ee2bf81ba862f1a7c39d83168013002423c42eb80120baa0efc00903bd104e0048412881f0024900440b80122a82204c0091355100e004963e88030024af343fd80122bd21fcc009256d0fde0048a1c87df00244d043e58012299a1f1c00914ed0f7e0048a7287ab00244f543d3801228321e5c00916910ef60048adc8777002459143a780122aa21d2c00915310e8e0048a30874300244a14371801225021b6c00916710dae0048b0e86a70024598435180122c2a1a7c00914050d360048b50861f002453f43038012289217bc00916b50bd60048b1e85db00241d342bb8012293215cc00915b10abe0048aca8553002451d42a580122c5a14bc009160d0a4e0048afa850f0024580427b80122baa129c009148509260048a92846f00243974231859a00ba06dc49901b6149a110c425084e3a0210fc0090971084600482ec84174fccaca8ede840f00249f441f5809649d20f5c1eb0012012ca4881f50ae2077c2c5937683eb07d4386804b0eae162c92192190a1a2a2434585c683eb012ca488b0d03ea2a5c45187932486054c1c4857718bd07d626e871f06e21cc43c041eb918a1c24baf41d583de0accb6b41cb85ee220a0dec739239d06e6025948c836f285cb4241479e3a255478b4139852e482c207858703e9029600480a48203002411b40fd80120842029c68b0d4e014a051c2a50379014e94c8053014503de1dd8fe701ee0f047fd40f98772183c1da40e9a6b20db41c3408b8012022a052c6b705d9022e35b825d05da148a036cc81285901a616283a080af07cc0324019aafa3054319400980ae078400480192ef23d92031d06920be119c6af40578012162c031800900325c24b8e8755069e16b42d4817302fa015c969876d0ca61e443cb87090e8a16f476b80e915e63e440484057803200241a7822100ae1adcb91971d0eaa1bec3b587910f2a1984359820b0186001c0dd82930af6487a02bc0090032015a031c0090032026402bd2cd0a4500560a2851906ed002604581470012040400c80150f525c543b987710ca61bec0158063057201b42a2805700d20e5c51b40698536001cad1806880af01b400a814700ae0d2a034c59900d218042f1932680db006400a87a900c6022c15c81b7224d018e00a80190202051cb8a87a9036e018c63c967707f23b042d8807f2eba241a031c0090882005400c81012e2a1ea404581b700ae05ec0d9817101562fb401383f7014a16640f080e90d32161c0368063152102962be90e921b6118c85f4091a0da3c142a7906880af00540db8147003216c402b93f101b2330a02bc0190f5206e45af4015836e006402b85b102020054b3b85af0116024463c81388123051c0db801900ae16c405291af002a04040bc849901224e5c0f0889501f102463aa868903aa3d8406c80910d520a8a052c1b70032015c2d880a50b5d005600c81b700ae16bc2d88015014b161c72f4015803206dc02b85b1146602a40808015014a0ab200ac057003206dc2d88a3302f20e8c0458147001204040ea93970029015e0bf8f9d00ad00560f08c1702b2005202bc17f036e040400c80fd0b5259dc63c817f02fa04040db801901fa16a4b3b8d1107460e240a38b030116002455c8ad103de2a244ab81cb046a15f41b580570be503f604580fd0273161c15c40fd82fe06dc080801901fa1a2409c8c7881fb31e41fc807f2eba06f2045c009028e022c07e41b78032051c0f583a3036e07ba0f5c4c9028e00640808009097e5a040f582070ad6087c85e4207840e078210fc1eb07c607842b5829b0a46001c46c95ab20d243ac19b8a79046211741e5420795122b44aee81ee83d72ae458481e108ba2a42074c27b2d5a394c85c406d95ce2a32004c06d02020064b8480e907465c545f6816300122cea0dbc397005503a60368a9b020201b400c9709036e2bcc59581ef01d2087c6178a130c125d020eac68910e103a60748ac8836f) (q (ReplayFast.packedGroup 6 0x4348cf80950b91003e0078107225e0cbc2bf86b50b061144201807304221584af584c90906172438b870909d6015405a82f30d0600bc06d86af1a2a0cdc18f8a6a801f160c228912f001e041c10885612bd61a1c38086d12c5d041e7ee80fc81230abc1ae833b0596132482f852101fa0da435b84b310c61f2408380911abd041e1c485d7049e09446ee80071f660ccc0fa409190ca1f6426486a70932377413e81b3036205c40bd816b0c9202447828e3b1266304c0aa819b198a31a4083427d899209f2157c35d2dfe3d9c16582af06d323dc07e42cb8992417c834845900c6118c829849902d609f60a7827c82d713240d881b30d4e131c0b583b31e3d09f62d89353245d05ae35384c702d60ecc13e41ff83fe4b5c1f94231859608c202dc49f00b50d9e1cb83d486af0e6c15d433b8736100a157c7e1055d0cb635387b6854f111c153431f8736425a18bc04b062d0c7600481ea8417082c41643098096103a06cc0d906210c0639a850885df012ca4142eb809647da161c04b25990ab62a882ac806f15ac01b42438e22090a15cc2c513f50a9e345866e853311642b78214839f1a3c0e7842a852b12fc9b1937f299a058c1f5897484cb58f42d5408182a60202116c4cf0b621af418e4203aa5206220a0c735028107d6a6691a8839b1cd41ef40039622000c58c41bb857e0c02027c04f0be1053e26485870b5d0406176818881bb3cbc01740c38a3a4d4a051c0d118a252da042cd272af6073203cd041084640fa030c40d0851016e16580c2803730dc8284005800a08942cc85a5029e0b0c1b2934305de123c2a2843300b6006c66a8a1f1c42001c04281bb1cb1006e2d28005044a053c1b282ef058606cc00d805b0056123c2198545054e4d0c2cc85a30202018403c81711cb203740518cfd065a0da206ece0f17a206741968e08814713dc6678f19065a067463440799c4210cc6958c79072601e46b2839b057101e6246829480c308940d980610559016e0028225091e10cc0a781b306ca0bbc161801b268616642d285a30a3e4c643a28a1f115a1e4432987c526ea00940558392800b16942d180050a8a016c03381b3091e0c5411686e100f203f416289fb0476028a03cc0fd0752028a02dc54500ce16942d1820306ba10dc02d81f506120ed202dcbab03c1001619d8079063e053c00283a900b6397c1b2405b836616944d3839c800b06cc02d8079063e037419385990b4a168c1db80fd2bea269c18a83671a5610cc002826481bb1694445851f01fa269c0d9839c80f316642d285a300f2037418e8229055a53f43db426598f2099472c8ab880f30bd419d85990b4a168c03c822d06ae1b8400380fd058a27ec11d81bb214d01e62d280791c42123a03cc2f50676016c0a78365053216642d285a30356123c03c843b086605fc695839d2bea50741b3826505d50cee0a78e3e85d7359417541bb83760cea21bc2030dc10216042800688373c1c753819b1bc11036490846908c634721cec31506ae0a8c21b84331a5638841c9c00718f227e2064cd05092e0322170c39b071a0f92161c2251dd507e63a485fe807f1324108401583de005454082b12c460bdc742839b1e7a103446e88150d822d2c01f86870b9e07bc540962305ee0e6c7428f3d11ba205417088e3226a0d741e1828d049a498472884731abd00fe17b854d03c1005617b8e8507360b1420d8a27047633540fc93b507520e745a981730d063cf446f888d058608440f0829b0d2e001c8f188d9095e00fc2d880151a4e0e4c19e42c385ee106c51393b502ce2cec0a9926111ee0b0a20dc41b1fba2cea20dc25d05ee3a141cd815d1e7a47940f088d72456498458488f72c922b7a206c2f7144e3a149a243d7aa1e4a14264806707a738f42d843ad872a388a17fc2ff1d650e3e1cf802a86d33b3c874819d1e510c667a88ca91df50c5e2c583188173012c05c405180a20c261eb9380858722e456f42c18d021c7c26e82c085132144aec8af284d747b402942219c7210f4184420984123b746d6819f1f1108266da82c283d70bd402582088273132409c41c1a25a22aa0dcd12903dd057635b831680a70eec1108a9700a62c940a093c703c105060a083bb03d62c5494788d72286440c1108a9700a62c9438e96a714e2070462e8a0b1516057458e941d0d9606e20f5c3bb00a62c941108a9718ba282c0a0868706d2446c58641c183820eec0298b2504422a5c72e869d163a1324a4941c18776014c5928221152e050458a928f11ae238c8819143226a070414686f10bbe05720e0c3bb00a62c941108a971cba05041dd8b15251e237c9338221152e014c592871d2d4e29c462e8a0b0d3a2c7494c89d315d106e61b488d480a7012c0e08a0b00a6054c1108a9707760e3cb37885b11c606e40158173029907064648a7100a6054c1108a9707760e3c9aa885b11c606e40f58ae88373088454b83bb03c2110c57440538096088454b83bb00a629c415b826a80a714ac3a288c903c248dc2bb9191161a06e41108a9707760e3c0e08053158109aeb6b8ae88443002459283bb04420a24135841b161a372c574426b877607bc20689bb14e207e41358b1c8513002459282210776282c350828908362c34ba88ae88513282c0f78009164a0884aea83ba84433f7446a410d8b0613243538bf9021a) (ReplayFast.packedGroup 6 0x6560e4830482cb0b5c7e34105888e31cc082416187120d8c10f415d9eee06546f64131907a4e8c7034083a9fa131a03ec9251a2a065c030403f807e451c38487170e02160caf5919f02ca058422891b91fba01f43ac80a5026221640b781730056087c9a68caf010500fe8a3870908721c5c3808451237211247ee807d233e160c3ac80a5076e0ed40f9813106865bac01f815c8263195414f407da25e12b423d919f03c601d497684490da210a4207807d005a120c0988411283a4d24a2d41e3895a467c23d848303ea04c40a984510b0646e4a6b85ab035602b49308053028215fc0d288450ef9057600285a8813315f42bf83e3225e0f7a00bc0090096005c015831d11920b8200bc017001202640f5801f0012012c46482c307ca0f8c1ef81590af6162c0f181731e59005e00f804b04b2005c04cc01f02ba44bc04c433f881e59742a1426184c23cea0aec04b118216140b985ac802f10c405c833f02ba005c004855503c22a2200bc0530af605641ca801718be078455c433f82ba002454d80b90096232453a812320c102e61b686b100960bac0f1858b0172014c9e595f9061d0cbe0398762803f002400f41379c6604da0efc467206905ee0bd81de803f162c00f417b85aa05ea177cab905aa0a5a09bc20d1571007e09b84a100960bd498c833f076209d400f417b8ad60db20a6c1f501b504de0a681b1026e162c0bd4279888610f4026417b809607d42d44137809612842d195cd01b5040624c810082630cbc29e82ee80430084762410385da2d7a06acf610309016607881031bde03542d2840500b2427c65d8f132136108c0988d6902f639249fb87db10a6029425d83dd019a404a098c05901e203542d2909f1bde101484d84231e26031c23395890f9e21a405284bc80b303c408181b1080a034406a85a51bde029402c819d1e1e09e47868505026210dc1ce84ab08463bb406684bb10ca21dc09b853f1c1a13c40bd845b1e16122c25184352afd016607882f5233e101406a85a51bde398c7588eaf07d2108c59d857f2aaa38140bd80591a3109e617a8c011bde0354052919f08c20b1c19d82cb0a4e09e425c446181e203542d28531233e02947878def08b62bcc2be926088b713cc2788e0d1e1605ec24595b0880b169c06a43e98a9e37ba19fc74508b506666088d96804300846c581991ce90c9e1a2810a85e30a3467783bf2c39029e1cd80a685b711d492742459a82498c4d64149814a0962070c24506da019e1de856b052d00fe07084c503ea00fc03383e881c300fc2d6815109020894070800705b605241ae82f10d2605d45894149807e132c262831502921a4a16dc1f5007e16b40a896e90902089426581e305b60c9c09487070d26125404a95f50a710b6e1ae8693076a0dd423042c785b6104a156c3b7076a0cd4295419b9d2a3bd40cd8dce84e736a471541ed85da14da023c547008d06e607e829b0a46001c0dc83a9058a4ed40af817303da08a4271895f010a0ab20f6c27d05fa4bdc19f82c703da09cc13884df12be186c25a42fd867a09c469341b98536001c13e92e501fa00242918389001e41241e18275265220e441b8ddd1e0a2044881819f03720bf417b43eb88e21ec2131c1cf16e20faa017c02f080a129413180b684d354a4134433785960a4218bc55d299a0c5c16683ea862f1a3cb7094cd0702057c1f541e180961d5c2c5848d01320c5a0eac6810ecd003e19b800f1f22100c00481d514c9003e0078f672c463e446f18402812302440f0436986d20782295d6f703c1053e0a781e087af0f5c0f04139827207820a0c14103c1013e02781e0845b08b40f04445888a078200fc01f03c1105620a81e080a301440f043f98d6e0fe21eec3dd03c10b4e16981e083e307c40f041d183a2078205dc0bb03c1129e25381e0855b1adc15645279246078228fc9f503c105360a681e08a3748cc0f044c7898e078228bce3703c1145646181e0865b0cb40f045139ee60782288cf5903c114364e381e08a13385c0f04507907e0782281cf2b03c112ae25581e08a035c440f044fd9d6a078227dcd8903c113e676881e089ef39440f042a7854e078227ad1b703c1090e12181e085430a840f044ef9c420782276cda503c113ae6b581e089d3221c0f044e58d6e2252271c6b72981137e35b961289b738740f044838906078226cc8f703c11356b5181e0899f2bbc0f0403b8076078202ec05d03c11336b6681e0899322940f042f385e60782260d23d03c112e6b5481e089634a5c0f044adadfe07821fac3f503c112a627481e087e30fc40f044a1a9220782249c5cf03c1124687e81e0891b23ec0f0448ba82e078223fc6b72c9511f697781e088f717240f04479a97207821adc35b03c111de2e081e088e751ac0f0446faac207821bcc37903c111b693981e088d74a140f04469a4e20782232d29903c1116e91b81e088af18840f044558c560782227c62903c1110e31381e0887b18940f044378da60782215c6cf03c110a636681e0881f1b2c0f0440d8d9207821eac6c703c10e7636281e087271aa40f0433b8d4e0782197c6a503c10b2e34581e0855f1a1c0f0427d8d6e18ba128c6d703c1084626781e083eb13240f0416b89aa0782086c6df03c1041e36c81e081b71b840f0400fa25e0cbcb118583001e15fc1dc90a70422)))) (q (q (ReplayFast.packedGroup 6 0x2bcc029911524c102962748093094a05a4266803f014a214446f88dd0f5a21ac05397870582054c61f964e814f014c8388b2a814b00fc025830906da050427480930172432c86a90e721763e248f483cd019617a41ff409f88021bfc149408b8cae197c083406d800e054400295cf1cd2565ca6b854901b6140c219822d012631e424c94150621012663c809280630cec24c97010a19005e1d1911b0575002616f86eb05cd001e045806d053600c400b80090d3202941fc8007009209f41c48cd5062606f447688f1111a44d4886809f095e16c2045c06d053600c400b80090d321ddc05283f9000e012413e8389017233543d89353062623c489a809f011600b4201922e811701b401880a507f2005c024838919aa4d4c14d800704fa005c15f80090d321ddc036803101721ec4476888d221a12bc14d8007079e0c9c1a284e50262041407f808988ce024a036c29b00da0e5c04483890062005c3ad80a507f2001c66a827d08fe07bc0b482bf023e0f3c287832702510226004869901121ec4476888d221a12bc045409f8356042c1e482230376100a045c587014a16a2044c0172b3e00242be803106d901b600b80a500930e3c0534031802e0e6c052825b014d005e01f8009002e2a6c2be803105321c6412440318012005c01880399bc62a42018c009002e00c40d781ad0d3215f41f588e511da2234886842511e244d433c829b07420dc410383c303ae4fe2018c0090d322394476888d221a12bc478913511de1f9c8d1857d07d6024c14d8777078e0f241c4839b043e0d2401880c1257a069c0d289f10226054c01c82e1076a045402c8587074900e64e0860913b650740e7840a80631a6447288f1226a0a6c1e383c907360dc41d0867911da22340eb857d07d6443421288ef0fce3a349fc8861025e1f440d181a702ae022c05840178d320a6c33c8e5d0732559c04f845d071a08d441b88b70062446ca3d83c7078644341f78089035a06bc03640098072002400b830b05ea00fc1d8825d01a2024c05680fb05aa0122068c0d100730bdc08d814905ee0e6c33a812d0eca235c01c803f098500e617b839b0cea04b43b288d72456237c01c84590e3e00fc59d810d03ee4d940c98982825b0bdc0b1856d0259058e01c82f705360e6c54a8235007e2cec0ac86f9116620bc57e88050d1e58aa01cc2f70536046c0498149007e0bdc1cd867516760b5422081830eca2a54471891b0d8600e20a4c39f0291046e08d80a501f904b601f8b3a8237046c1cd80a5014d046e004835100120044b1c80a6821b235c91588df0736247c0fb910a81ef4ed466a81731f19034635882eb03c102e601f8412815f00fc1b640ad807e02e2049c0930779029e0dc802a8127029c0498ade814f112c0048a8920c2005a04bc0731e79024e1de80a7012e024c47488db1571024e04980ad1582029c88c813915a902b604b82270779029e2be8097807e2b22049cab9077a1a6438f80930e2a15fc560803f077a19d41cd831f2b762b1408d8a6881270ef438f80a681230e6c046839704a615ac154408d872e0d5a03bc02d04b2087c290808d02c6057ca2b92ed2d8a01dc0488097014a03441dc80ad012612a420781db015d0346016808d25da4fc4a2b821f04b2016c07b40ad805a0964056839b2c720fdc1a6921111da468c1cd877f06cd025e016808d25da4fc4a2b821f04b2016c6614091805a023497693f128ae087c12c805b06fa03da046c02d2a52087c12c818900b75314bb98097138900b6290821f04b233541ae800f005e016c016954f113e0804b8d8498805b087c290825919aa0d74007802f00b608ec046837f104a06fc0648091092e087c66a802f047602341bf852104b20d74007805b104a06fc0648091005a0342064c477093100b610f823b011a0dfc140852104b233541ae800f005e016c41281bf025a3cbc016828301920abc31640c9821a165c70f81db290201fc10284b907e6127c24c8d450c06032422f81e31a8d043608680db055e52020dfc21f19aa0d7401780a5198504b610f823b011a0dfc141852104b233541ae800f005e016c412815f009e1264048849701d621fc127824b1a6903ae0ec8f93055e2e92048c00f06ba0244068cf37049e34a2048c3bf1e71023610f852104b233541ae800f005e016c0b1871706f608c404881c5043e148466a835d005e08ec04680d101ee037621480ea81a3125c1a585b081230294824408da8e2126424f847507b1016e66a920d2c36061c0c4831b093230e4046805b043500be10f8cd506ba003c12c802f241a586c166933b02c2515413a809101a209d42908499187206fc14f40d1843e335412c920d059a142a048c2cd014a167c2d2804f07ce4f8c24c82c70482093c6ae402f843e3354007835d02c6057c0b8816f0d6a0244052859f0b4a169c2458137005e01fc005402f836203442478cbf025a00bc27693cf2999024610f8cd504b20d740b7800f02e2343401e821f02be058c0d8816101a2024475290691c76010c66282c300fe081406e85a306de167425f82c720d903766af906900c6417c62980c720a64fe4212841720de41646198c2707a20372161cd5f0216093c003429f800e092c7d942598012087a0f9c2cb090907ae0fa851483c7447c9318423083a42b20e4c2cb05b5065e2d7957b0b61) (q (ReplayFast.packedGroup 6 0xcec16880170032000c22784550952123c0298587088a024c035803b255216ac059804680d7026416880730512235c8818681003a0b44039806b271a5a942be823c80d70c7c50d4003800e08dc1689481058a1d6c19d800308a6014c2c381390aae139c035849b2bea25bc19f84c88007001c11b840f007e02643ad849305a625d41d780930006235416a811a8033001c162803f03ea0cec30484d908d613dc04982af01ee03fc2c38139046e006425140ff81fe046207bc007055e1364049803f03ea0b540a785b10356147c2d480030aee03dc08d414f800e0abc16281f50676053c2cc81f1094608dc00c8004829f001c0a78004802f0b4400b80fc823309ec152890d06d50066003842f0e960abc32b85250031005e003803f03ea0b4420780530272005ca3796e11866001c0ca80a903ea0cec2c3874b05e6149c25595f50a8e04642684017802e0074168807301260b54340831f042a2cba0a4c2d91c8d046e51f88d722064e348f689fd13ce0fec50340d1814e034415b81c12619043e007823881e35c9405d8311058a3e8a04cc099012601a61b6806d0afa052447491f100d10266003801700da00e41b681ef01321ccc0a08139069902660038337060608cc147839700da3e0cb5288ed11d220148d191f104ce0a5c26e8191032a02842be84d70ab5002601980350011005e00b83a6811b13ac04940178072087c0368039002e0e2c036911b06d9016e036803900b60db40f7808d061e225c474912528f20e9a046c57d00d9016e01c800f00da03c42be809901fe0aec046805b243a0ac44788dbb226a4e6a078c05506da052447491f1012601a6311829680ab01541818007066d015601c81ef00da157c1874039807201541b6405b800e01b434e813906a5015602d803900aa019c003806d0afa0524165829111d2449437c83a680ab001c0fa833b00b600e403382cb2dc251bc0ca8069048603c402a826881e3001c05482cb00da05a41f680f10592115c255810f10be0c1c1a4835907120c0c72088d081e3001c4ef9403174901a6003819501520b2c0fa96e102d21d6c1cf806908ee25d423e811b2a960c54aeb837880d30e7c15f806d0702054c0af857d02920a54474809323e211042b5855b069e1bbc37986851f01016e01c806d02d215f40a88157057e0e7c0a488e923e24e1c034815301e24d8c9da820b02c6016c101416385f6167c110414980da225c0a44069a70e01a40a980ee82af01b426e9391074d054614b8039803a05441cd911b1bc6058c01c82d102ae0f6a0cac0070915058e00e800702a20b441cd8de302ae446c0b1829914020cdc0494151800e02941cd815114ea1a0c091831f235a05745974151857a0e6c01c868302a25a74509828f046609520a8c00702a202920c1c13900a505ee23b809282bb04e446a41578736057201cc01d02ae0e7c1c4911b0071058e53287372d262a420aec6a10dda1a0c0ae88df11da1d8437296a482bb001c04982330d060a3c40291a31eea095c8e8877f0142175c28987cb087e1fc4320954c82af001c052839f02a32a6c7308c65165e23a409c826a8297001cad384171f5d052603691190efa4e341a68735081104c614c8092825b1cdc0e6411f8a960ff426e827a8237270413140b98afa02ba005c00b0171016e005805a822b002c163411380162712086c00b0559005600580148007002c001410b80161052028c00b00a1041e0058346820b002c25b40ff8016104a07dc00b265103e6005830081e3002c9c040ef8016483206ac00b12ed03460058a808177002c1dc40b180160ed2056c00b076d029e0058aaa814b002c59d409f80162c22042c00b1529012e0058aec80930c8c29540218daa05cc110401f81de43ea005c007003d001600280490096001c0108093088e105400584e880430124003833b0b42165c0108e6908b2365404284991cfe0994269408580fa05141bb4049800a397c00381f500920cec21d842d09de140c5db40498a92052c003801f000a01242238415013e13a2024c549028a052c00381f506760084002803f01260124042849919ba20f4231815d1d7d0216003801f000a002cb3b962d055e03e2024c185009206341ba80a48043397c2d185a50b32123c003832c800b397c00381f5000a16942cc832d091d001600381f51cd2397c00280ad0042165c04280a7214a127424f809525da02c404980ab04ee4272058c00703ea0cec01f84b1054e07cc26c84c106d213a417e871102f2368419585d9108d00860568859015a0084734800703ea0cec17a803f0162365422392cf24c20bcc8a688d5197602ea058c02101e2025400384e9012602ac03e40ad9cd20514ab981212b2a15240118433000e13a417c404989120122053c0f10b2e326a052ce5f0866097cb3b8ff1091e14440138da101a9002e2198549028a397c247825f000e07d4734833b000a027c0058e6f2cee3fc4ad885970a22009c28080b7279e0bf204fc00703ea001404f859709b60bcc8a684a909223f3a04fc007098206541b4406d800e007c17b400582a2001c2a4803f0866001403684e902f501b600281510a9210cc003803f09d20bba002c15100da152421980072b9e397c8d78169099a575c2cb803f29ae168402580050a76145ca80843f014a2bcc04f8309050e208413d409f813e) (ReplayFast.packedGroup 6 0x4c006802d0aba00c400b82d1001e0d740d9859f0156018a02cc0070026003401694cd003200c400b800301260d5428980590b3e05c4253811280b3001c049802d00260034a6683550a260b4400b831703b2003c1ae903301ca01dc0ba81b4809f003400b82d1001e0d7481f4035aa5206d2016c019001a00c400b82d1001e0d740019043207e00d4003903f208e10948218093059606540548179030205fc77b8e311e9e00cc09980cb097a21943ec805f27ee3f5482096910b2e142200cc007001a004c3ad801705a2003c1ae823b005a0064821903f02f600d622c8467006a3542016c007002608ec1c9800d002e0b44007835d00060e241c192dd299a1574016815f0e1608c427a828b009e3d840e18093041a0f442834035893205e40bf81b48033001c11d8383299a157481c903502be013c04984671a9e12647b084f480270034168800f06ba0062006c0bb05a2003c1ae800d002600d4834405582de072a01ac2d102c2006a009c00705a2003410f81610726000c009847907360152009c2d102c20242006c007072600c400b82d1001e0d740018035001a09d414080db09722e9464b859f007e165c0498499055e026410681851a0a0ecc04b831b11ba0c64804881508ce15c40048d591aaa004c68b400d800e000c168835d001e005c01880350726016c02383730eb600342cf817f08f2018c049400d8062005c168800f06ba000c712831b1046061403284ff0a52023c02c800d1eaa3b6470995551ea501666eb80591b2d01960038125024e0724b3f400d85a20d7400b800f1b0600c4411831b000601040c88eff1df63c0c7058e891dfa003401480e32aee081410981d31b8500364118efd0636382c64e81271df213fc08b800d0295016e6e78ef5016203bc0cd8191059a4cec7a64035800e0e4c07d80b1207240d41be80351b9e030402d817502e238bc7d68f4d2af6227c8ff8133206e13fc03a84f3151e39fa02dc007207208046a78fad08ce167c23c8092806b001c641839304ea032425c80891a9d00c6003801705a2003c1ae8003006200d402d882509fa03ec05d810b012612640168d4f03be40e202dc03500620b44007835d00b601948ce821a80cb003c1ae817d01760c6c01781fa80b7001c01a8031002e0b44007835d0006016c05880bb099e1d6c13f8275019213f406d84b90b4a00dc09b405b800e00d40188187030a011c3ad83730191011e16882ec806b00c400b82d1001e0d740018035007e107c05880bb0476011c6e98dd91bb6375c6cb84250a9e06740528d870afe377418d85a500b335ecaaa8dd4808f001c20f8047267603d41c2817f00b2067c82e906520d63574615842518620774ad44059800e3bfc6918efb1e06031c23384210bed011e19c819f033100d60038031002e0b44007835d000603ec05d825d008e05c40b780df1aea0ad402c803520ba41ac6ae8c2b084a30c40ee85f680b3001c686800305a2374c6ed8d071b0e35ec21280c708ce04ac16e84bd1b662194a67805f1b7100d606f81a1006a3a6a023c1e90b5500d60b880df1aea345c3e985f68063001c00b8003067600d400b82d1001e0d7401881952df2024a018c00700060b441ae800f002e00c4023817900b211dc10f8c8280b3001c19d801700065c04029c00700a5011e003833b0eb611dc0498047041a5c04029c49908e5011e003875b08ee057c19d803700ca53340b98d950b5500de00384770676128c29782af076500c6003833b002e000c01880358cb619ac33684f90bde07aa018c01705a2003c1ae8003000e00c401f8ef72086321c823904500b240fc0c98477022a0c6c2128f4f09fe38c42d29555208100c6003833b08f2129c281808b08de106404981eb07660324106401b8736026200bc00703e9005600381950152111c0fa833b07e200140d885b08007001c00a8093000600fc168836901321c844c3801c802b000c00a8721002e006c2b791150039006e1688003002a1a0401f801a802f001c00184ff002a1a0401f81f50676182400b85b1036206cc263827901f200c405288d50e420b441cd828526a2237c34e9267272a2ca2018c0030e26005200dc0a507360a7200ac007000601b40578579007e02640fa833b0c12005400b85b1036206cc0f884c7069a0f2c4ae9118802f000c27f8004802b000c03680af0af21cd41878037052d000e1688003002a01b400b8093003604b41ef803f06d601b413d800b006d006e003858705a2000c00a8017012600fc02d81f506760d740078889006a00c400d4035817201b200bc007007e016c16583d7001e00d41dd401580060b4400a809306ba003c00b8035800e111c08584450033087c1769032802f001c049800f06ba0b2ca378c3306d210dc00b80070126111c085819503ea40fc7f58fa9096600d4107886510ee00642cf93cb02e2016200cc00703ea111c085903f007e3d3c00c8597208201e464f813b0a7e15b44bd4019800e111c08581f506764b3c0e280c30b55005e0038093001e0d74223810b2085005600386810e42000c01f82d100a604e41cd828511ae440c00a80170ade0d7c052401781a2113418f8a7a802b005472092110efa15f45974003800e07d400184370456014c2c380170b6210ec2a38c35094a536c0944017800e10dc2c381b101cd000e003803f03ea))) (q (ReplayFast.packedGroup 6 0x322405f8425006604d49314019800e000c00480db09f200040078013021a003419a81c7192e13541c48375004a07944148185041202842bb8597011a0b4401f809900361c84197868111be237446b87ad102a48ac88180190e42000c18692bb123e05540d486ef0dee1df417280d50f81009600380030012036c000800f002613f42cf81ea8027001c00683350662000c1688013036600f401380470eb600ec0e897730ca600940754027800e036c2cf84f9070a062c08384b900a5004e0038003001a0b44009818d019e54a4a38803b0972040a009c007000613e4023875b06ea03240c2400f8012000416881cb001e0bb400382e9039600241398001001a0cd401d8375030a54a4013819107823bfa007c0070006003419a822f01b613f4168859f091e0bb401d800f0146101c276400f800e07aa004c001001a0b44004800f0366004c0be82ed00460a8c1118f9b001e0b44009838903560a3401f809924120cba009c001001e00240d981b1001a0b44015802d0396088c00991a90546167c0128029007e3354167918d02da087c6708f0704ea067c6f0402d97c60002015c00702d62dec128822320d2059401540279ae635f2011d3d319a9008605690728037026439086812586235c91591cd0033029411e937a801f001c00780030002002400682d10032008400d80230eb64ed47e79551005a3d547c58f851b5a086409e80411ed20cd436d84d508be009c06081f51ef900b6003800f0042000400182d10032006c011800d276a3f3caa8875b001200b46eb8dfd1bee36ac10c8de7066a1b6c26a8dbd08be01140138d09019637cc108842b081a199a013c007084e009a016c007000200340018041032202f477f8f271e223c8c10c813d084e0cd436d84d508be009e30f85c5046d008e176821f1bc23c1c0c88f5e803700fc00380010012003c00c80210036008c0cb842907aa009c09f80f305a20bb4b074027800203cc00680030242186c27f803f1b5e07e404d8c91173e33b46128cf9017a117c51a4023800e0b4412880fc8043001c2d582510b59006e00680010032001c07981f50b0e065c9d184291f9e124c02b84688033001c00780010032025400b80f3007e065c2d5816d0eb6037200cc0070002003c00c8275001a0b449da8cb705da0f740c4401981a6005ca9492ed0b565d5c0c2400f800e000400682d1028a001408e854502220a8400780d32a5207f2007c0070002001428e851909910026168965e8003001c00780090002003416888af27e206c4b428323062211a4010400f8012000400b82d1001e0bb410f8229279e41ca007c00701a60c441368229279e0034168875b05720f8406e83d28013001c0fa80070012000c06d8163000e000c06d8009001e5a142cf82fe801f001c00680010012000c27c800f01b602b40b380190b3e006c0db4019800e000c0048472801f001c02484f48013001c001801701b613f427c833b09d62e9404984990cae00242cb85a5006e01f2004c0070002005c168800f27e24bb400184eb0126036c01f80990e424b0c46e881506762e9415794bb093200341a480090752359a004c00700060b44176821f2eb63eec8428009200a3a9c8458d6120fe03b41098ee103ce010c0629262801f001c00082d1002e000c19d8ba5055e52ec27584992a1e4fc400c81ff181a02dc01180270126036c01f80990e424b0c4719135001a01842f0800f05da0b140748323042e00b404e89cb031e165c24f8ea31d3e44cc78d402d87120aaa007c077001d0066003801700060cec5d2865709d6126401f84f909fa036c00682d1276a02d4176821f0a6e003c2cf8036801f001c83b8d611e0e021c83f4001800e000c000814d000e07d4003800d001e006406980010006129c045850307ba07cc8ed809309aa0cf413a93cf015a0ccc07880b700fe081419d846f0226009c0ff8411041a01840388c0d1b3a04bc016817d124a31c4751402d800e000c4d6807b018e0912000c007001e003400b802d003210a41ea8553067a35dc1a08271000100b6003800f000613f427c802d067613ac5d28093005e126432b80310b3e00dc0308d15033a051a018c03f01321c8496188d7220602742bb858706c20072017c00f001a0b449da82ed043e04047538f0703560674ada402d800e000c27c84fd001e0034168833b007e13ac5d280930932195c01880350b3e05cc0b7802f006e33540169004806b001c0078095001a0b440f68cd500760ea40bb94cf208640441e082e88063001c00184eb001e126401f809505a25dcc0f6803106ea2642018c2d100ee3a1a016c007002e0b4469680eb090e09345024019904a056c19e400f801e0b4400c802185da087cb0e401985f606dc0b3801b1079003e003800f001a0b4401680190b3e058c01f802102de072ca6791a90cee11a4696402d800e06c4007859d06b60084110822300a90066003800f0032000c253802d02e62532016c00d05a2072c0b7841b28e6087a00cc2d10027001c0d881b3044601340419258801f001c001800f002616742cf80da8027001c001800f004208840b782e30b4e11ca007c2fb2d0a372416882f106ea0bb2006c2d1001a004c00c802d0aba013c02c803108b2003c1ae805b093202ac01a83ab0789016e007835d04020f14821807708ce353a018c05908b2) (q (ReplayFast.packedGroup 4 0x161c1fa4001872e00fc00380090006000426080928003000422c80e0801300fc00480010132004c2b78093000e0b44176800d066e1d6c001847709d606541b9823f04c246a406c821d01ae01744ba40138e421a0c894800f91ae440c00380a5063e47b40c18b2e8013001c04c800d0012335400780a52252235c881921114262cbc0ae95d4801f0074000856d0afa57545004009801e026400480010ada021439082b302b20eb2004d12911ae440c0068003002609740048bf70721004e89488d7228622042be95d513e1003e04c8a9b001358ec8944001800e07d40038009001e0004006832106520c9400182d101b613e428d93f1002e13ec01f8093002652541c3815325da00642bb801e8033001c001800d00020ca426a801a8027001c007800905a2000400184f9001a0c94194851b05da087c0094017800e003c00482d10002050c1b28225001a0c94194800309f2146c185952900de404485190991fc63efc21280cd09c2091c3fe400f80020b448ce80170012003c0108019001e05248214021800e000c27c800d05a2146ca6781cb05da008c4c84019800e000c004800f09f200340098047058a0e1c0b9899080275254010400f800e000c00480db09f200040068335192e003c009810d0032393c1b180990736401481c908b1c86) (ReplayFast.packedGroup 3 0x3f00060e6c009809305aa1a0400082990eca048c0074001800e000415e8169000a000c00980930e960b541cd80a5020a075446b9661013e029c084839f0101000600081ee800f000400680070006004c04982d500120144087400981624292001c09900d2000c0494005800a0db40038005014a050446a877d11d220449998af2800b001c002806d028202640018093023e002c97a88e923e2019c95d4005800e00240098093123e15dc00a801103ea00142d440158262004e00080128013000400480930027000c006c03903dd00261cd829904de012a001c0070596119423680150456)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39541 : (runProg 6 (evenMask 217) (s39541,get4 s39541 0) p39541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7646,(R u1 Z4 1)⟩,⟨Z968,(R (R (R Z5274 u60 60) u106 106) u124 124),Z968,Z968⟩,⟨Z1789,(R Z6260 u31 31),Z1789,Z1789⟩,⟨Z2661,(R Z7035 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3735,Z7756,(R u68 Z174 68)⟩,⟨Z1172,(R (R Z5507 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z1972 u110 110),Z6494,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2761 53),(R Z7201 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z450,Z4266,Z450,Z450⟩,⟨Z1336,(R Z5781 u106 106),Z1336,Z1336⟩,⟨Z2194,(R Z6710 u64 64),Z2194,Z2194⟩,⟨(R u121 Z2933 121),Z7350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4600,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1496,Z6030,Z1496,Z1496⟩,⟨(R u112 Z2428 112),Z6901,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3237 u31 31),Z7477,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R Z7672 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),Z5308,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z6330,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,Z7089,Z2693,Z2693⟩⟩,⟨⟨Z228,Z3787,(R (R Z7791 u31 31) u110 110),Z228⟩,⟨Z1218,Z5575,Z1218,Z1218⟩,⟨(R u103 Z2023 103),Z6550,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2821 53),Z7245,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4354,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1370,(R (R Z5811 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2226,(R Z6763 u64 64),Z2226,Z2226⟩,⟨(R u57 Z2953 57),(R Z7387 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4643,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1533,Z6090,Z1533,Z1533⟩,⟨(R u112 Z2497 112),Z6934,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7508 u110 110),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3629,(R Z7700 u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),(R Z6386 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),Z7132,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3832,(R Z7817 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z5677 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2059 103),Z6602,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2883 u64 64),(R Z7274 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4413,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1390,Z5855,Z1390,Z1390⟩,⟨(R (R Z2267 u48 48) u60 60),Z6818,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u121 Z3036 121),Z7428,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4706,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1623 32),Z6142,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6971,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,(R Z7553 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R Z7723 u110 110),(R u4 Z157 4)⟩,⟨(R Z1150 u31 31),(R (R Z5416 u60 60) u124 124),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1933,Z6454,Z1933,Z1933⟩,⟨(R u117 Z2744 117),Z7177,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3878,(R Z7844 u110 110),(R u68 Z379 68)⟩,⟨Z1310,Z5707,Z1310,Z1310⟩,⟨(R u57 Z2100 57),Z6656,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2910,(R Z7306 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z632 78),(R Z4556 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1444 u124 124),Z5962,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2342 u110 110),(R Z6844 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3180 u64 64),Z7450,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z922,(R (R Z4728 u60 60) u124 124),Z922,Z922⟩,⟨Z1726,(R Z6198 u31 31),Z1726,Z1726⟩,⟨Z2609,(R Z6997 u110 110),Z2609,Z2609⟩,⟨Z3424,(R Z7596 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z7650,(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z5281,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1797 103),(R Z6278 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,(R Z7052 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),Z3741,(R Z7763 u110 110),(R u1 Z182 1)⟩,⟨Z1179,(R (R Z5529 u60 60) u124 124),Z1179,Z1179⟩,⟨(R Z1976 u110 110),Z6502,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2781 117),Z7227,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z464,Z4296,Z464,Z464⟩,⟨Z1340,(R (R (R Z5787 u60 60) u106 106) u124 124),Z1340,Z1340⟩,⟨Z2207,(R Z6727 u110 110),Z2207,Z2207⟩,⟨(R u121 Z2937 121),(R Z7361 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4610 u60 60) u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1500,Z6046,Z1500,Z1500⟩,⟨(R u112 Z2433 112),Z6907,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3246,(R Z7483 u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7681 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z5312,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1848 68),Z6342,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2704,(R Z7109 u31 31),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z269 78),Z3797,(R (R Z7796 u31 31) u64 64),(R u78 Z269 78)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5584 u60 60) u124 124),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u103 Z2027 103),Z6562,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2836 117),Z7254,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z546,(R (R Z4360 u60 60) u124 124),Z546,Z546⟩,⟨Z1375,Z5823,Z1375,Z1375⟩,⟨Z2233,Z6782,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z7394 u64 64) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4676,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1590,Z6102,Z1590,Z1590⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6940,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3322,(R Z7513 u31 31),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R (R Z7704 u31 31) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1084 22),(R (R Z5387 u60 60) u124 124),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u117 Z1903 117),Z6402,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),(R Z7142 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3840,Z7825,(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R Z5684 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6618,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z2895,(R Z7283 u110 110),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z586 68),Z4419,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,(R (R Z5860 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6825 u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),Z7432,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u22 Z877 22),(R (R Z4710 u60 60) u124 124),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6154 u110 110),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2581,(R Z6978 u110 110),Z2581,Z2581⟩,⟨Z3373,(R Z7565 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R (R Z7729 u64 64) u110 110),(R u68 Z162 68)⟩,⟨(R Z1154 u31 31),Z5446,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1942,Z6466,Z1942,Z1942⟩,⟨(R u117 Z2749 117),Z7185,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R (R Z7850 u64 64) u110 110),(R u1 Z398 1)⟩,⟨Z1316,(R (R (R Z5758 u60 60) u106 106) u124 124),Z1316,Z1316⟩,⟨(R u121 Z2126 121),(R Z6670 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z7332,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z644,(R Z4576 u106 106),Z644,Z644⟩,⟨(R Z1469 u31 31),Z5978,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2347,(R Z6853 u31 31),Z2347,Z2347⟩,⟨Z3199,(R (R Z7457 u31 31) u110 110),Z3199,Z3199⟩⟩,⟨⟨Z941,(R (R Z5205 u60 60) u124 124),Z941,Z941⟩,⟨Z1736,Z6214,Z1736,Z1736⟩,⟨Z2619,(R Z7006 u31 31),Z2619,Z2619⟩,⟨Z3467,Z7633,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R (R Z7656 u31 31) u110 110),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z5288,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6301,Z1815,Z1815⟩,⟨Z2672,Z7070,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R Z7767 u64 64),(R u65 Z207 65)⟩,⟨(R u22 Z1186 22),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u103 Z2008 103),(R Z6520 u110 110),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2787 117),Z7235,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4304 u60 60) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1355,Z5795,Z1355,Z1355⟩,⟨Z2217,Z6740,Z2217,Z2217⟩,⟨(R u121 Z2941 121),(R (R Z7366 u31 31) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4618,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u22 Z1505 22),Z6062,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u103 Z2441 103),(R Z6916 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3258,(R Z7487 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,(R Z7687 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z5338,Z1023,Z1023⟩,⟨(R u68 Z1857 68),Z6358,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z7119 u31 31),Z2715,Z2715⟩⟩,⟨⟨(R Z304 u39 39),Z3806,(R Z7802 u64 64),(R Z304 u39 39)⟩,⟨(R u57 Z1239 57),(R Z5664 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2046,(R Z6574 u31 31),Z2046,Z2046⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7260 u31 31),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4374,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1379,Z5830,Z1379,Z1379⟩,⟨Z2237,Z6791,Z2237,Z2237⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z4684 u60 60) u124 124),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6114,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6945 u64 64),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3333,(R Z7518 u110 110),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3645,Z7709,(R u4 Z144 4)⟩,⟨(R u22 Z1093 22),Z5403,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6418,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),(R Z7162 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R Z7832 u64 64),(R u68 Z365 68)⟩,⟨Z1288,(R (R Z5695 u60 60) u124 124),Z1288,Z1288⟩,⟨(R u112 Z2071 112),Z6630,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2902,Z7290,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z592 68),Z4484,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R (R Z5866 u60 60) u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2304,(R Z6830 u31 31),Z2304,Z2304⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7438,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z905,Z4718,Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z6168 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,(R Z6983 u31 31),Z2598,Z2598⟩,⟨Z3382,Z7576,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3719,(R Z7736 u31 31),(R u68 Z166 68)⟩,⟨Z1161,(R (R Z5478 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1949,Z6476,Z1949,Z1949⟩,⟨Z2753,Z7191,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z3886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R Z5764 u106 106),Z1326,Z1326⟩,⟨Z2147,Z6682,Z2147,Z2147⟩,⟨(R u57 Z2922 57),Z7340,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4580 u60 60) u106 106) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1473 u31 31),Z5998,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2365,Z6871,Z2365,Z2365⟩,⟨(R Z3207 u110 110),Z7462,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z952,(R (R Z5232 u60 60) u124 124),Z952,Z952⟩,⟨(R Z1760 u106 106),(R Z6230 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R Z7021 u64 64),Z2635,Z2635⟩,⟨Z3491,Z7638,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,Z7661,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z5302,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),(R Z6314 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2689,Z7080,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z214 65),Z3780,(R (R Z7783 u31 31) u110 110),(R u65 Z214 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5557,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R u103 Z2014 103),Z6538,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2808 53),Z7241,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z523,Z4311,Z523,Z523⟩,⟨(R Z1364 u31 31),Z5806,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2222,(R Z6755 u31 31),Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7376 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4637 u60 60) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1513 32),Z6078,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 Z2487 112),(R Z6923 u31 31),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3263,Z7501,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3615,(R Z7693 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5360 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z6378,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R Z7124 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3827,(R Z7811 u64 64),Z334⟩,⟨(R u57 Z1250 57),(R (R (R Z5669 u60 60) u106 106) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z6590 u31 31),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨Z2865,Z7266,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4409 u60 60) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1386,(R (R Z5835 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2241,Z6798,Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z7424,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z833,(R (R Z4697 u60 60) u124 124),Z833,Z833⟩,⟨(R (R Z1604 u79 79) u96 96),Z6126,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6960,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3341,Z7525,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R Z7717 u64 64),(R u4 Z153 4)⟩,⟨(R u22 Z1101 22),Z5411,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1924,(R Z6434 u110 110),Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z7171 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3874,(R (R Z7839 u64 64) u110 110),(R u68 Z372 68)⟩,⟨Z1300,Z5703,Z1300,Z1300⟩,⟨Z2083,Z6642,Z2083,Z2083⟩,⟨Z2906,Z7296,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4504 u60 60) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1423,(R (R Z5870 u60 60) u124 124),Z1423,Z1423⟩,⟨Z2320,Z6834,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7442,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4724 u60 60) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1706,Z6182,Z1706,Z1706⟩,⟨Z2602,Z6989,Z2602,Z2602⟩,⟨Z3415,Z7586,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,Z7745,(R u68 Z170 68)⟩,⟨Z1165,(R (R Z5496 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1963,Z6482,Z1963,Z1963⟩,⟨(R u53 (R u22 Z2757 22) 53),Z7197,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1330,(R (R (R Z5776 u60 60) u106 106) u124 124),Z1330,Z1330⟩,⟨Z2157,(R Z6696 u110 110),Z2157,Z2157⟩,⟨(R u57 Z2929 57),Z7346,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4588 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1484,(R Z6014 u110 110),Z1484,Z1484⟩,⟨Z2413,(R Z6883 u64 64),Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z7472,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z961,Z5254,Z961,Z961⟩,⟨(R Z1764 u106 106),Z6246,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,(R Z7030 u64 64),Z2648,Z2648⟩,⟨Z3503,(R Z7642 u64 64),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7647,(R u1 Z6 1)⟩,⟨Z969,(R Z5275 u106 106),Z969,Z969⟩,⟨(R Z1790 u39 39),Z6262,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2662,(R Z7036 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z175,Z3737,(R Z7758 u64 64),Z175⟩,⟨Z1175,Z5508,Z1175,Z1175⟩,⟨Z1973,Z6496,Z1973,Z1973⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z7218 u31 31),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨Z456,Z4278,Z456,Z456⟩,⟨Z1337,(R (R (R Z5783 u60 60) u106 106) u124 124),Z1337,Z1337⟩,⟨Z2195,Z6716,Z2195,Z2195⟩,⟨(R u121 Z2934 121),Z7351,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4604,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1497,Z6034,Z1497,Z1497⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6902,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨Z3242,(R Z7478 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7674 u110 110),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z5309,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),(R Z6334 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,(R Z7091 u110 110),Z2695,Z2695⟩⟩,⟨⟨(R u22 Z244 22),Z3789,(R (R Z7792 u31 31) u110 110),(R u22 Z244 22)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5578 u60 60) u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u103 Z2024 103),(R Z6554 u110 110),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2833 117),Z7246,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z543,(R (R Z4357 u60 60) u124 124),Z543,Z543⟩,⟨Z1372,(R (R Z5814 u60 60) u124 124),Z1372,Z1372⟩,⟨Z2228,Z6768,Z2228,Z2228⟩,⟨(R u57 Z2954 57),(R Z7388 u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4644,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u78 Z1536 78),Z6094,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2498 112),Z6935,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3317,Z7509,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,(R (R Z7701 u31 31) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5380 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u53 Z1888 53),(R Z6388 u110 110),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),(R Z7133 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3833,Z7818,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5681,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2060 103),Z6606,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2885 u64 64),(R Z7279 u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4415,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1391,Z5856,Z1391,Z1391⟩,⟨(R (R Z2268 u48 48) u60 60),Z6819,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 Z3037 121),Z7429,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4707,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6144,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6972,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,(R Z7561 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,Z7724,(R u4 Z158 4)⟩,⟨(R Z1151 u31 31),Z5417,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1935,Z6456,Z1935,Z1935⟩,⟨(R u117 Z2745 117),(R Z7179 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3879,(R (R Z7845 u64 64) u110 110),Z387⟩,⟨Z1311,(R Z5753 u106 106),Z1311,Z1311⟩,⟨(R u121 Z2121 121),(R Z6658 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z7309,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),(R Z4558 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5966,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2344 u110 110),(R Z6847 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3181 u64 64),(R Z7452 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z935,Z4730,Z935,Z935⟩,⟨Z1729,Z6202,Z1729,Z1729⟩,⟨Z2610,Z6998,Z2610,Z2610⟩,⟨Z3427,(R (R Z7601 u31 31) u110 110),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3538,(R Z7651 u64 64),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z5282 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1802 103),Z6286,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2667,Z7057,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),Z3743,(R Z7764 u110 110),(R u1 Z186 1)⟩,⟨Z1181,Z5530,Z1181,Z1181⟩,⟨(R u103 Z2004 103),Z6510,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2782 117),Z7228,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4301 u60 60) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1341,(R Z5788 u106 106),Z1341,Z1341⟩,⟨Z2212,(R Z6730 u64 64),Z2212,Z2212⟩,⟨(R u121 Z2938 121),(R Z7362 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4612 u60 60) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1501 32),Z6050,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 (R u103 Z2435 103) 112),(R Z6908 u31 31),(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3247,(R Z7484 u110 110),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7682 u110 110),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R Z5324 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1851 68),(R Z6346 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2705,(R Z7114 u110 110),Z2705,Z2705⟩⟩,⟨⟨(R Z277 u86 86),Z3799,Z7797,(R Z277 u86 86)⟩,⟨(R Z1233 u96 96),(R (R Z5585 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2028 103),(R Z6566 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2843 117),(R Z7256 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4364,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1376,(R (R Z5825 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2234,Z6785,Z2234,Z2234⟩,⟨(R u121 Z2979 121),Z7395,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,(R (R Z4681 u60 60) u124 124),Z758,Z758⟩,⟨Z1592,Z6104,Z1592,Z1592⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6941,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3325,Z7514,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7706,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1087 22),(R (R Z5394 u60 60) u124 124),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u117 Z1905 117),Z6406,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z7149,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3841,(R Z7827 u110 110),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5685,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z6622,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2896,(R Z7286 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z587 68),(R Z4476 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1395 32),(R (R Z5861 u60 60) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7433 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u22 Z882 22),(R (R Z4711 u60 60) u124 124),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1659,Z6158,Z1659,Z1659⟩,⟨Z2582,Z6979,Z2582,Z2582⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,Z7730,(R u68 Z163 68)⟩,⟨Z1157,Z5449,Z1157,Z1157⟩,⟨Z1944,Z6470,Z1944,Z1944⟩,⟨(R u117 Z2750 117),Z7186,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3883,(R (R Z7851 u64 64) u110 110),(R u65 Z415 65)⟩,⟨Z1317,(R Z5759 u106 106),Z1317,Z1317⟩,⟨(R u121 Z2128 121),(R Z6674 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z7333,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,(R (R (R Z4577 u60 60) u106 106) u124 124),Z645,Z645⟩,⟨(R Z1470 u31 31),Z5982,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2353,(R (R Z6855 u31 31) u64 64),Z2353,Z2353⟩,⟨Z3202,(R Z7458 u31 31),Z3202,Z3202⟩⟩,⟨⟨Z942,Z5206,Z942,Z942⟩,⟨Z1738,(R Z6218 u110 110),Z1738,Z1738⟩,⟨Z2622,(R (R Z7008 u31 31) u64 64),Z2622,Z2622⟩,⟨Z3477,(R Z7634 u31 31),Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7657 u31 31),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R (R Z5289 u60 60) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6302,Z1818,Z1818⟩,⟨Z2673,Z7071,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R Z7768 u64 64),(R u65 Z208 65)⟩,⟨(R u32 Z1191 32),(R Z5549 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u103 Z2009 103),Z6526,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2805 u86 86),(R Z7237 u64 64),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z493,Z4308,Z493,Z493⟩,⟨Z1361,Z5802,Z1361,Z1361⟩,⟨Z2219,(R Z6744 u110 110),Z2219,Z2219⟩,⟨(R u121 Z2942 121),(R Z7367 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4619,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1507,(R Z6066 u31 31),Z1507,Z1507⟩,⟨(R u103 Z2444 103),Z6917,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3259,(R Z7488 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,(R Z7688 u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z5339,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u68 Z1859 68),Z6362,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2716 u124 124),Z7120,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u103 Z317 103),Z3809,Z7805,(R u103 Z317 103)⟩,⟨(R u57 Z1242 57),(R Z5666 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6578 u31 31),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u117 Z2847 117),(R (R Z7261 u31 31) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4382 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1381,(R (R Z5832 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2238,(R Z6792 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R Z7407 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4688,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R Z1601 u96 96),Z6118,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2507,Z6948,Z2507,Z2507⟩,⟨Z3335,(R Z7521 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3647,(R Z7711 u64 64),(R u4 Z145 4)⟩,⟨(R u22 Z1097 22),(R (R Z5405 u60 60) u124 124),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6422,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),(R Z7166 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3866,Z7835,(R u68 Z366 68)⟩,⟨Z1290,Z5698,Z1290,Z1290⟩,⟨Z2072,Z6634,Z2072,Z2072⟩,⟨Z2903,(R Z7291 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z599,(R (R Z4501 u60 60) u124 124),Z599,Z599⟩,⟨(R u32 Z1406 32),(R (R Z5867 u60 60) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2316,Z6831,Z2316,Z2316⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7439,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4721 u60 60) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u65 Z1692 65),Z6170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6986,Z2599,Z2599⟩,⟨Z3384,(R Z7577 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R (R Z7737 u31 31) u110 110),(R u68 Z167 68)⟩,⟨Z1162,Z5479,Z1162,Z1162⟩,⟨Z1954,(R Z6477 u110 110),Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z7192,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4200,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1327,(R (R (R Z5765 u60 60) u106 106) u124 124),Z1327,Z1327⟩,⟨Z2149,(R Z6686 u64 64),Z2149,Z2149⟩,⟨(R u57 Z2926 57),(R Z7342 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4584 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1475,Z6002,Z1475,Z1475⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6873 u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3208 u110 110),(R Z7464 u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z954,Z5233,Z954,Z954⟩,⟨Z1761,Z6234,Z1761,Z1761⟩,⟨Z2639,(R Z7023 u110 110),Z2639,Z2639⟩,⟨Z3493,(R Z7639 u110 110),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7663 u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R (R Z5304 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6318,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2690 u60 60),(R Z7081 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3782,(R Z7784 u31 31),(R u65 Z218 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R (R Z5563 u60 60) u124 124),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R u103 Z2016 103),Z6542,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2810 53),Z7242,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z529,Z4312,Z529,Z529⟩,⟨(R Z1366 u31 31),Z5807,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2223,Z6756,Z2223,Z2223⟩,⟨Z2946,(R Z7379 u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4638 u60 60) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6082,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u112 Z2488 112),(R Z6928 u110 110),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R u112 Z3293 112),Z7502,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3617,Z7694,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),Z5361,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z6380,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7127 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,(R Z7812 u110 110),(R u4 Z335 4)⟩,⟨(R u57 Z1251 57),(R Z5670 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6592 u31 31),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2878,(R Z7268 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4410 u60 60) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1387,(R (R Z5836 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2242,(R Z6802 u110 110),Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R Z7425 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4698 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1617 32),Z6130,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6961,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,(R Z7527 u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R Z7719 u110 110),(R u4 Z154 4)⟩,⟨(R u22 Z1102 22),(R (R Z5412 u60 60) u124 124),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1926,Z6442,Z1926,Z1926⟩,⟨(R u117 Z2741 117),(R Z7172 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3875,(R Z7841 u64 64),(R u68 Z373 68)⟩,⟨Z1302,Z5704,Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z6646,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2907,(R Z7298 u31 31),Z2907,Z2907⟩⟩,⟨⟨Z618,Z4508,Z618,Z618⟩,⟨(R Z1441 u96 96),(R (R Z5872 u60 60) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z6835 u110 110),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4725 u60 60) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1712,Z6186,Z1712,Z1712⟩,⟨Z2606,Z6990,Z2606,Z2606⟩,⟨Z3417,(R Z7587 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3730,(R Z7747 u64 64),(R u68 Z171 68)⟩,⟨Z1166,(R (R Z5500 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨(R u53 Z2758 53),(R Z7198 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1331,(R Z5777 u106 106),Z1331,Z1331⟩,⟨Z2159,(R (R Z6698 u64 64) u110 110),Z2159,Z2159⟩,⟨(R u121 Z2930 121),Z7347,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4591,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1485,Z6018,Z1485,Z1485⟩,⟨(R u15 Z2414 15),Z6890,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7473 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z964,(R (R Z5255 u60 60) u124 124),Z964,Z964⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨Z2649,(R Z7031 u110 110),Z2649,Z2649⟩,⟨Z3505,(R Z7643 u31 31),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R Z7648 u110 110),(R u1 Z11 1)⟩,⟨Z970,(R Z5276 u106 106),Z970,Z970⟩,⟨(R u103 Z1792 103),Z6270,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2663,(R Z7044 u31 31),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z176 1),Z3738,(R Z7759 u110 110),(R u1 Z176 1)⟩,⟨Z1177,(R Z5522 u106 106),Z1177,Z1177⟩,⟨(R Z1974 u110 110),(R Z6498 u31 31),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7220,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4284,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,(R Z5785 u106 106),Z1338,Z1338⟩,⟨Z2196,Z6719,Z2196,Z2196⟩,⟨(R u121 Z2935 121),(R Z7352 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4608,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1498,Z6038,Z1498,Z1498⟩,⟨(R u112 Z2430 112),Z6905,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3243,(R Z7479 u110 110),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R Z7677 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R Z5310 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1837 4),(R Z6336 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z7107,Z2698,Z2698⟩⟩,⟨⟨(R Z250 u14 14),Z3792,(R (R (R Z7793 u31 31) u64 64) u110 110),(R Z250 u14 14)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5581 u60 60) u124 124),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u103 Z2025 103),(R Z6556 u110 110),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2834 117),(R Z7247 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4358 u60 60) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1373,(R (R Z5815 u60 60) u124 124),Z1373,Z1373⟩,⟨Z2230,(R Z6775 u110 110),Z2230,Z2230⟩,⟨(R u57 Z2955 57),(R Z7392 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4646,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u78 Z1545 78),(R Z6098 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2499 112),Z6936,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,(R Z7702 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1079 22),(R Z5381 u106 106),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u53 Z1891 53),Z6394,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2727 53),(R Z7136 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3835,Z7821,(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),Z5682,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6610,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨Z2890,Z7280,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1392,(R (R Z5857 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u112 Z2273 112),Z6821,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3038 121),(R Z7430 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z859,Z4708,Z859,Z859⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6146,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2560,(R Z6973 u31 31),Z2560,Z2560⟩,⟨Z3359,(R Z7562 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R Z7727 u110 110),(R u68 Z160 68)⟩,⟨Z1152,(R (R Z5428 u60 60) u124 124),Z1152,Z1152⟩,⟨Z1937,(R Z6458 u31 31),Z1937,Z1937⟩,⟨(R u117 Z2747 117),Z7182,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3880,(R Z7847 u64 64),(R u1 Z389 1)⟩,⟨Z1313,(R Z5755 u106 106),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z6662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7322,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4560 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5970,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2345 u110 110),(R Z6848 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3182 u64 64),(R Z7455 u31 31),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z938,Z4731,Z938,Z938⟩,⟨Z1734,Z6206,Z1734,Z1734⟩,⟨Z2611,(R Z7000 u64 64),Z2611,Z2611⟩,⟨Z3462,(R Z7602 u31 31),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3539,(R Z7654 u31 31),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),Z5283,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1803 103),Z6294,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2669,(R Z7059 u31 31),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),Z3749,(R (R Z7765 u64 64) u110 110),(R u65 Z202 65)⟩,⟨Z1182,(R Z5542 u106 106),Z1182,Z1182⟩,⟨(R u103 Z2005 103),Z6514,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2784 117),(R Z7229 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4302 u60 60) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1343,(R (R Z5793 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2215,Z6737,Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R Z7364 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4614,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6054,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u103 Z2438 103),(R Z6913 u110 110),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3255,(R (R Z7485 u64 64) u110 110),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R (R Z7684 u64 64) u110 110),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R Z5330 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),Z6350,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u124 124),(R Z7117 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z281,Z3801,Z7798,Z281⟩,⟨(R (R Z1234 u86 86) u96 96),Z5586,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u103 Z2029 103),(R Z6568 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7257 u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4367,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1377,Z5828,Z1377,Z1377⟩,⟨Z2235,Z6787,Z2235,Z2235⟩,⟨(R u121 Z2981 121),(R Z7396 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4682 u60 60) u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1594,Z6110,Z1594,Z1594⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z6942 u110 110),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3642,Z7707,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u22 Z1088 22),Z5395,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u117 Z1907 117),Z6410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z7151 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3854,(R (R Z7829 u64 64) u110 110),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5686,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2067 112),(R Z6626 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2900,(R Z7287 u110 110),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z589 68),Z4478,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1399 32),Z5862,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2297,(R Z6828 u64 64),Z2297,Z2297⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7434,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R (R Z4712 u60 60) u124 124),Z888,Z888⟩,⟨(R u1 Z1663 1),Z6162,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2583,(R Z6981 u64 64),Z2583,Z2583⟩,⟨Z3376,Z7568,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,(R Z7731 u64 64),(R u68 Z164 68)⟩,⟨Z1158,(R (R Z5451 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1945,Z6472,Z1945,Z1945⟩,⟨(R u117 Z2751 117),(R Z7187 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3884,(R Z7852 u64 64),(R u65 Z418 65)⟩,⟨Z1319,(R Z5760 u106 106),Z1319,Z1319⟩,⟨(R Z2131 u106 106),(R Z6676 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R Z7334 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4578 u60 60) u106 106) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1471 u31 31),Z5986,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2354,Z6860,Z2354,Z2354⟩,⟨(R Z3205 u110 110),(R Z7459 u31 31),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z948,Z5207,Z948,Z948⟩,⟨Z1744,Z6222,Z1744,Z1744⟩,⟨Z2623,(R Z7015 u64 64),Z2623,Z2623⟩,⟨Z3488,Z7635,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7658 u31 31),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),Z5290,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6306,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2678,Z7076,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3776,(R Z7769 u31 31),(R u65 Z212 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z5550 u106 106),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u103 Z2010 103),(R Z6530 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2806,Z7238,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z512 15),Z4309,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1362 u31 31),(R (R Z5804 u60 60) u124 124),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2220,Z6745,Z2220,Z2220⟩,⟨(R u121 Z2943 121),(R (R Z7369 u31 31) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4620,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u22 Z1509 22),Z6070,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u112 Z2485 112),Z6920,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3260,Z7490,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,Z7691,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z5355,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u68 Z1860 68),Z6370,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2717 u124 124),Z7122,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u103 Z323 103),Z3823,(R Z7807 u64 64),(R u103 Z323 103)⟩,⟨(R u57 Z1244 57),(R Z5667 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6582 u31 31),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7262 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4386,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1384,Z5833,Z1384,Z1384⟩,⟨Z2239,Z6795,Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z7414 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z811,Z4690,Z811,Z811⟩,⟨(R (R Z1602 u79 79) u96 96),Z6122,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6955 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,(R Z7522 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3649,Z7713,(R u4 Z147 4)⟩,⟨(R u22 Z1098 22),Z5407,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u117 Z1914 117),Z6430,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R Z7167 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3868,(R Z7837 u110 110),(R u68 Z367 68)⟩,⟨Z1294,(R (R Z5699 u60 60) u124 124),Z1294,Z1294⟩,⟨(R u112 Z2073 112),Z6636,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2904,(R Z7292 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4502 u60 60) u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1418 u60 60),Z5868,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2318,Z6832,Z2318,Z2318⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7440 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4722 u60 60) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u65 Z1694 65),Z6174,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2600,Z6987,Z2600,Z2600⟩,⟨Z3412,(R Z7579 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R (R Z7740 u31 31) u64 64),(R u68 Z168 68)⟩,⟨Z1163,(R (R Z5485 u60 60) u124 124),Z1163,Z1163⟩,⟨Z1957,(R Z6478 u110 110),Z1957,Z1957⟩,⟨(R u53 Z2755 53),(R Z7193 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,(R Z5766 u106 106),Z1328,Z1328⟩,⟨Z2151,(R Z6690 u110 110),Z2151,Z2151⟩,⟨(R u57 Z2927 57),Z7343,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6878 u110 110),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨(R Z3209 u110 110),Z7466,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z956,Z5234,Z956,Z956⟩,⟨(R Z1762 u106 106),Z6238,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,(R Z7026 u64 64),Z2646,Z2646⟩,⟨Z3498,Z7640,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7664,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5305,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),Z6322,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2691 u60 60),Z7085,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z219 65),Z3783,(R (R Z7786 u31 31) u64 64),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z5564,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u103 Z2018 103),Z6546,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2817 53),Z7243,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z535,Z4316,Z535,Z535⟩,⟨(R Z1367 u31 31),(R (R Z5808 u60 60) u124 124),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2224,Z6758,Z2224,Z2224⟩,⟨(R u57 Z2951 57),(R Z7384 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z4639 u60 60) u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u22 Z1518 22),(R Z6086 u110 110),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u112 Z2489 112),Z6929,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u112 Z3298 112),(R Z7503 u31 31),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,(R Z7696 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z5362,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1865,Z6382,Z1865,Z1865⟩,⟨(R u53 Z2723 53),(R Z7128 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,(R (R Z7814 u64 64) u110 110),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R Z5671 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2056 u48 48),(R Z6594 u31 31),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2880 u64 64),Z7270,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4411 u60 60) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1388,Z5837,Z1388,Z1388⟩,⟨Z2246,Z6803,Z2246,Z2246⟩,⟨(R u57 Z3015 57),Z7426,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4700 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1618 32),Z6132,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6967 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,(R Z7530 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3677,Z7720,(R u4 Z155 4)⟩,⟨Z1129,Z5414,Z1129,Z1129⟩,⟨Z1928,(R Z6446 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z7173,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3876,(R Z7842 u64 64),(R u68 Z377 68)⟩,⟨Z1305,(R (R Z5705 u60 60) u124 124),Z1305,Z1305⟩,⟨(R u57 Z2089 57),(R Z6650 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z7303 u110 110),Z2908,Z2908⟩⟩,⟨⟨Z619,Z4510,Z619,Z619⟩,⟨(R (R Z1442 u96 96) u124 124),Z5954,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2334,Z6836,Z2334,Z2334⟩,⟨Z3158,(R Z7444 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z917,(R (R Z4726 u60 60) u124 124),Z917,Z917⟩,⟨Z1720,Z6190,Z1720,Z1720⟩,⟨Z2607,(R Z6991 u64 64),Z2607,Z2607⟩,⟨Z3420,(R Z7588 u31 31),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3732,(R Z7753 u64 64),(R u68 Z172 68)⟩,⟨Z1167,(R (R Z5503 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1969,(R Z6490 u64 64),Z1969,Z1969⟩,⟨(R u53 Z2759 53),Z7199,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,Z4251,Z436,Z436⟩,⟨Z1334,(R Z5778 u106 106),Z1334,Z1334⟩,⟨Z2161,(R (R Z6700 u64 64) u110 110),Z2161,Z2161⟩,⟨(R u121 Z2931 121),Z7348,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4592,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1487,Z6022,Z1487,Z1487⟩,⟨(R u15 Z2417 15),(R Z6897 u110 110),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7475 u110 110),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z966,(R Z5268 u106 106),Z966,Z966⟩,⟨(R Z1787 u39 39),Z6254,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,(R Z7032 u110 110),Z2659,Z2659⟩,⟨Z3506,Z7644,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7649,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z5279,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1796 103),Z6274,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2665,(R Z7049 u110 110),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z180 1),Z3739,(R Z7762 u64 64),(R u1 Z180 1)⟩,⟨Z1178,Z5524,Z1178,Z1178⟩,⟨(R Z1975 u110 110),(R Z6500 u31 31),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2780 117),Z7224,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4290,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1339,(R (R (R Z5786 u60 60) u106 106) u124 124),Z1339,Z1339⟩,⟨Z2198,Z6720,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R Z7358 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4609 u60 60) u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6906,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3244,(R Z7482 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7679,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R Z5311 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1838 4),Z6338,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,Z7108,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z263 78),Z3795,(R (R Z7795 u31 31) u64 64),(R u78 Z263 78)⟩,⟨(R Z1231 u86 86),Z5582,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u103 Z2026 103),Z6558,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7253 u110 110),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4359 u60 60) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1374,Z5816,Z1374,Z1374⟩,⟨Z2232,Z6781,Z2232,Z2232⟩,⟨(R u57 Z2956 57),(R Z7393 u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4674,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6100 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u112 Z2500 112),(R Z6937 u31 31),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3321,(R Z7511 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,(R Z7703 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1082 22),Z5382,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6398 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),(R (R Z7141 u31 31) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3837,(R Z7822 u64 64),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z5683,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2062 103),(R Z6614 u110 110),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2894,(R Z7282 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z583 68),Z4418,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1393,Z5859,Z1393,Z1393⟩,⟨(R u112 Z2275 112),Z6823,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3039 121),Z7431,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z864,(R (R Z4709 u60 60) u124 124),Z864,Z864⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6150,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2576,Z6976,Z2576,Z2576⟩,⟨Z3372,(R (R Z7563 u64 64) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,(R Z7728 u110 110),(R u68 Z161 68)⟩,⟨(R Z1153 u31 31),Z5429,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1939,Z6462,Z1939,Z1939⟩,⟨(R u117 Z2748 117),(R Z7184 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R Z7849 u110 110),(R u1 Z392 1)⟩,⟨Z1314,(R Z5757 u106 106),Z1314,Z1314⟩,⟨(R u121 Z2125 121),Z6666,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z7323 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4566 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R Z2346 u110 110),(R (R Z6852 u31 31) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3183,(R Z7456 u31 31),Z3183,Z3183⟩⟩,⟨⟨Z940,Z5199,Z940,Z940⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨Z2613,(R (R Z7005 u31 31) u110 110),Z2613,Z2613⟩,⟨Z3465,(R Z7608 u110 110),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3540,(R Z7655 u31 31),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),Z5287,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),Z6298,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2670,(R Z7067 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),Z3756,Z7766,(R u65 Z206 65)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5547 u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u103 Z2007 103),(R Z6518 u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2785 117),(R Z7234 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4303 u60 60) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z5794,Z1349,Z1349⟩,⟨Z2216,Z6738,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z7365 u31 31),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4616,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1504 32),Z6058,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2439,Z6914,Z2439,Z2439⟩,⟨Z3256,Z7486,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,(R Z7686 u64 64),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5337 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u68 Z1854 68),Z6354,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2714 u124 124),Z7118,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u15 Z289 15),Z3803,Z7801,(R u15 Z289 15)⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨Z2030,(R Z6570 u31 31),Z2030,Z2030⟩,⟨(R u117 Z2845 117),(R Z7259 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4368,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1378,(R (R Z5829 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2236,(R Z6789 u110 110),Z2236,Z2236⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7397 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z4683 u60 60) u124 124),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1597,Z6112,Z1597,Z1597⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6943,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3331,Z7516,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3644,(R Z7708 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1090 22),Z5396,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6414 u31 31),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),(R Z7159 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3856,(R Z7831 u64 64),(R u68 Z361 68)⟩,⟨Z1282,Z5694,Z1282,Z1282⟩,⟨(R u112 Z2070 112),(R Z6628 u64 64),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2901,(R (R Z7289 u64 64) u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z590 68),Z4480,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1400 32),(R (R Z5863 u60 60) u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2299,Z6829,Z2299,Z2299⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7435 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z899,Z4716,Z899,Z899⟩,⟨Z1680,(R Z6166 u64 64),Z1680,Z1680⟩,⟨Z2585,Z6982,Z2585,Z2585⟩,⟨Z3380,(R Z7569 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R Z7732 u64 64),(R u68 Z165 68)⟩,⟨Z1160,(R (R (R Z5470 u60 60) u106 106) u124 124),Z1160,Z1160⟩,⟨Z1948,Z6474,Z1948,Z1948⟩,⟨(R u117 Z2752 117),Z7190,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3885,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R Z5762 u106 106),Z1325,Z1325⟩,⟨Z2145,Z6678,Z2145,Z2145⟩,⟨(R u57 Z2921 57),(R Z7339 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4579 u60 60) u106 106) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,Z5990,Z1472,Z1472⟩,⟨Z2356,(R Z6862 u64 64),Z2356,Z2356⟩,⟨Z3206,(R (R Z7460 u31 31) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z950,(R (R Z5219 u60 60) u124 124),Z950,Z950⟩,⟨Z1750,Z6226,Z1750,Z1750⟩,⟨Z2634,(R Z7018 u110 110),Z2634,Z2634⟩,⟨Z3489,Z7637,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R (R Z7659 u31 31) u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R (R Z5300 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6310,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2679,(R Z7078 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z3778,(R Z7771 u31 31),(R u65 Z213 65)⟩,⟨(R u22 Z1195 22),(R (R Z5556 u60 60) u124 124),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u103 Z2012 103),(R Z6534 u31 31),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2807 53),(R Z7239 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨(R Z1363 u31 31),Z5805,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2221,Z6753,Z2221,Z2221⟩,⟨(R u121 Z2944 121),(R Z7373 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4636,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6074,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u112 Z2486 112),Z6921,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3261,Z7499,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3614,Z7692,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),Z5359,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z6374,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2718 u124 124),Z7123,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3826,Z7809,(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R Z5668 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u39 39),(R (R Z6588 u31 31) u110 110),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2859,(R (R Z7264 u31 31) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),Z4406,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1385,Z5834,Z1385,Z1385⟩,⟨Z2240,Z6796,Z2240,Z2240⟩,⟨(R u57 Z3012 57),Z7423,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4692,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6124,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3339,Z7523,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,Z7715,(R u4 Z152 4)⟩,⟨(R u22 Z1100 22),(R (R Z5409 u60 60) u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u117 Z1917 117),Z6432,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R (R Z7169 u64 64) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3873,(R Z7838 u110 110),(R u68 Z371 68)⟩,⟨Z1299,(R (R Z5702 u60 60) u124 124),Z1299,Z1299⟩,⟨(R u112 Z2076 112),(R Z6638 u110 110),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2905,Z7295,Z2905,Z2905⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4503 u60 60) u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1422,(R (R Z5869 u60 60) u124 124),Z1422,Z1422⟩,⟨Z2319,Z6833,Z2319,Z2319⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7441,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z914,(R (R Z4723 u60 60) u124 124),Z914,Z914⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2601,(R Z6988 u110 110),Z2601,Z2601⟩,⟨Z3413,Z7580,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R Z7744 u110 110),(R u68 Z169 68)⟩,⟨Z1164,Z5486,Z1164,Z1164⟩,⟨Z1962,Z6481,Z1962,Z1962⟩,⟨(R u53 Z2756 53),Z7196,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4242 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R Z5767 u106 106),Z1329,Z1329⟩,⟨Z2154,(R Z6694 u110 110),Z2154,Z2154⟩,⟨(R u57 Z2928 57),(R Z7344 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1481,Z6010,Z1481,Z1481⟩,⟨Z2401,(R (R Z6880 u64 64) u110 110),Z2401,Z2401⟩,⟨Z3211,(R Z7467 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z958,Z5250,Z958,Z958⟩,⟨(R Z1763 u106 106),Z6245,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,(R Z7027 u110 110),Z2647,Z2647⟩,⟨Z3501,Z7641,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7666 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R Z5307 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),Z6326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u60 60),(R Z7086 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z225,Z3784,(R Z7788 u31 31),Z225⟩,⟨Z1215,(R (R Z5574 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u103 Z2021 103),Z6548,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2819 53),(R Z7244 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4330 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1368,Z5809,Z1368,Z1368⟩,⟨Z2225,(R Z6760 u110 110),Z2225,Z2225⟩,⟨(R u57 Z2952 57),Z7385,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4640 u60 60) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u78 Z1532 78),(R Z6088 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 Z2490 112),(R Z6931 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u112 Z3304 112),Z7504,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,(R Z7699 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5376 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z7131,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,(R Z7816 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5675,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R (R Z6598 u31 31) u64 64),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R Z2881 u64 64),(R Z7271 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4412 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1389,(R (R Z5854 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2264 u48 48),(R Z6805 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3024 u60 60),Z7427,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1620 32),Z6138,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,(R (R Z7535 u31 31) u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3679,(R Z7722 u64 64),(R u4 Z156 4)⟩,⟨Z1135,(R (R Z5415 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1931,Z6450,Z1931,Z1931⟩,⟨(R u117 Z2743 117),Z7176,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3877,(R Z7843 u110 110),(R u68 Z378 68)⟩,⟨Z1309,(R (R Z5706 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u57 Z2095 57),Z6654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2909,Z7304,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z631 78),(R Z4554 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5958,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2336,(R Z6838 u64 64),Z2336,Z2336⟩,⟨(R Z3179 u64 64),(R Z7449 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z919,(R (R Z4727 u60 60) u124 124),Z919,Z919⟩,⟨Z1724,Z6194,Z1724,Z1724⟩,⟨Z2608,Z6995,Z2608,Z2608⟩,⟨Z3422,(R Z7593 u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R Z7755 u110 110),(R u68 Z173 68)⟩,⟨Z1169,(R (R Z5506 u60 60) u124 124),Z1169,Z1169⟩,⟨(R Z1971 u110 110),(R Z6492 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7200,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z440,Z4252,Z440,Z440⟩,⟨Z1335,(R (R (R Z5780 u60 60) u106 106) u124 124),Z1335,Z1335⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨(R u121 Z2932 121),(R Z7349 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4598,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1495,(R Z6026 u64 64),Z1495,Z1495⟩,⟨(R u15 Z2420 15),(R Z6900 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7476,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z967,(R Z5273 u106 106),Z967,Z967⟩,⟨(R Z1788 u39 39),(R Z6258 u31 31),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2660,(R (R Z7033 u64 64) u110 110),Z2660,Z2660⟩,⟨Z3527,Z7645,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39541 ok39541)
