import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 8191291220809935880252) (lf 90117)) (node (lf 86440483642843358226989070) (lf 9298113863140357341214) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 69823216705591) (lf 1022408384944848918) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 7674539167076483022862) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1006739467) (lf 3408215) (lf 1006739467) (lf 1006739467)) (node (lf 56628540137507) (lf 9371783757939645825076) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899528773) (lf 1022408385884373028) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 7674638249566820237332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10134659219) (lf 1134993976576671774) (lf 10134659219) (lf 10134659219)) (node (lf 12819243179) (lf 9298122896727891165262) (lf 12819243179) (lf 12819243179)) (node (lf 8781587041621250719886) (lf 972880880249536572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454063665) (lf 8191210135125922136086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738707987) (lf 1135023662652096519) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163571348) (lf 846753702403866636) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122609976533143) (lf 6051207673089068548108) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 7969840204539308245024) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3211569) (lf 8191345275000580702288) (lf 1597575)) (node (lf 122606218076303) (lf 9372080983420424912926) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819308721) (lf 1022439171270885398) (lf 12819308721) (lf 12819308721)) (node (lf 6376103969) (lf 7010555459613533536270) (lf 6376103969) (lf 6376103969))) (node (node (lf 1206988890263601156) (lf 3506533) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 7046766629) (lf 9298194940028278063156) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 1130525563267301412) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 6936669408524805292054) (lf 1958125) (lf 1958125))) (node (node (lf 10182981059645083369476) (lf 98965106638900) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1071961176328683662) (lf 9371927890719907987540) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5839151171) (lf 1044959920871243838) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 102815008776331) (lf 1135026961925505114) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813337) (lf 1022401787338113038) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374647448) (lf 6493974566855176880140) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326211) (lf 8117540257918819696672) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 10805829777) (lf 9297996777246626889772) (lf 10805829777) (lf 10805829777)) (node (lf 14161584323) (lf 1022425977399590938) (lf 14161584323) (lf 14161584323)) (node (lf 663585) (lf 8560181040999756775438) (lf 663585) (lf 663585))) (node (node (lf 10671480971) (lf 3408241) (lf 10671480971) (lf 10671480971)) (node (lf 3959791659) (lf 1135026961187029046) (lf 3959791659) (lf 3959791659)) (node (lf 15906611397) (lf 1022420481317765168) (lf 15906611397) (lf 15906611397)) (node (lf 8389533805) (lf 8117288050842128351254) (lf 8389533805) (lf 8389533805))) (node (node (lf 711652314142883974) (lf 113258757996598) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686381) (lf 9298239994716249522262) (lf 16174686381) (lf 16174686381)) (node (lf 51133264076821) (lf 1022435876628267088) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564533) (lf 7674728324857902694426) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832377997) (lf 1135039056419192944) (lf 14832377997) (lf 14832377997)) (node (lf 94905178124558541550600218) (lf 1022438071222370318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8560081960708442816524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162383) (lf 8191327236412815376420) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598033) (lf 3342661) (lf 598033) (lf 598033)) (node (lf 29140078338083) (lf 1144008871808630828) (lf 29140078338083) (lf 29140078338083)) (node (lf 47834058006599) (lf 1022420480244023328) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 6125039689778361270292) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731956877) (lf 3506557) (lf 9731956877) (lf 9731956877)) (node (lf 33538124849165) (lf 9371900854828492554298) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364581849158054887438) (lf 1022424879901212728) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 8191147084731138834454) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 1144016568389681157) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 9298240003512342544486) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 5903597691702104670220) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 7674593220167616217120) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165851) (lf 9371756724247253647390) (lf 52229017165851) (lf 52229017165851)) (node (lf 1423205656064065580) (lf 1022420479438716948) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6376087583) (lf 6493929531958414721038) (lf 6376087583) (lf 6376087583)) (node (lf 3293463) (lf 8191246178216592326704) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 8560172060188781084734) (lf 155659)) (node (lf 88521357615247) (lf 9371909846634584522782) (lf 88521357615247) (lf 88521357615247)) (node (lf 1432213954964668446) (lf 846759199962005526) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 122610245034143) (lf 6051252710184853962766) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 2885902347) (lf 3227993) (lf 2885902347) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 8855392017465150701620) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416069) (lf 1022420480512458788) (lf 5436416069) (lf 5436416069)) (node (lf 16175145129) (lf 7305757411287486660628) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403111059) (lf 810742499852582956) (lf 10403111059) (lf 10403111059)) (node (lf 12819243151) (lf 1135020364117344334) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 1022438074309378108) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 8191246163922941165590) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404369013426501148690) (lf 1144030862041055239) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 31339772796967) (lf 1022424876948422668) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917878962077846) (lf 7231799293808627335180) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204511707326) (lf 7969849211738563002400) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 122608365592727) (lf 8043591158634331406380) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685090977) (lf 1130491477735243802) (lf 12685090977) (lf 12685090977)) (node (lf 778321) (lf 8191147080333092323342) (lf 778321) (lf 778321))) (node (node (lf 11610988683) (lf 3424615) (lf 11610988683) (lf 11610988683)) (node (lf 11342766245) (lf 9372080995515052818484) (lf 11342766245) (lf 11342766245)) (node (lf 14698504387) (lf 1022420480646676518) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7674539171474529533974) (lf 1941675) (lf 1941675))) (node (node (lf 14295408787) (lf 954862086109429812) (lf 14295408787) (lf 14295408787)) (node (lf 1369121227708629008) (lf 9298194957620464107604) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14295916739) (lf 1022438074846249028) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 8191075029336124031002) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894363) (lf 126452897726564) (lf 12684894363) (lf 12684894363)) (node (lf 1405154423310975000) (lf 1022407284896333838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825608357357961290) (lf 7305631306099873546252) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 6936723459416915230756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 581639) (lf 3506491) (lf 581639) (lf 581639)) (node (lf 1319065) (lf 9298086849239174463532) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 1022438072027676698) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 5682272796012252938260) (lf 811075) (lf 811075))) (node (node (lf 7600770206283894702214) (lf 3424627) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11611234467) (lf 139646433263670) (lf 11611234467) (lf 11611234467)) (node (lf 990906280788394124) (lf 1022425978875985968) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 8389500973) (lf 6789140491931134230550) (lf 8389500973) (lf 8389500973))) (node (node (lf 963857191810515078) (lf 138547391594550) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466419) (lf 1135026961187111002) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1022439175163199568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800631) (lf 8560226083593100328986) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832607381) (lf 1144046255204073479) (lf 14832607381) (lf 14832607381)) (node (lf 102816351084699) (lf 1044959917650018318) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 7010609501709550452748) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293455) (lf 7305757421183091310630) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88255274378863047984037892) (lf 9372026947921477763116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1022424878290599968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059301) (lf 9298140900131284402234) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945543) (lf 1022439173552586808) (lf 122609573945543) (lf 122609573945543)) (node (lf 1974511) (lf 7674674279463350894614) (lf 1974511) (lf 1974511))) (node (node (lf 10805780629) (lf 1135020364721520718) (lf 10805780629) (lf 10805780629)) (node (lf 64325255864341) (lf 138001326563388) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 5534689831825006821388) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 7305703374689027883040) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121423) (lf 1144001175226859550) (lf 34636831121423) (lf 34636831121423)) (node (lf 16980091067) (lf 1022431474555158548) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 7231799294908138962958) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 8560280138883256778800) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 8117540274411494113342) (lf 548883)) (node (lf 122606352326807) (lf 9371927861033094037534) (lf 122606352326807) (lf 122606352326807)) (node (lf 2089151) (lf 1022424877619511318) (lf 2089151) (lf 2089151)) (node (lf 1144036915530088654) (lf 7010483402019495477262) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10403045515) (lf 3473755) (lf 10403045515) (lf 10403045515)) (node (lf 1035920284480454790) (lf 9298122882434240004148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047094345) (lf 1130507971080994852) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 8191210134026410508308) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 954857688062918700) (lf 14161240211) (lf 14161240211)) (node (lf 12819193999) (lf 9372026966613175435342) (lf 12819193999) (lf 12819193999)) (node (lf 14027448465) (lf 1044938474623098940) (lf 14027448465) (lf 14027448465)) (node (lf 1085498367919587504) (lf 8191345243114743496726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550660251) (lf 1135024762902249558) (lf 12550660251) (lf 12550660251)) (node (lf 31339772698647) (lf 1022438071088152588) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 8559964867118130970636) (lf 5973401625) (lf 5973401625)) (node (lf 1040509) (lf 7305793446681575456800) (lf 1040509) (lf 1040509)))) (node (node (node (lf 106501) (lf 3424567) (lf 106501) (lf 106501)) (node (lf 8191210140627843104918) (lf 9371756731943835041836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466222612656) (lf 1130500273828397082) (lf 104466222612656) (lf 104466222612656)) (node (lf 761945) (lf 8191183109130111352846) (lf 761945) (lf 761945))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 11879653541) (lf 1135020364117164086) (lf 11879653541) (lf 11879653541)) (node (lf 14027415693) (lf 1022431475763118118) (lf 14027415693) (lf 14027415693)) (node (lf 1958059) (lf 6051252714582900473878) (lf 1958059) (lf 1958059))) (node (node (lf 7822230218758660702340) (lf 98965107015732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 9372081013107238862932) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 7674638252865355120666) (lf 1859795) (lf 1859795))) (node (node (lf 14832328853) (lf 138547525812324) (lf 14832328853) (lf 14832328853)) (node (lf 12416622745) (lf 1022418280012775438) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 8191093036038052151308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 7010609514903689986084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1630343) (lf 3309887) (lf 1630343) (lf 1630343)) (node (lf 87650737709102135901454371) (lf 9298113870836938735660) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11953868501719538221060) (lf 1044959918455324698) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859747) (lf 6789077440436839301140) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3449251) (lf 3288473615) (lf 3288473615)) (node (lf 1532075) (lf 1144046255204073526) (lf 1532075) (lf 1532075)) (node (lf 1062970472298741900) (lf 1022438073504071728) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2072813) (lf 8191102048734865047574) (lf 2072813) (lf 2072813))) (node (node (lf 3825410071) (lf 139647037456438) (lf 3825410071) (lf 3825410071)) (node (lf 3959873587) (lf 9298239996915272777818) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 1022439175700070488) (lf 121510599237829) (lf 121510599237829)) (node (lf 15638143161) (lf 6493992592248802672672) (lf 15638143161) (lf 15638143161))) (node (node (lf 990895282853200020) (lf 1144052852877934716) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224218816401005428890) (lf 1130491477332590612) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810651) (lf 5534689832924518449166) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 8560289140584953397286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3440975) (lf 1384583) (lf 1384583)) (node (lf 99517413531813) (lf 1135006070465806388) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 1022431475360464928) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 7010501419716539875348) (lf 1908841) (lf 1908841))) (node (node (lf 14027071633) (lf 3539327) (lf 14027071633) (lf 14027071633)) (node (lf 130304812884133) (lf 1144016568390025274) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945487) (lf 882808887701962812) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 7231970436092025864214) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 1144027563506122759) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025196665124454420) (lf 1130485979237498892) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 6124985642184786214924) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566557) (lf 8560081971703559094304) (lf 8389566557) (lf 8389566557))) (node (node (lf 34636696870935) (lf 7896134291938117009438) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548469) (lf 1022439171136667668) (lf 1548469) (lf 1548469)) (node (lf 69825364451415) (lf 8191029986742780477454) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490079) (lf 8560136028093227171896) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 8117540278809540624454) (lf 1335429)) (node (lf 87421577519247) (lf 9298194927933650157598) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 972859989528608790) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915261587614) (lf 8117288046444081840142) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825541159) (lf 9371927873127721943092) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 1130517866685792292) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 8560289130689348747284) (lf 811083) (lf 811083))) (node (node (lf 46732801155093) (lf 1135001673158066220) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176731369638) (lf 9298122900026426048596) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 1130517868430622782) (lf 1728595) (lf 1728595)) (node (lf 1085497268139327664) (lf 6493974574551758274586) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550627467) (lf 1080983766396960858) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 1044959917515800588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 8191048000041778364428) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 7969930276531855818784) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3211577) (lf 1155205) (lf 1155205)) (node (lf 2214846489) (lf 7822257251347178405932) (lf 2214846489) (lf 2214846489)) (node (lf 103366442483872) (lf 1022421579353014298) (lf 103366442483872) (lf 103366442483872)) (node (lf 761889) (lf 8191201123528620867598) (lf 761889) (lf 761889))) (node (node (lf 9961593097067841052678) (lf 3457387) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 15637815465) (lf 1144030862041055286) (lf 15637815465) (lf 15637815465)) (node (lf 14027366541) (lf 1130525563401519142) (lf 14027366541) (lf 14027366541)) (node (lf 2056363) (lf 7010483406417541988374) (lf 2056363) (lf 2056363))) (node (node (lf 84023517438318590189256710) (lf 1144013269854748677) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1974449) (lf 1035945568885309526) (lf 1974449) (lf 1974449)) (node (lf 51132995625029) (lf 1022439174492110918) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 6936804518712649908250) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805747853) (lf 1135033558995271782) (lf 10805747853) (lf 10805747853)) (node (lf 34638710399003) (lf 1022425976594284558) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 7231916387398939181068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8191210142822503530532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204805) (lf 3195205) (lf 204805) (lf 204805)) (node (lf 11476983971) (lf 9298140892434703007788) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565910847266820) (lf 1130500274231050272) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 107598678076771388835266596) (lf 5903651739295679725588) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 9371873833230728282170) (lf 1417261) (lf 1417261)) (node (lf 52232238784527) (lf 846777891659677752) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 7231916392896497319958) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 102263641899066) (lf 5972893717) (lf 5972893717)) (node (lf 12148170899) (lf 1144040757645852772) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217476) (lf 1130525567025397852) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 15571026104) (lf 8191093047033168429088) (lf 15571026104) (lf 15571026104))) (node (node (lf 1302559) (lf 9297933719155262193694) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1130500273425743892) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 6936642382528994508814) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1384593) (lf 3244369) (lf 1384593) (lf 1384593)) (node (lf 810742502000967812) (lf 8043618184630142189620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583311200390) (lf 1130524463487221792) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454227529) (lf 6936723450620822208532) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675923) (lf 86870479110174) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 9372026955618059157562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1022425979681292348) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210993) (lf 8117414151631694954518) (lf 7584210993) (lf 7584210993))) (node (node (lf 50029859659795) (lf 116557293060180) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996995733) (lf 1022407284762116108) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 7231790286609372577804) (lf 122610110881991) (lf 122610110881991)) (node (lf 139105000063196) (lf 8191183119025716002848) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 34636696838159) (lf 9371873817837565493278) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 1022401787874983958) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 6936669404126758780942) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244321) (lf 8117423179721670639676) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 8117540273311982485564) (lf 286725)) (node (lf 86441664369572614550798358) (lf 9371900839435329765406) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823216705567) (lf 1022413882503069718) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612375) (lf 8117261024846317568014) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812045835) (lf 3424599) (lf 1812045835) (lf 1812045835)) (node (lf 10846928731713944436742) (lf 9298086853637220974644) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436416071) (lf 1022413883442593828) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960214593576) (lf 8191147083631627206676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403094675) (lf 1144001175697211422) (lf 10403094675) (lf 10403094675)) (node (lf 11879669903) (lf 9371909873022863589454) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297806) (lf 1022435875286089788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7583965233) (lf 8560145016600784257046) (lf 7583965233) (lf 7583965233))) (node (node (lf 50031738707979) (lf 1135023663390621780) (lf 50031738707979) (lf 50031738707979)) (node (lf 828761849185206420) (lf 1022420478901846028) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 999917878962176198) (lf 6493929530858903093260) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8523604031) (lf 8117414157129253093408) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1204363) (lf 3244337) (lf 8560280156475442823248) (lf 1204363)) (node (lf 122608365592731) (lf 810742494550982700) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819308705) (lf 1130525562327777302) (lf 12819308705) (lf 12819308705)) (node (lf 6376071249) (lf 7231916388498450808846) (lf 6376071249) (lf 6376071249))) (node (node (lf 1206988890464952324) (lf 3539301) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3825606697) (lf 9371981916323250487348) (lf 3825606697) (lf 3825606697)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 7010456384819777716246) (lf 1941731) (lf 1941731))) (node (node (lf 10182981059645284720644) (lf 837768495663366196) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1450033) (lf 1080980466318475348) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1022425980218163268) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091))) (node (node (lf 8043618172539877081226) (lf 1144034161046044762) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511025036863824265240) (lf 1130488178395004942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 6789122472035066576908) (lf 1794139) (lf 1794139)) (node (lf 3416479) (lf 8191327234213792120864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3391803) (lf 122887) (lf 122887)) (node (lf 1319071) (lf 9371783753541599313964) (lf 1319071) (lf 1319071)) (node (lf 13624729795) (lf 1130512368456482842) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 8191345238716696985614) (lf 1859683) (lf 1859683))) (node (node (lf 113810124955787) (lf 3482023) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959775267) (lf 1144034160575987766) (lf 3959775267) (lf 3959775267)) (node (lf 14832672909) (lf 1022421580829409328) (lf 14832672909) (lf 14832672909)) (node (lf 7584194605) (lf 8191075027137100775446) (lf 7584194605) (lf 7584194605))) (node (node (lf 7895918115861830975622) (lf 116557158711350) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 9372026971011221946454) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1130522267685158992) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852433461) (lf 7674737332057157451802) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832607393) (lf 1135039055815114759) (lf 14832607393) (lf 14832607393)) (node (lf 94905178115550791936065562) (lf 1130524462279262222) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 6936804511016068513804) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 8560289139485441769508) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335897) (lf 3162439) (lf 335897) (lf 335897)) (node (lf 55528357404707) (lf 9298194935630231552044) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687899719) (lf 1130506871300915232) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 6493974571253223391252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715087) (lf 3539325) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238059478307651620) (lf 8043744288718243676218) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 1022431476971077688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 8560081966206000955414) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 1144016568860000314) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286629) (lf 9372026979807314968678) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 6493893502061884063756) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007707) (lf 6789194540624220913696) (lf 1007707) (lf 1007707))) (node (node (lf 18144022421519) (lf 837756396002263070) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685107381) (lf 1130506870495608852) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 6789077437138304417806) (lf 6376054863) (lf 6376054863)) (node (lf 3326231) (lf 8560181059691454447664) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 8560181067388035842110) (lf 286731)) (node (lf 122606352326811) (lf 981871586896986142) (lf 122606352326811) (lf 122606352326811)) (node (lf 1564859) (lf 1022420479572934678) (lf 1564859) (lf 1564859)) (node (lf 140202699579599) (lf 6493974567954688507918) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9597722763) (lf 3359067) (lf 9597722763) (lf 9597722763)) (node (lf 11342766243) (lf 9298113875234985246772) (lf 11342766243) (lf 11342766243)) (node (lf 5973286981) (lf 846766898154012708) (lf 5973286981) (lf 5973286981)) (node (lf 131957033582760) (lf 8191201126827155750932) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 12013723795) (lf 810742494416699399) (lf 12013723795) (lf 12013723795)) (node (lf 16040583345) (lf 9298194954321929224270) (lf 16040583345) (lf 16040583345)) (node (lf 7583965263) (lf 999902478013808700) (lf 7583965263) (lf 7583965263)) (node (lf 132507057660081) (lf 8117504223624242528278) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404369013426501148682) (lf 1144030862645379156) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638441930791) (lf 1022425976460066828) (lf 34638441930791) (lf 34638441930791)) (node (lf 999917328870719638) (lf 7305586270103599759372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204511576254) (lf 8117423164328507850784) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 122608365592719) (lf 810742497637990444) (lf 122608365592719) (lf 122608365592719)) (node (lf 12685025441) (lf 1022407285701640218) (lf 12685025441) (lf 12685025441)) (node (lf 6376005665) (lf 8560081961807954444302) (lf 6376005665) (lf 6376005665))) (node (node (lf 11611021453) (lf 3457383) (lf 11611021453) (lf 11611021453)) (node (lf 11879653543) (lf 1080966172666970166) (lf 11879653543) (lf 11879653543)) (node (lf 14698504331) (lf 1022421580158320678) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 8117261029244364079126) (lf 1958115) (lf 1958115))) (node (node (lf 12147957909) (lf 963869285364187188) (lf 12147957909) (lf 12147957909)) (node (lf 1369155862660448272) (lf 9371981933915436531796) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14295916691) (lf 1022439174357893188) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 8560009910810986151962) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 131950321729636) (lf 14832378011) (lf 14832378011)) (node (lf 12416622761) (lf 1022408384407977998) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 7674566187574735667212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1171591) (lf 3522875) (lf 1171591) (lf 1171591)) (node (lf 1319057) (lf 9371873825534146887724) (lf 1319057) (lf 1319057)) (node (lf 46734143692867) (lf 1130524463084568602) (lf 46734143692867) (lf 46734143692867)) (node (lf 811043) (lf 5903633724897170210836) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 12550774955) (lf 1135033558256894006) (lf 12550774955) (lf 12550774955)) (node (lf 1062963874826322060) (lf 1130512369932877872) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980517101) (lf 6936714444521079078934) (lf 16980517101) (lf 16980517101))) (node (node (lf 1253401) (lf 138546787041287) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 1144034160576069722) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1130525566220091472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986798679) (lf 8191345245313766752282) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607373) (lf 1144046255808168048) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150620029098) (lf 1022399588717477908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 8191201122429109239820) (lf 8389369941) (lf 8389369941)) (node (lf 3326223) (lf 8191201136722760400934) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 9372080991117006307372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 1130511269347491872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071984270166999238) (lf 8191075026037589147668) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11879456909) (lf 3441023) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 9371927876426256826426) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405666967751) (lf 1130525564609478712) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8117396137233185439766) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416393365) (lf 1135020364855738446) (lf 12416393365) (lf 12416393365)) (node (lf 33538661720085) (lf 1022395190134030348) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 5682263784414951669772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056411) (lf 7674638256163890004000) (lf 2056411) (lf 2056411))) (node (node (lf 52229017165839) (lf 8855274911780210950174) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 1130517865612050452) (lf 103916399665325) (lf 103916399665325)) (node (lf 6375989279) (lf 7305586271203111387150) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 8560289146082511536176) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 8191327250706466537534) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 1035914782559731742) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325151) (lf 1022425977131155478) (lf 17114325151) (lf 17114325151)) (node (lf 1004422578034032798) (lf 7231844330904412749838) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 11476787339) (lf 3490139) (lf 11476787339) (lf 11476787339)) (node (lf 1384489) (lf 9371909858729212428340) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1022424878559035428) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 8560172037099036901396) (lf 909411) (lf 909411))) (node (node (lf 7748434236364146507923) (lf 963864887317676076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819161231) (lf 9372081009808703979598) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595473) (lf 1044959920737026108) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 8560289131788860375062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698143899) (lf 1144031962022789206) (lf 14698143899) (lf 14698143899)) (node (lf 65424767508519) (lf 1130524462145044492) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 6493947545257412608012) (lf 5973385289) (lf 5973385289)) (node (lf 1040497) (lf 8560172043696106668064) (lf 1040497) (lf 1040497)))) (node (node (node (lf 172037) (lf 3473719) (lf 172037) (lf 172037)) (node (lf 8191210140627843104910) (lf 837764092583657516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 104466222612640) (lf 1022418280818081818) (lf 104466222612640) (lf 104466222612640)) (node (lf 6241853473) (lf 7010609502809062080526) (lf 6241853473) (lf 6241853473))) (node (node (lf 9961376916589078724614) (lf 3309929) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12416524453) (lf 1144027563506122806) (lf 12416524453) (lf 12416524453)) (node (lf 13624713357) (lf 1022435873809694758) (lf 13624713357) (lf 13624713357)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8855419057754612645974) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1022431477910601798) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 8117360110635189665818) (lf 1859763) (lf 1859763))) (node (node (lf 12684845197) (lf 139646903238756) (lf 12684845197) (lf 12684845197)) (node (lf 1515689) (lf 846754801915494414) (lf 1515689) (lf 1515689)) (node (lf 122610379350171) (lf 6936723446222775697420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 8191201135623248773156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139271) (lf 3350935) (lf 139271) (lf 139271)) (node (lf 11208532131) (lf 9371900847131911159852) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 1022407286104293408) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 6936651393026784149524) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 1400971) (lf 1144052852273938486) (lf 1400971) (lf 1400971)) (node (lf 1695823) (lf 1022439173015715888) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 6789194535126662774806) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 954865384510095418) (lf 5972893719) (lf 5972893719)) (node (lf 3959840803) (lf 9372026973210245202010) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237781) (lf 1130525566756962392) (lf 121510599237781) (lf 121510599237781)) (node (lf 1900760) (lf 6789140497428692369440) (lf 1900760) (lf 1900760))) (node (node (lf 990895282853200012) (lf 6641602572536254922782) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227823600260169882) (lf 1022407285298987028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810645) (lf 5682263785514463297550) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 6936804530807277813808) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3457359) (lf 1187973) (lf 1187973)) (node (lf 6641602578041397330052) (lf 1144013269854765108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 1130517866417356832) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243941) (lf 7231862348601457147924) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027202705) (lf 774706006386376734) (lf 14027202705) (lf 14027202705)) (node (lf 6936768500368374268044) (lf 9298194943326812946490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 1022424880169648188) (lf 131405666967695) (lf 131405666967695)) (node (lf 2089199) (lf 7305757412386998288406) (lf 2089199) (lf 2089199))) (node (node (lf 14564139161) (lf 1144027564110495822) (lf 14564139161) (lf 14564139161)) (node (lf 101716973740197) (lf 1022401787203895308) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 6493920523659648335884) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566525) (lf 6936804522011184791584) (lf 8389566525) (lf 8389566525))) (node (node (lf 52228882915351) (lf 8043708244528061857822) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 1130525562193559572) (lf 16980091061) (lf 16980091061)) (node (lf 52232909938719) (lf 8559964868217642598414) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522847) (lf 8191210153817619808312) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 8191327255104513048646) (lf 1138823)) (node (lf 105014032031895) (lf 9371981904228622581790) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819341497) (lf 1022435872735952918) (lf 12819341497) (lf 12819341497)) (node (lf 6376104025) (lf 8191075022739054264334) (lf 6376104025) (lf 6376104025))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 1035926877187637300) (lf 7046766631) (lf 7046766631)) (node (lf 1695947) (lf 1022435873675477028) (lf 1695947) (lf 1695947)) (node (lf 811051) (lf 5903651740395191353366) (lf 811051) (lf 811051))) (node (node (lf 10182836929063844724740) (lf 1144008872278605868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071953479747289230) (lf 9371909876321398472788) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5839167571) (lf 1022438074443595838) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 6789122479731647971354) (lf 958547) (lf 958547))) (node (node (lf 14698111115) (lf 1135026961187028997) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730988573316399126) (lf 1022398488803180558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 8559982881516640485388) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227907) (lf 8117504229121800667168) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3227961) (lf 1220741) (lf 1220741)) (node (lf 2214846481) (lf 8043618180232095678508) (lf 2214846481) (lf 2214846481)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (node (lf 729169) (lf 8117423154432903200782) (lf 729169) (lf 729169))) (node (node (lf 10671497359) (lf 3506539) (lf 10671497359) (lf 10671497359)) (node (lf 15637881001) (lf 1035945568885194806) (lf 15637881001) (lf 15637881001)) (node (lf 15906611409) (lf 1044959919260631078) (lf 15906611409) (lf 15906611409)) (node (lf 1663147) (lf 7231844335302459260950) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16174686353) (lf 1135024762163855446) (lf 16174686353) (lf 16174686353)) (node (lf 51132995624981) (lf 1130525565549002822) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566549) (lf 8191183115727181119514) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894357) (lf 1144040758115811430) (lf 12684894357) (lf 12684894357)) (node (lf 33539064487963) (lf 1022431474152505358) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 7305703363693911605260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8117504231320823922724) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598021) (lf 3227973) (lf 598021) (lf 598021)) (node (lf 12013854883) (lf 9371927868729675431980) (lf 12013854883) (lf 12013854883)) (node (lf 14295802051) (lf 1022418281220735008) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 6936669407425293664276) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350181) (lf 954865382295502906) (lf 33538393350181) (lf 33538393350181)) (node (lf 43435743043599) (lf 1022420481854636088) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 7305703369191469744150) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 1080966174076698682) (lf 3825475609) (lf 3825475609)) (node (lf 12550824099) (lf 1135039055815114852) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217428) (lf 1044959922884509788) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15571026104) (lf 8560027928508030550048) (lf 15571026104) (lf 15571026104))) (node (node (lf 18144022454295) (lf 9371720695450234617886) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860077) (lf 1022418280415428628) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087639) (lf 8559955861018387841038) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 8117423173124600873008) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384601) (lf 3375445) (lf 1384601) (lf 1384601)) (node (lf 810742502202318980) (lf 837768493448773684) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1035941177349128326) (lf 1022439171941974048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 6936768486617095995412) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 1134993975837704197) (lf 1812111379) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 9372080998813587701818) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131406606491791) (lf 936852083230507068) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194609) (lf 8191201127926667378710) (lf 7584194609) (lf 7584194609))) (node (node (lf 32437673615371) (lf 1080980467727859796) (lf 32437673615371) (lf 32437673615371)) (node (lf 99517816152213) (lf 1022408384273760268) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 8559955859918876213260) (lf 122610110881943) (lf 122610110881943)) (node (lf 139105000063164) (lf 8560118000500578123808) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 52228882882575) (lf 7896161313535881281566) (lf 52228882882575) (lf 52228882882575)) (node (lf 16980091053) (lf 1022405086409916438) (lf 16980091053) (lf 16980091053)) (node (lf 69825364418639) (lf 7010456380421731205134) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 8191210156016643063868) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 8191327249606954909756) (lf 90119)) (node (lf 86441664369572064459407374) (lf 8043744273325080887326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 828744801452490774) (lf 69823216672799) (lf 69823216672799)) (node (lf 122610245099679) (lf 8191048001141289992206) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 10847144904496058220550) (lf 9371873829932193398836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973286983) (lf 1022418281489170468) (lf 5973286983) (lf 5973286983)) (node (lf 16175145191) (lf 8560081965106489327636) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013707411) (lf 1144001175226662919) (lf 12013707411) (lf 12013707411)) (node (lf 12819243175) (lf 9298140911126400680014) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125265038) (lf 1130522266342981692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225344864161882050265136) (lf 7674728322658879438870) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10404224882845061103626) (lf 1144030862041055237) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846776247694688404) (lf 1022421578413490188) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917878962176150) (lf 6789077436038792790028) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 115457101795695841518534718) (lf 8191201133424225517600) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335435) (lf 3260721) (lf 8560289163674697580624) (lf 1335435)) (node (lf 105014031999119) (lf 7600869300864496861228) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819243169) (lf 1044959918186889238) (lf 12819243169) (lf 12819243169)) (node (lf 778329) (lf 7305703364793423233038) (lf 778329) (lf 778329))) (node (node (lf 11610988683) (lf 3359079) (lf 11610988683) (lf 11610988683)) (node (lf 7046832169) (lf 9298239976024551850036) (lf 7046832169) (lf 7046832169)) (node (lf 14698537163) (lf 1022418281623388198) (lf 14698537163) (lf 14698537163)) (node (lf 2056429) (lf 7231817313704694988822) (lf 2056429) (lf 2056429))) (node (node (lf 10268876947) (lf 927840488345157684) (lf 10268876947) (lf 10268876947)) (node (lf 62125695672361) (lf 1135023662652227668) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430150867) (lf 1022431477776384068) (lf 14430150867) (lf 14430150867)) (node (lf 811059) (lf 7674566195271317061658) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 1144034161180262490) (lf 10805797013) (lf 10805797013)) (node (lf 11511025036863824265240) (lf 1022405085873045518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52233044189211) (lf 6936696424625011425292) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 8191345248612301635616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 10805829785) (lf 927836087949836332) (lf 10805829785) (lf 10805829785)) (node (lf 14161600707) (lf 1022431474957811738) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 8560280120191559106574) (lf 827491) (lf 827491))) (node (node (lf 13892706443) (lf 3359091) (lf 13892706443) (lf 13892706443)) (node (lf 3959775243) (lf 126450683117622) (lf 3959775243) (lf 3959775243)) (node (lf 15906414733) (lf 1130507971886301232) (lf 15906414733) (lf 15906414733)) (node (lf 8389501029) (lf 8560009908611962896406) (lf 8389501029) (lf 8389501029))) (node (node (lf 963853893275631750) (lf 119855693643830) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16174686377) (lf 9372081014206750490710) (lf 16174686377) (lf 16174686377)) (node (lf 51132995510293) (lf 1022438075651555408) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800679) (lf 8117504225823265783834) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684796045) (lf 1135039056553410672) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 1022439170734014478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869909) (lf 8117396131735627300876) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 6936768496512700645414) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598041) (lf 3211591) (lf 598041) (lf 598041)) (node (lf 55528894341157) (lf 9371981911925203976236) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 1022421579755667488) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 6789122476433113088020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879456911) (lf 3359103) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238059478307651596) (lf 9298122885732774887482) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300615) (lf 1130517868027969592) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 6936804516513626652694) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 1144016568389681159) (lf 12416393367) (lf 12416393367)) (node (lf 33538930286613) (lf 9372081023002843512934) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 7674485122781442850828) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 7010555469509138186272) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121431) (lf 86868129923102) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107373) (lf 1022424877485293588) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 6936651389728249266190) (lf 8523604055) (lf 8523604055)) (node (lf 3162395) (lf 8117504237917893689392) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 7969930293024530235454) (lf 548875)) (node (lf 88521357582479) (lf 8855419026968287068190) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819325087) (lf 846759201572618262) (lf 12819325087) (lf 12819325087)) (node (lf 122609976598687) (lf 6789122473134578204686) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 10403029131) (lf 3391835) (lf 10403029131) (lf 10403029131)) (node (lf 15503532199) (lf 9371900851529957670964) (lf 15503532199) (lf 15503532199)) (node (lf 7047028805) (lf 1130506871569350692) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 8560136008302017871892) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 837764097616855084) (lf 14161207443) (lf 14161207443)) (node (lf 16040468623) (lf 9371981930616901648462) (lf 16040468623) (lf 16040468623)) (node (lf 12396716465226540187664) (lf 1022439173821022268) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506789224625) (lf 8191291199919214952470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579283) (lf 981902375571374166) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930775) (lf 1022431474018287628) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 7674521151578461880332) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 8191210140623480274976) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 7010483411371519295630) (lf 8855247897879028072492) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12416589985) (lf 1022408385213284378) (lf 12416589985) (lf 12416589985)) (node (lf 778273) (lf 6936804512115580141582) (lf 778273) (lf 778273))) (node (node (lf 1187981) (lf 3178857) (lf 1187981) (lf 1187981)) (node (lf 12416524455) (lf 1135009369000722486) (lf 12416524455) (lf 12416524455)) (node (lf 14027415749) (lf 1022424878693253158) (lf 14027415749) (lf 14027415749)) (node (lf 2056431) (lf 8191048005539336503318) (lf 2056431) (lf 2056431))) (node (node (lf 14295441557) (lf 981883683873701940) (lf 14295441557) (lf 14295441557)) (node (lf 11216124826914660876304) (lf 9298239993616737894484) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1130525565414785092) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 6936714446720102334490) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 131950455947364) (lf 10403094669) (lf 10403094669)) (node (lf 1515701) (lf 1022413881966198798) (lf 1515701) (lf 1515701)) (node (lf 104576584825608357357895706) (lf 8560009903114404757516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 8191147092427720228900) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1237127) (lf 3195197) (lf 1237127) (lf 1237127)) (node (lf 1335331) (lf 8043735273822407524396) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1022439171539320858) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 6124994653782087483412) (lf 1892579) (lf 1892579))) (node (node (lf 1140973581) (lf 3506547) (lf 1140973581) (lf 1140973581)) (node (lf 11611234443) (lf 1144040757645852726) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472298791052) (lf 1022431476434206768) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1974509) (lf 6789149499130388987926) (lf 1974509) (lf 1974509))) (node (node (lf 1677910037) (lf 138547525812278) (lf 1677910037) (lf 1677910037)) (node (lf 3959857203) (lf 9298194960918998990938) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1044959922079203408) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 8560289133987883630618) (lf 7986798647) (lf 7986798647))) (node (node (lf 846764701211852940) (lf 1144052852743716988) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029082) (lf 1022401787740766228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 8191345237617185357836) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 8560136018197622521894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3342663) (lf 1187975) (lf 1187975)) (node (lf 99517145063587) (lf 837768490630168628) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821735768226848774) (lf 1022425977802244128) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071984270166999206) (lf 8560009907512451268628) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14026940557) (lf 3473791) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 1035930175722520634) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 855787289937690684) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 8191183113528157863958) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 1144027563506122757) (lf 14563877013) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 1022398488668962828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 5903624713299868942348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056379) (lf 8117360113933724549152) (lf 2056379) (lf 2056379))) (node (node (lf 52231030448159) (lf 9297996769550045495326) (lf 52231030448159) (lf 52231030448159)) (node (lf 12685107381) (lf 1022435872601735188) (lf 12685107381) (lf 12685107381)) (node (lf 8523603999) (lf 7674521152677973508110) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 7305757431078695960632) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 8560280146579838173246) (lf 1138821)) (node (lf 122606352326799) (lf 1134993975838277662) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 1022431474689376278) (lf 12819325087) (lf 12819325087)) (node (lf 1144036915530088606) (lf 7305631307199385174030) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 13624270987) (lf 3539291) (lf 13624270987) (lf 13624270987)) (node (lf 2751782949) (lf 8855419039062914973748) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 1022425978070679588) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 8117504222524730900500) (lf 909387) (lf 909387))) (node (node (lf 1220629) (lf 1080958477495304236) (lf 1220629) (lf 1220629)) (node (lf 16040583311) (lf 8043744303011894837332) (lf 16040583311) (lf 16040583311)) (node (lf 16174948497) (lf 1022424880303865918) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919390896) (lf 6051252716781923729434) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12550627475) (lf 1144031962157006934) (lf 12550627475) (lf 12550627475)) (node (lf 34638307581975) (lf 1022439170599796748) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 6789095450437302304780) (lf 5973385241) (lf 5973385241)) (node (lf 1024113) (lf 7969885240535582031904) (lf 1024113) (lf 1024113)))) (node (node (node (lf 303109) (lf 3506487) (lf 303109) (lf 303109)) (node (lf 8191210140627843072142) (lf 1135001672419295276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 104466222547104) (lf 846761398985261082) (lf 104466222547104) (lf 104466222547104)) (node (lf 761937) (lf 7674692289463813898254) (lf 761937) (lf 761937))) (node (node (lf 81605370651179753903570950) (lf 3359083) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 15637749925) (lf 1080980466318344246) (lf 15637749925) (lf 15637749925)) (node (lf 14832771269) (lf 1022438072832983078) (lf 14832771269) (lf 14832771269)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755))) (node (node (lf 47832447049751) (lf 1135006071070359604) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450153) (lf 9298140915524447191126) (lf 1450153) (lf 1450153)) (node (lf 14698569875) (lf 1022435875957178438) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 8191147086930162090010) (lf 1728691) (lf 1728691))) (node (node (lf 14832328845) (lf 139647037456484) (lf 14832328845) (lf 14832328845)) (node (lf 1515673) (lf 1022420479036063758) (lf 1515673) (lf 1515673)) (node (lf 122610245066907) (lf 8191102043237306908684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7231979450987862016036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 204807) (lf 3547567) (lf 204807) (lf 204807)) (node (lf 11476967587) (lf 9298122878036193493036) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 1022408385615937568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 8117243013746342936596) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3219847) (lf 2214731789) (lf 2214731789)) (node (lf 12550758563) (lf 927843784531230778) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 1130525564072607792) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941677) (lf 6936768487716607623190) (lf 1941677) (lf 1941677))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 12550840499) (lf 9372081016405773746266) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 1044959922616074328) (lf 119311307415701) (lf 119311307415701)) (node (lf 1900728) (lf 6936714450018637217824) (lf 1900728) (lf 1900728))) (node (node (lf 990895282450497676) (lf 774706000950558750) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1548349) (lf 1022408384810631188) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 5903624714399380570126) (lf 16980353237) (lf 16980353237)) (node (lf 3293461) (lf 7010609521500759752752) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3490127) (lf 1253509) (lf 1253509)) (node (lf 774711505958748292) (lf 7600896326860307644468) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 127008023044291) (lf 1022435873407041568) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 8117306064141126238228) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7674638256168252850316) (lf 810734803405406238) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8707709976289488486564) (lf 9371981919621785370682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609439694991) (lf 1130511271226540092) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958095) (lf 7674692293861860409366) (lf 1958095) (lf 1958095))) (node (node (lf 1269787) (lf 981901276059746388) (lf 1269787) (lf 1269787)) (node (lf 101716973740181) (lf 1022405085738827788) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 6789068428839538032652) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389369917) (lf 7010591498306157215776) (lf 8389369917) (lf 8389369917))) (node (node (lf 34636696870927) (lf 8486430102297896402974) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548461) (lf 1044959918052671508) (lf 1548461) (lf 1548461)) (node (lf 69825364451407) (lf 5903651735997144842254) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 8117504242315940200504) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 8560289158177139441734) (lf 1204359)) (node (lf 122606218076311) (lf 9298239963929923944478) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819341489) (lf 1022438071759241238) (lf 12819341489) (lf 12819341489)) (node (lf 6376104017) (lf 8560009904213916385294) (lf 6376104017) (lf 6376104017))) (node (node (lf 9887652990688889487364) (lf 3424613) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288670245) (lf 1135006070466183220) (lf 3288670245) (lf 3288670245)) (node (lf 1663171) (lf 1022438072698765348) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 6051225692985136201750) (lf 614443) (lf 614443))) (node (node (lf 10182981044251920580612) (lf 1144008872412823596) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1071961176731369614) (lf 8486484175180238897236) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107603027) (lf 1022439173955239998) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 6936696432321592819738) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 1135026961791287386) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 1022399588314824718) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 6051252709085342334988) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 8191291205416773091360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1351813) (lf 3277113) (lf 1351813) (lf 1351813)) (node (lf 1297054836638023696) (lf 837764095402262572) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4765294659) (lf 1022424877887946778) (lf 4765294659) (lf 4765294659)) (node (lf 5973352481) (lf 8191210130727875624974) (lf 5973352481) (lf 5973352481))) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 1400875) (lf 1135024762163740726) (lf 1400875) (lf 1400875)) (node (lf 14832771213) (lf 1022418282294476848) (lf 14832771213) (lf 14832771213)) (node (lf 9224444023323630321834) (lf 7305631311597431685142) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546408279848181766) (lf 1144013269854748679) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686313) (lf 1144031961552814166) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 1044959921408114758) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 8191201130125690634266) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378005) (lf 1144040758250029158) (lf 14832378005) (lf 14832378005)) (node (lf 94905178124558541550665770) (lf 1130517865209397262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 7674638245168773726220) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 8191291207615796346916) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3260741) (lf 204817) (lf 204817)) (node (lf 12013887651) (lf 1080958476085919788) (lf 12013887651) (lf 12013887651)) (node (lf 116561454579844) (lf 1130504672277626912) (lf 116561454579844) (lf 116561454579844)) (node (lf 65427989127207) (lf 7674539170375017906196) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5436088337) (lf 3441021) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 8855392020763685584954) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 1130506872911527992) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 7674638250666331865110) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 1135009369605242938) (lf 5972959257) (lf 5972959257)) (node (lf 12550824083) (lf 1144046255204073572) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 1044959923018727518) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056315) (lf 6494001599448057430048) (lf 2056315) (lf 2056315))) (node (node (lf 18144022454287) (lf 6862999530218191224862) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 1130504671472320532) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087631) (lf 5682272792713718054926) (lf 6376087631) (lf 6376087631)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927)))) (node (node (node (lf 756688309946728580) (lf 3391829) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1368103) (lf 8855274923874838855732) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1130525562998865952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 7231916391796985692180) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570207763) (lf 1134993976442454046) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488437388) (lf 8043744299713359953998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 1022431477239513148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584161873) (lf 8560136009401529499670) (lf 7584161873) (lf 7584161873))) (node (node (lf 50029859659787) (lf 1135023662652096517) (lf 50029859659787) (lf 50029859659787)) (node (lf 101716973625493) (lf 1022413881831981068) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 5682272791614206427148) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104999932092) (lf 7010609512704666730528) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 52231030431767) (lf 8043735266125826129950) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 1130491477466808342) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 7231817309306648477710) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359011) (lf 7969930291925018607676) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 8191345264005464424508) (lf 155655)) (node (lf 88521357615255) (lf 9298122870339612098590) (lf 88521357615255) (lf 88521357615255)) (node (lf 1432179320012849182) (lf 1022418280549646358) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 140202699612367) (lf 8559982882616152113166) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812062219) (lf 3211609) (lf 1812062219) (lf 1812062219)) (node (lf 88859811120682653817520134) (lf 954862083760619572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047028807) (lf 846766896543399972) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 6936804515414115024916) (lf 15638257833) (lf 15638257833))) (node (node (lf 14161191059) (lf 1144001175831429150) (lf 14161191059) (lf 14161191059)) (node (lf 11879637135) (lf 9371927887421373104206) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092016033906830) (lf 990895278759051324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 7674737329858134196246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404368998033136959498) (lf 1144030862511161428) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 846777897163456660) (lf 1130507969470382092) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 972895731106496662) (lf 6936651388628737638412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204511707358) (lf 7674701306558673305632) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597579) (lf 3309873) (lf 8191345279398627213400) (lf 1597579)) (node (lf 122606218043535) (lf 7822230229749414133804) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685090993) (lf 1022405086678351898) (lf 12685090993) (lf 12685090993)) (node (lf 6376071201) (lf 8117360104038119899150) (lf 6376071201) (lf 6376071201))) (node (node (lf 1155211) (lf 3408231) (lf 1155211) (lf 1155211)) (node (lf 7046897705) (lf 9372026952319524274228) (lf 7046897705) (lf 7046897705)) (node (lf 13893197963) (lf 846767996055027750) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 7305604289999667413014) (lf 1941707) (lf 1941707))) (node (node (lf 12147925139) (lf 954862085975212084) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672337) (lf 1144030862041186388) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 1022435875822960708) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 8117288053041151606810) (lf 679987) (lf 679987))) (node (node (lf 10805797005) (lf 126452763508836) (lf 10805797005) (lf 10805797005)) (node (lf 1405154423445192728) (lf 1130491476929937422) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 51133398278171) (lf 7231844329804901122060) (lf 51133398278171) (lf 51133398278171)) (node (lf 3383707) (lf 8560289137286418513952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 3473723) (lf 319495) (lf 319495)) (node (lf 10805829777) (lf 8486430109994477797420) (lf 10805829777) (lf 10805829777)) (node (lf 8338874188302428700867) (lf 1130517866014703642) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 8560289127390813863950) (lf 843875) (lf 843875))) (node (node (lf 13892837519) (lf 3391859) (lf 13892837519) (lf 13892837519)) (node (lf 1417387) (lf 138546787418166) (lf 1417387) (lf 1417387)) (node (lf 1062970472298791108) (lf 1022424879364341808) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7315693613) (lf 6493992586751244533782) (lf 7315693613) (lf 7315693613))) (node (node (lf 963857191877664902) (lf 126452763508790) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16174686353) (lf 1035947767908565082) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 1130524466708447312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800663) (lf 8191291202118238208026) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832279693) (lf 1144046255673950320) (lf 14832279693) (lf 14832279693)) (node (lf 103916399648923) (lf 1130525561790906382) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 8191183108030599725068) (lf 8389369947) (lf 8389369947)) (node (lf 3260687) (lf 6936804525309719674918) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598057) (lf 3227975) (lf 598057) (lf 598057)) (node (lf 88253503491431971867082756) (lf 9298239971626505338924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 1130507970812559392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 6936696429023057936404) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14026940559) (lf 3383707) (lf 14026940559) (lf 14026940559)) (node (lf 90673421238057828838834188) (lf 9371909862027747311674) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 1022438074040942648) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 7010591492808599076886) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 1144016568994218042) (lf 14563877015) (lf 14563877015)) (node (lf 31339638464533) (lf 9372081028500401651824) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8559928838321111941132) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 7231916398394055458848) (lf 2072827) (lf 2072827))) (node (node (lf 52229017165847) (lf 1134993975837900830) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548475) (lf 1022425976996937748) (lf 1548475) (lf 1548475)) (node (lf 6376054815) (lf 7010438366023221690382) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 8191291214212866113584) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 8117504245614475083838) (lf 286739)) (node (lf 105014166282391) (lf 9298140884738121613342) (lf 105014166282391) (lf 105014166282391)) (node (lf 1564831) (lf 1130506870629826582) (lf 1564831) (lf 1564831)) (node (lf 140202699579551) (lf 6936696425724523053070) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 15503515811) (lf 8043744285419708792884) (lf 15503515811) (lf 15503515811)) (node (lf 5973352521) (lf 1022421580024102948) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 8117423157731438084116) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 954857687928700972) (lf 12013756563) (lf 12013756563)) (node (lf 12819194023) (lf 9298239990318203011150) (lf 12819194023) (lf 12819194023)) (node (lf 16174948559) (lf 1130525564877914172) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919587536) (lf 8560226081394077073430) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579275) (lf 117656804687958) (lf 10671579275) (lf 10671579275)) (node (lf 65425170178103) (lf 1022435872064864268) (lf 65425170178103) (lf 65425170178103)) (node (lf 5973401685) (lf 8191029985643268849676) (lf 5973401685) (lf 5973401685)) (node (lf 8523849841) (lf 8560145022098342395936) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 9297969755648862617644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 855787295642878112) (lf 1022413882771505178) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 6241853521) (lf 8117396132835138928654) (lf 6241853521) (lf 6241853521))) (node (node (lf 1417357) (lf 3211625) (lf 1417357) (lf 1417357)) (node (lf 15637749927) (lf 1144016568389681206) (lf 15637749927) (lf 15637749927)) (node (lf 14832771275) (lf 1022425978204897318) (lf 14832771275) (lf 14832771275)) (node (lf 1958091) (lf 8559982887014198624278) (lf 1958091) (lf 1958091))) (node (node (lf 14295670933) (lf 98964972798004) (lf 14295670933) (lf 14295670933)) (node (lf 1450157) (lf 9372026969911710318676) (lf 1450157) (lf 1450157)) (node (lf 14430134467) (lf 1044959921273897028) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 8191102050933888303130) (lf 2056371) (lf 2056371))) (node (node (lf 12684845205) (lf 138547391594596) (lf 12684845205) (lf 12684845205)) (node (lf 12416622761) (lf 1130500273023090702) (lf 12416622761) (lf 12416622761)) (node (lf 104576584816600607743361050) (lf 7010501415318493364236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 6936804524210208047140) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1368199) (lf 3244349) (lf 1368199) (lf 1368199)) (node (lf 2617548835) (lf 8855392013067104190508) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 1130525562596212762) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 6493929535256949604372) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 1400995) (lf 1135039055815114806) (lf 1400995) (lf 1400995)) (node (lf 1062970471896088716) (lf 1022435874480783408) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177901) (lf 6936723451720333836310) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214797335) (lf 139646903238710) (lf 2214797335) (lf 2214797335)) (node (lf 3557187619) (lf 9371981937213971415130) (lf 3557187619) (lf 3557187619)) (node (lf 119311307530389) (lf 1022438076188426328) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889287708812) (lf 1144052852273938439) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150619963546) (lf 1022405086275698708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 8560289126291302236172) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 8191210143922015158310) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3408207) (lf 1253511) (lf 1253511)) (node (lf 99517413499043) (lf 1035926877187260468) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 1130512368859136032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 6936714443421567451156) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879587985) (lf 3506559) (lf 11879587985) (lf 11879587985)) (node (lf 103915460010125) (lf 1135009369001066554) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606508239) (lf 1022421581634715708) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958119) (lf 7010609507207108591638) (lf 1958119) (lf 1958119))) (node (node (lf 12416458905) (lf 1144027563976278094) (lf 12416458905) (lf 12416458905)) (node (lf 93091568025198314593337364) (lf 1022399588180606988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 6051198665889813790732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 8191147090228696973344) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 9371783745845017919518) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107373) (lf 1022438071625023508) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 8117243010447808053262) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440927) (lf 8191201146618365050936) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 8560289157077627813956) (lf 1204357)) (node (lf 122608365609119) (lf 1144001175227236382) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 1130517865746268182) (lf 17114325179) (lf 17114325179)) (node (lf 1144036915530023070) (lf 7674566188674247294990) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11476885643) (lf 3318163) (lf 11476885643) (lf 11476885643)) (node (lf 3288670247) (lf 9298140896832749518900) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 1022431475628900388) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 8560226080294565445652) (lf 909355) (lf 909355))) (node (node (lf 46732801122323) (lf 1135001673023848492) (lf 46732801122323) (lf 46732801122323)) (node (lf 855780697633505422) (lf 963886875201421396) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131955422773392) (lf 1022431477373730878) (lf 131955422773392) (lf 131955422773392)) (node (lf 1085498367650955440) (lf 6125039693076896153626) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14698111123) (lf 1035947770123173978) (lf 14698111123) (lf 14698111123)) (node (lf 93696104730989123407855654) (lf 1130525561656688652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691760790363645214744) (lf 7674539165976971395084) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 8560181050895361425440) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3178809) (lf 565253) (lf 565253)) (node (lf 1318945) (lf 1144008871808253996) (lf 1318945) (lf 1318945)) (node (lf 104465954111648) (lf 1022420479841370138) (lf 104465954111648) (lf 104465954111648)) (node (lf 6241787937) (lf 8117414147233648443406) (lf 6241787937) (lf 6241787937))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416589993) (lf 1135023662652096566) (lf 12416589993) (lf 12416589993)) (node (lf 15906513093) (lf 1022439172344627238) (lf 15906513093) (lf 15906513093)) (node (lf 2056395) (lf 6936696430122569564182) (lf 2056395) (lf 2056395))) (node (node (lf 84022336846697872777953286) (lf 1135006071204577332) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450129) (lf 9371927891819419615318) (lf 1450129) (lf 1450129)) (node (lf 1744981) (lf 1022438074980466758) (lf 1744981) (lf 1744981)) (node (lf 137454121795762) (lf 8560081968405024210970) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14832607387) (lf 1135033558861054054) (lf 14832607387) (lf 14832607387)) (node (lf 1531963) (lf 1022424877082640398) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7010555458514021908492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8117423166527531106340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598023) (lf 3178821) (lf 598023) (lf 598023)) (node (lf 12013838499) (lf 9371909854331165917228) (lf 12013838499) (lf 12013838499)) (node (lf 11953940565910645915652) (lf 1022413883174158368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 107598678076773038304280612) (lf 8559964871516177481748) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (node (lf 12550758539) (lf 9298086856935755857978) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 1044959919931719728) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 7010555464011580047382) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 102263507681338) (lf 3825410069) (lf 3825410069)) (node (lf 12148170915) (lf 1135033558256894052) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 1022439175968505948) (lf 121510330671253) (lf 121510330671253)) (node (lf 1769656) (lf 7674584212968361459744) (lf 1769656) (lf 1769656))) (node (node (lf 990895282853150860) (lf 6862963501421172195358) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 33539064504365) (lf 1022413882368851988) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 6493920524759159963662) (lf 2072797) (lf 2072797)) (node (lf 3326229) (lf 8191201142220318539824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3178833) (lf 1384581) (lf 1384581)) (node (lf 810740302977712260) (lf 7822257255745224917044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023109831) (lf 1022438072430329888) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 6789149498030877360148) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1204243) (lf 963857190736281630) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 9298239979323086733370) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439662223) (lf 891816086956720188) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974385) (lf 7969840199041750106134) (lf 1974385) (lf 1974385))) (node (node (lf 32437673615379) (lf 116557158842452) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995749) (lf 1130491476795719692) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 6936642381429482881036) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 7674674284960909033504) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52228882915343) (lf 9298086841542593069086) (lf 52228882915343) (lf 52228882915343)) (node (lf 2072765) (lf 1130531059751780372) (lf 2072765) (lf 2072765)) (node (lf 52232909873183) (lf 6493947546356924235790) (lf 52232909873183) (lf 52232909873183)) (node (lf 3211553) (lf 8191345261806441168952) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 8117540284307098763344) (lf 1335431)) (node (lf 105014032031887) (lf 9372026940224896368670) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819341473) (lf 1130524462816133142) (lf 12819341473) (lf 12819341473)) (node (lf 778333) (lf 6936714440123032567822) (lf 778333) (lf 778333))) (node (node (lf 1206973497100812292) (lf 3457381) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3825541157) (lf 1144013269855141940) (lf 3825541157) (lf 3825541157)) (node (lf 1794251) (lf 1022439172210409508) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 6493947550754970746902) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 83418980840614172431630340) (lf 98964972421172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071961176731336846) (lf 9298140914424935563348) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6107619411) (lf 1130525565012131902) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931))) (node (node (lf 102815008776339) (lf 1135026961187028999) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 1130485979371716622) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368537) (lf 6125039685380314759180) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 8560226086891635212320) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1613957) (lf 3309881) (lf 1613957) (lf 1613957)) (node (lf 10805829785) (lf 8855274919476792344620) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1130511268944838682) (lf 13356277955) (lf 13356277955)) (node (lf 729121) (lf 8560172033800502018062) (lf 729121) (lf 729121))) (node (node (lf 13892722831) (lf 3375473) (lf 13892722831) (lf 13892722831)) (node (lf 3020251171) (lf 1144031961552699446) (lf 3020251171) (lf 3020251171)) (node (lf 15906513037) (lf 846773493613166640) (lf 15906513037) (lf 15906513037)) (node (lf 7584194661) (lf 7674566193072293806102) (lf 7584194661) (lf 7584194661))) (node (node (lf 118208171532435) (lf 1144013270459334708) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686289) (lf 9298194958719975735382) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076869) (lf 1130531063107223622) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852564565) (lf 8191210137324945391642) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684894349) (lf 1135039055815114757) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 1022435872199081998) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 8191147079233580695564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326221) (lf 8117540260117842952228) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335889) (lf 3293509) (lf 335889) (lf 335889)) (node (lf 8338730055520019054755) (lf 1135001672419672108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 846764697520144416) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 6051252713483388846100) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3473789) (lf 5436219409) (lf 5436219409)) (node (lf 33538393350157) (lf 9298113878533520130106) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 1022421581366280248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 8117360108436166410262) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 1135009369739460666) (lf 5973155865) (lf 5973155865)) (node (lf 837768498751226002) (lf 1144052852273938532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 990909030104334484) (lf 1130531064717836382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1024123) (lf 6936723457217891975200) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121435) (lf 9297969747952281223198) (lf 34636831121435) (lf 34636831121435)) (node (lf 1423205656064114732) (lf 846758100450377748) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8523604059) (lf 5903633721598635327502) (lf 8523604059) (lf 8523604059)) (node (lf 3277079) (lf 8560172052492199690288) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 9297996781644673400884) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575865442438) (lf 1044959918857977888) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13282128667113555558440) (lf 7305703368091958116372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812127763) (lf 1134993975837704199) (lf 1812127763) (lf 1812127763)) (node (lf 11879669927) (lf 963883576666538062) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 1130517868296405052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584161841) (lf 8117423158830949711894) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738740763) (lf 1135023663256404052) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571364) (lf 1022418279878557708) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 5903633720499123699724) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548160517701820) (lf 7674692299359418548256) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52231030431759) (lf 8855392005370522796062) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148511) (lf 1022407285433204758) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364353055) (lf 7305604285601620901902) (lf 69825364353055) (lf 69825364353055)) (node (lf 3424547) (lf 8117504244514963456060) (lf 3424547) (lf 3424547)))))))
set_option maxRecDepth 524288 in
private def p30645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd12633c76918cd28ae34688ab0eaa1a24356871521e226bc4d8807d01e210e2055c931153a24bc1ed807d068a28ac05582f891571a3435688ab0e2a32341da875702e205b41a087690e5e0e04874876d19ba0f6451ec3dd147943a63c88a9e99bb318c3208cfe991b1ab434688ab0e2a01d403d872f0eda2bbc1da875702da0e0454e834114be09ec1eb8c8d19ba0d9c5f148ab915605cc0b8875519231c3421c48ab876a1d5a346c8ab19221d5434290e921ea43dc38687910eae05c43b5876916962d642e3868d07fa10da87bc75702e2059c5fe8c5d0eaa1a143b48c730f222d6431a868d071a2b2287acc910eaa1a2445587690d5a43c438a8c67868e319a878c7550d12145487850f38b321842878c76918cd43be3db88d50fb543ae02287db027143a611b8c910eaa1a14344875711561dac3b4879116962d642e38cc50e1a10dc1fe868d0a2a2cea59ec40f142d1a363b6876915e20f543ae859d0b3e2cf4593851b0e961cec34683511591331635683390e292bfe2f885f515fd32461da8c91057622ac3b486b90d5a106c21387150f222cec073831c90f31eb44678878992322ac3b486ad0e221c3c3a982b701e605cc633c79116752e1e0258320900b233c4024b3b936626d403e48ab8ed61da43ae86b70eda2d7c5a48aef21d22cec0d981b7170e1d543ab86710d121a145ab88ab09992e1e59d81b30ed22d7c3b68aef21d226bc1f883f50836109c1d9827b14be2e1c66282dd192130ee073807c96771db4577876b1692319c50a817f0ed22d7c8748c3b08361da45af876d15de43a43b58b4918ce28540bf8c3b0eba1ab459d4c6798ce1ab43ae876916be1dac5a4876d15de43a48758b3b8eae1d5433886890d0a2d5c455841d0e2922ae455850f161122ae3a286dd0c8e26c44d785f50f0a23b446188ab21922cec2ce90ed8a2a01f2875c41b18cd34660b9807c98cf1da45af876d15de43a44d889af0d5a0fc41fa824314be319c21383b3198a1c5413d8c9120c60b740768b8698cf319c3aa84370e1a190468c50e988022b1a1a2c347068a01f2873c6e9063940f60c883ef207943961ae835b093922d63b486f31169438e3b1835102fe412c2d5884b9096215444a50e18ed21bac3c4439b8e9e0e6a2eac7670baa1de2441c8d1110521d644c8874a1bf03cc03e50dd90aa212a86dc8c31155427e3b28401213d43663b2835107fe0ef286bc4770cd5435682c88d6a1a7147c2ed85a8a1a31d940bf85e10b59433e1f3819d2179433607280c8a1971acc39885be873704d41cd50c988ca1982863c45b005d22de365877a911b143c2804723911a22dc39150a7893e149c2e685bea05b1db481583d1205a0d6c1ae90a68fcb234c3f250c58ff61ebe3d78068a0571db435d82d505ae40aa41dc8cf107520fe44b883ea187147c2b650c18d9a1c3a85fc6e90e2922e645c869ea14b1ba418c48d98eda1cd41ad835d214a17023d1c7a311b142f63b682d108160f3a85dc2d10d7942e60638502a15b42b444144178eda105c379878ca16b1b5485a50b785960fbc85ac0af05f1222e473888aa12701a484983a8a16704240a450b18b1e15b2857c5290a5600ba856c8d111d542ae25384a3005d22d620b87888e4716a4391869e8f4f1e9c45a869ea05f0ce421a4893912640bc83047a58f4a224a854c8db1119429e25590a5895200ba24ec4a1093a00ba81fd03f111922a645488eaa147193c328802ea0f71b5483d50a187ce0f2a454c8d11151427e1a883bca13b1c0c37e8feaa137222c47388d6a1331bbc1485097820204c23c7ca2d14621e3c5175095874e01a4849c83d0f5f22f43d75091887e11ea847c03d0552094c13b508d8f9e422e46a87f6831714b42dd4189831600240c4410781aa08f2082c107020a1cda844c3550795421e39a8582a10b15cc39b5083807642060b5807ca0e3199c83846698c9a19a435e507f84a609d283ec0510886126c23c4f919f223e5c2408f929f23121c2468f90a0f71db416586bca0f305cc83b5071809e41c283bc04f055a01f22dbc5b70d7941d616386d520e7127c35e506b853a002c00082db04ce41ac1945071852200b423e506f80a201f27cfc6ff0e063e7a836c1b9037e0e12835c821100723544014019809e00626e1c2a9009e094c1484d959b2a3ce40d38dc29b2b06fc0d48d9480330a4400c807c800b0034002800100d2119c3d4886391a6218a832c76920c941a63af90670b5a0efc445871d0f4e235c3bb50678ebe210442487a70f4a235c44985ab0b5a1c6c3478776a0cb1bcc2088788a0c70ecc1da807ca0c31d843a484050f091a36346877711ae1e9c42088c5077a1a6c394468d8d1a1a4439483bd20bf23244688844a0bb146c2c7856aa0b71bd4283505991ce210281fc7a311d140a681485c08da719143a086c7207d0fee3b386d307f61dea82bd05116c141563b5849f0b7d414e09781d0a0872d8c821905187ee413e2eb877d8ece1df2826c3ad0701412e0bf83c4a09304d410150478ed614b430084a50b7141163b5852d0c0212942e050438f222d82820c8e91087236c421503f84ca196281ec2cb079d40ee1a883c2a0730d6c14850378ec614742e485a8a06b1d8c0bf83c091cb239c4725033875a40c60978380a05f1e94477502d8b7e1cd41e8502b8b7e40a62998535005d) (ReplayFast.packedGroup 6 0xa46027829088fb014423e447b80a211ea23cc05108f111fe028847e8f171da43c547898ed21e223c3c7690f0d1e363b4878c84eb00f413a45bd8ed616f22ddc76b0b750f4e3b683d28b831dac2e045b98ed616e22dfc76b0b7d097e328825e888f193c223466f8c9a19ba0a1c04d028505160268144829301340a44147809a051a064c04b019104c601d8130828301340a0466d8c9a19b2335c64d0cd509ce01e827284f700f413d4277807a09da13cc03d04f1117601f845c87971db41e543cd8eda0f321e7c76d079d0f463b683d08eff1d9c3bf477b8ece1dea3bcc7670ef1428602590a09e431d7c79050a78ed6429a00fc03d003d445e3679116a1971dac865503587b605fc83390348f2f1e5c009512d88fa193c2228736a2471cdc0899102a2271ad416b82d50e6e44162978531005d440e35a86b30132428a86bcfc51fa60e4476a50a181ce139c04a444389ca110c23d4095812a032281cd0390bf617fc503503993ee17f45804f598d8e09941714f278bda177c5074f218ec61d845aa4e6b8dce193434290d6928b251402885889c27167c3ab49638bd2179458049478b321d5a4a2c5890b0a111423d49238a4a157248fc16702ca1d5a486c6e70936140a455c5270e6d227e7ac8e6b06ce3de200fc071003e09da420ce131d7607bc790468d9e4e3b040f78e1880d71b9c2878714803302ac03b803d00d600ec44f87230d0a258c00c83d50d1a169e1d68386803300ec01e91130156419444f9039124601cc03b80750e461a1400c806b06721ba44b1867120ca428418c82bd0d76243488285a7123e100488145a78e721914364875f04ca0d3445586572246100444e88e7128e234442088c50e8a23741e187290eee05d42d385190b8616fc4a251058e721914364875f129e24ec4dd834b0e9a099432b9123113a239c4688841118a237481d87290eee05d42d385190b8616fc4d150a18e721b2437490650ebe0ff485051038d921d7c39c90a1921a440c455c2c104ca0d344559122a073419488b9105113d258e19c86e905a2102c18c90392141248e3c889b2921b1e444b1468d807200f41ea912b0d1a248c1ee890ca2570d0417e512982ae4252893c645113620a432b836d0ce20e743aa51258e721b14322875f113620a446b865906e215143bb4be38c9a2f8a891c6451136205c32b82e30ce20c8c3884fa99f5e3b2c1c88fa8a23f20b440dc8c3103540de24a9036a22b00ec01e8be119120d9c66d4be38d0a21ba4dbc6850dc61c42439c8c310e522962ba8736913f1c8c34289b70ce226bc01d803d113e1ba488b8917067241944e69123222a1b743a287610d8e19143a086571136239c42088a5223e198c13e8319057a0b444ae834d07ae0ef42018be2a24700ec01e8265222944861af873697c7090c47e489f8e461a144db8671135e19143749117122e1b1c19c9065139a1d1436e911d126a1d0413286571136227c47388c310822294416866304fa447c21a843706320f541ce82d106da2f8c4ae511f881625244ae82c107ae427a88ec03b007a444a88dc36d2233227c461882ca22f00e401e8333058e0bda88ac93522270eb41f88386a2230b8c887c89d11a22062886c6b10e29442e7c3863b1f11417e82f8728a213099464450f18612345265dc295197534b68788068998b0c0c18483d292d301a487880a292131b943c448ab91ce21041de486f8dc619b23aec5270b9e157a391c6e9115502ae696803b007200f401f89090d0a19c4055876b0ed21d7439786b90d6e1ab43b68cc50a121c3417b850f099e170c39186c50f22246c88483ad07051c8e322899d139a25744db891712d20b043a286dd0d8e177c24a872311b621bc45384e30cc602c413e831aa2131ce432287690eba440c1ee82650eee43fc32b51079186227a882c7911235440e3c8893a8f5b233c3d6806890f321e4034510187e20e0287fc89d11a2237287ec16500f943ee2bc857d046943e64ac89570ead1f6646987d89a5b34b4662495782de255a463c8db118e1ca287bc4d7128134b648485151a5a1d5c38690f68f9f23543e750f78d721ab46469062a1eb28c41ec8a42a1e328f43d54d2d8a2a1d4438686850d1234b2876c791137934b635c86ad0dee143c6468d2ca11703e409c4d2d8ed61da403e814b0b3a05c40b3816d0c2211fc6968769211643a62ed85dd0bbe2c0a845c76b0ed234ee57e8b370bc62c1a57ec5e50bd22bf2696cceb19aa31f46118bf31a760a8c06d8045006618e46ac84b51a5a1204682c0690f5a233c411832a99eb059c0a04cdd847a1ede84587b6991b012c027831a98c71d143a68ad297c70d341a88a70906323444184a7b8e82232646888c90e51222646788888f83234c3e048a98e8a1b742c385850bb2117c3c288a90cc128f646a87b694570394281495982e2255e077807c925f031c30a49098d5a22ae19c87108d1b0f6c1ec890881571ab451580ab056e1a2438840ab867228ac455868d0d721ab43b687150e221a143a88c8d17c624bc07682f9075a02ac51e8a7a81570f64055492f875a2564831895707b224ba4acc95907b224c25f1c6b90d5a3414631801917c6012c18d4be39a0a1cb48319083007e2f8c67a855d0a8625da631c0f10c7e318a646c9af136243b2633c0f100f928ae45587550d1228ac63389af1362)) (q (ReplayFast.packedGroup 6 0x1cec28e919b11961d343a786910d3a2d8c5a1906907aa0f641978aa7075a46ec21c87550b3a092c8ba507b8ba6419459791ad154e1cf4864834b0ebe170c8618b4320f62c4481d87a511c246c485b8a68a187147409a874f0b1e430c44090a9118e471e34c85a8a3631cf436491b0a35b0d541f183ad0702419486491ad0aa646ea8d6c35507c60eb41c081151396271c2e18b2f0e7614748d68b43026a1d3c2c790c30a9221f643e8880998b251c2cc8cc4a38b022c01751c38dba46bc4759060a2e7102c8b951c1881646fe1978434a37b1b8483051bb875a1d5a8a9d06522a628743c88a1ea36b05840a05153a0ca3c8430a915316a243245b391b52373174c59651b7912a1e9486e88ef117a1a5c83051b5938a27042e1851d22a22a948d68af7112705fc46585ab0d2e224a8a8c51d0e920d2c3a191a322a216a28a9d06522a646ce3c88b52a0f741ec86451518d2a1a648a89060a3471d2444787a5119223bc3499060a2a7419430a86171e4243243c8907b8ba6170c597851d20f62be41ff88cd119629a415e83f5234541ee2e98b2f0a3a170c1f3907b22a616aa8d8c3dd0eed468e05786d5234541ee4489107111e174c597873b1396271c8d68aa7069646bc83d8b62a35f191c3a688c8a0f7126c32686ed08ee41ec3358a690ce22d7436482650cad46b61f3876d075a0d54889838103620f428d5c3ff15f146a616b83cea2e70b448b951a785820f6c86c519b82fe0d448cd51a5815e1b5416391a3865e0be28d0c1492166042c1e650c5a18a08f28cfc7ad0f8945668ac856ca33b04d43a790b18a3642c28cdc8cb0b561a6c8a751998d760be28cbc1350e9e163c8615195826a1d3c861519386a20efa8c8d067077d463e0b38146a31b1bcc3c4518b84ba00ba8c4c12f0ab5156622d8558a30f0d541c042f185e21af28c2c163028142de19790b6a307127c8b6518185820d341e1517f8dea1af28bec49f0ba216fa8bdc2d107a121e643c850ca2f30f9c8a95177859642228bac68700f945ce1f19088a2e31bac3c3516f881644fa8b6c6d5015e13328b5c743119142b6856856ca2d30f9c85e51678ea619ac2c6845f0ad54596012835ea2c71e942d551618a4e15628afc6ef0cd5457612b8272a05b06741f3902ca2b710fc23c50c7825e0d5c863855ea2b3221439451578a4a15628aac45110a601a28a9c1752179454646388e8a29f1e94394514d8212452e0b28140998b25140b28141198a00ac23d514987da0f428a3c7ab228b204c1415143863a0c7c1678290a28315ac441888ea27f0b441e5513d8d161d4a89dc2bb0d1544e68328616a137426c3bb51378d921dda89ac7990f8544ce8328618a26316743ab512f81220322895c337066a01f2893c5cd0a4e16e2871c6f30f0d434e1fb877ca19341945688791212b414456746d18da21752845c2a32129412e15c868aa077147419fc4950b510cf619f833d00f940d60848140a0531eac413832c998b16242c18531028125a629685b892af1b143bb48e78de21e1a438c871110615aa27fc6af09fd236e21f847c91ab19c43aa48d38f2e1e82468c741224d22a63b088a8919f00c44b448cd858240d2465c3ff21c523163b5902891871d2c86448bd8eca412a455c76b115522ee3b68cc49173011484548b38d9e44aa458c2b712ad22763b190d287831d941e046558c8a195208dc03302351986323866084d300d4134426b806a09aa133c03504cd115e01b845688a700dc2294451806e114222ac03708a9028601880a0813b00c404e409f8062027a051c031014504ee022813a8273011409c413d808a04f209bc045026d047e019811e8167010c05940b7808602da05ac043016902e602180b8850b011c1424287808e0a1a141c0470505048e019812288b300dc22c4289808e0a22090c03302410476019811c91331d9481d4469809211a2235c04908d5119e024846688df0124237446d809211b2331c6470cc521f646d887c8f67239c3d947b191ce1ec23cec8bd0f39217645e885c902322f44084807917a201a3ddc8bd0f75209645e88248f8f22f43e34869917a21a23cdc8cf0f35219e46788b090b7233c42d480f919e203a3eec8cf0fb91f4646787d090ab233c433481d90aa20723f9c8550fe5221644c88848fe322643f84897918622e2128c8d104a120ae468882a90ff234443f486191a22272429c85310c121b6429886c90b3225c4594851912e2142413c897104d204e44b88129013225c404479991aa1e62426c8d510b1202e46a884c8fcf23543f3479791a61e5a3ffc8d310151ca646687288ffb232c39447b3918a1ca234fc8bb0d3d09463ff82508f631ff412840698f6601a23d5c7b100d11ea63d580688f431ea403440138f42004a3cec79d00251e7e3cf80128f371e6c00947998f32004a1dec76507790f163b283c4877f1d941df43c38eca0f0a3bbc75f0eed1e163b087848b5b1d8c2d645b18ec616c22d4c7630b5116ae3b185aa8b5f1d8c2d746578c8a195a32cc6450cb1110e0288442812b012c04a4cf5809a33d2484c7691211433602590cc90df1934437490d8a1e2432035c6cd00d542de36a90b681571d9c055503d8eda40f245bc767116d42660279098a12f00ec84b509180a24242859c04d2165062e3b5818aa1131db4844507f855241fa838c2af20e1) (ReplayFast.packedGroup 6 0x4e299bc0fb06ce046a987c299261d4cd61279144a28f093c0239146a66700b422e5331821233d2997c295049e09aa996c4f7225d4cae29285990ab94ca60a680f903e64842993c517264b1b342675323810e02ca990cbd50cbe2f9a98fc09121454c6635a9318a63b013408490a3031e05025edd2f9190a336c1b58bdaa637033c5dd531985f64c0417c53178cbe410a98acbcf02b231d2989c14d262303e409b530f87160e8a986c11321454bde9798d2f0912353265dd2f71976328a985c36b23b94c260ae815517d94c1e3e9811ca60b0354981c08301394c0632891f2a5ff037c0688bbaa5fb085419052fb86d62a1a97cd2f917c20d8c5e952f986ca0d9c64452f785420a6c64052f5806e00d464952f38922123469252f181aa03745c6521d8f9e4872977c033006e2f92814c37d25611c0638090289a834bbc6a086271a914bbe31e862b1aa14bb65f3856717954bae44b884707854ba63e080b2a563194495852e7a0b220a25e6cc3318560d9c5e652e589da11ea971c65318d14b860a78138a5bf01240228c12a5bb1cc4326864f0b0e1614274847aa5b7151454352d9a5b218f431b8d4ea5b335143198d40a5834af496052d78d3a16ba96ac65125a70ad413b52d1a59231a2967cc690a8631d2966c4f123ed0d0e1a18714a597193c368845ca593190469252c78c823532962c641192d4b0e327855108b94b06638863b18e94afe326864f0af211f295ec63f0c82350295dc39117f54a9e01d92a6a57301a44298458a56f1934038868aa56b35343818cd6a56705cc03e82b705660bda958c2b304ed49360aa829b24994abe3a0865306d94ab662d8c5306ce2f3a955cd391aa2159c61052a986661c42953c103011a428a952c89521ba0efa951c70d254303cc28b529f8336065c0174ae38bca2b8a94ec6a10d520c7294dc25b06bd486e0b3921a8aff15fc39b5299855a0a4294bc6670ea5425e0b0909684a7094c13942d586b60b541e552958daa0bea949cdcb1f660b747eb470b81d603cc26547078e161c1c35e48d990b21f52462c73511b10b5e35d82d505ae2312948d06300fa1a243ad528f893e16e2946c2b304f54a2e0148276a5131b8c342870ea50f1574261855a8e330d1438bc7190d421c5a461c64711854a161a5874f0f654a0e0b2814691b3170425588d8a50314b42c1527f81ae0ca404e927d947a208293dc2b504f549e643984dea4ef16343ab527585820ef2824c405209149ce1d6875aa4e30d64093838084df0bf417c826f059a00ba937c19d24db14b48be46918eda1a42935c10d19e929369358a4d0b8e2942935c5c50b962962934c689003201f2933c5170d0a11fa932c06500ce0e94929811ea4c70d9c13351d588fa11e483e91d4a4c3059492fc145021b04340858736a2a7126c37a9152a4bb119c3e5c86d0f95496e167828f0dde0c6292cc6a10d5e132a268c66f0d15132626886a70991495e1ad82d507a1495608d83a324a720fc3ea5233890210f408e923308a1205632f828488db197c142846d10da2052928c7ff0505493e01880d90f4113e633284f908f5493606a8031008a03e4925d20d0f51492635486bb0999491e0b780e323d549161be81308a0b21b43f144ff89fe1412921d22510011efe22888530f7d49060768516a47f04dc0078282a47b48cc08e5127893e449a91dc6f3247310643c652378d421abc26652358ba6156a8a9c6d522a548ce42987d6a46301e428b522f8ce6114a916c4870f5948ae25884bf0d7948a60ac80f90ace04ea913c54d0e6d48963ff8284a447043c39b522181f2047290fc25704ed2026032806100ce099c40487d50f7a487608d80090139485e03280610016003c90b521b8afa051290cc5610b41485e04e91cd0239485607d811ca42713a42c08478a42322e4907c7db241b1f3c08e520b8b4a1fa2904c009013d481e40487d4a40b0e441278286a40710fc22e51fb810247ea900ca3d0f8547fe08d8b63027147f604080b6a3f702d48fc87c28fd303fc0c381390fba1fa28fcca3d013d47de04580e1019147d625286090b8147ce1588276a3e304bc8f7c381070a47b61598274a3d700fc03e4b1d8b96171c58e51e98a5a16128f3c51f0a362c7a802d0051ffa18ac7c051e581fe04da8f1c08701691a0e3d588590d0547868828584a3bf117426551dd849e099a20bc2ed04e90d3e20b85b322d109861a7826106e1476e28d8548a3b3058c0a351d782362d8e3e787da882f105c2eb81d916c62d428eac6ed0d79474e0f78e1086df20ac1b751d1869646ba8e7c3671b4544de39d9136a39b1eec3e951cba2260f2a8e4c1090285105e2eb8416a3731bb423b866aa36f0fa482751b384ca1d0432b51ad8d3a0f1220bc1d90b46105a8cdc3f30ef545ee16382f8a2eb0b1c18e5153858e1af28a8c0d50145430e0bf83c2a11309941b6507b8a3a16aa834c3ed06aa45ea348c3552226422220bc5c321921a4450e8b51082e2bdc1ff835102fe41a45b3907b0b5a1a7434a88bd2082418283dc35107fe46da20bc69122a62d44864841716ce1d8c50e85c322e62a948a891b88d231a448d99069a2a6438a819c83b07512d8e3489153082e46ca466c3e706aa40ca348c79122a61a448718a1e8d23170c864906520f62be434885d3165d1a461ff88cd14d205fc4e589c70ebe))) (q (q (ReplayFast.packedGroup 6 0x462a90bc08f1de6120c9d1411f811e3bcc2418ef5023e1fdc51e80a91d4201849b7465b83ba4c8a054c08f1de6120c77a84ad015214dc0478ef3090a3bdc2a685551ca6196c76584871dfa019403387511dca0d9c8ead223024522c631c8eb68cb7023c77984831dea12e46c384851dee121c77e82b500ca01840338c0f18161d4439b8ee504ae487c13a836105b21efc41c83a88153023c77984871dfa120c77a84851dee018425b80a909720ad422e8d87004200ac01684b504ea0b6445880a30f7220ec32d48b182e203c48f546758c5a3bea054cecb011e3bcc2418ef5097212d422e802b1b0e023c77984871dfa121477b806500c2019c05487b91076196c0d28e530ea20bf4772465b890e3bf42428ef700ca019c0eb816d02620d843a883a91dc902a66078c0b01464e1c16e8de5061a3b52047c08f0a6e480a047c08f087e02a477e84931dee4d4c77d84b50aa3187c77c40a9811e02a408fc4b91b0d02a6047811f1d4202a4765806100ce020c04f87b90f6a203c3e084f92122196c3338ecf049e0a1227cc4d309d213b477d93a71bc9139615c90de823f047c729843f011e302c60784e51dee124c77e84b709d6040c028803f095a48da272c5552405047e047811f096a3be208fc4e51b0e13e477e84931dee154404780a91d96014401f806500c2019c08f8eb702e2475440692490f721f4408e8123001e0d9c77288b120ee3b5476792170cea0a12924d387013e379403f84ed041203228eac06500c228f43e7811d024600241b3809d1dca0b744588ed4823f13e477e84931dee10fc0479353023d154621f808f26a63bec0788eb708ba15443108ef889f34754047843f00a200fc6078c0b09d613e425b92378d7a025c913c2cf005d4756256808e89d71994275847a89f3303c605811089cb12e4047411f8c423bea047c43f1dea123c77b84911dfa02a47658051007e303c60584e5098612cc26292030a6e1554913808f01ee044408f933f03a1047e7508e5300ca019c6078c0b055e0aec7678ee5049e0d9c08f87cd0faa1f043ff933507163bbc4378de509f2462e18886bc90df01840338087050a02dc32d84d308f5023e028886f011e462a437c59923a9139627292028b370d5c01744e58152361c77a848f1dee3b2c01f85551ca614dc2488efd091e3bdc03280610ea23b941b381230fa61eec9c380a31bca0b7476a80e50572167c83740a9887e014401f8c0f181602a42728ef5091e124477b8efd056a1174913855104ae4d7491b924904ea127436a86bc89cb10fc22e843f096e02a46c3803f181e302c29b859b10de139428793a91dfa124c77b85552742394a9d4c2b527521a2a437d0910b3610fc25b8051007e303c60584ad27523bf42498ef7244e095c0178359211e487c4379230a75310fc028803f056a199435e825526ba00ba2cdc4b70152303c60580252752456c84893ab059a0be407982b10036166c77b84931dfa12b433286bca75700fc848827520fe48c415a886ea75302a46c38061181e302c26984eb09d213b427286bd1df6379404b8ea103ee47ea9d3c1f701694e86028806500c2303c60584d309d613b427286bd1bca095404093a10f9a4e963e080b6815302a49d1c4b91de902a621f845d00a200fc6078c0b091e124477b8efd056a4d74913825704ea02a401753a1a42a047475080f7012e00ba9cfc03d096a03c4778848d09023bf49ac8ef2a73b1b9c24d939b8d9a1af2633c16318cd106637984190f114e660cc819521454126366849b061a243218fc64f0c9a1cc423d8582862f0c7c35883168fe71fcc824539786aa0f8c82647f38fe623c483053958d0a1d6a9c9c64f08b94e46071912ea71f14b430185b8a6b70ce487349698c0a25a2907c0f9241d1356244843d09aa4d6a910c14d24414e3651e936e962f194c58b538b8f5a1f14059446d8192134c236538781024e1a9c4c2af0ea94e1e066809ea28b45143f0536d89aa4db29c2c7d302354e0e24687aea703093c1414017803a005c0b6807ca693021c9a4537f83ea4d22966c22725994df627b821523ed4dee4368068861f0c3c35e52538236488e92983a885fb0d9c1d442f385e61aa417e41118222488a9bcc08123f301848fc535d8046007400b802900561174857935d04ed4dde282846aa67f05c499f537588d64cec22a520d8cce0a42443c597241a221a9b9c11b211a08f29b8c1710b414dbe041809ea6db120c233536b857601f29b4c5cf26cf149c2df5365882218629b1c4f122654d860a882a7026e0e9c988c83f0fc1483e0a6920f2621472610391c8a6bf020406680b4a6bb0d6439b535b8ad2119a9acc2b520dd4d5e0808144920f149c2dd4903920e240c03e522d809248b29aac017003a01f29a0c25706bd006e00a801b00f9487610e93408f7f28f490e4011802200243df809ea6a713a42bc8478a2ab012421e9154a42f019c16e921704d2201440387b90fa60274004811c86e70dcc13b437582620dd439b535183ce4b829a7c15524294d062bd9340a69b13640f580b484a70aa4129534b8ff208f29a4c4d701694d1e0f791e2a49700cc9255345887a197c2345343810202721a1c6cf06854d060b391c8a67f00e4074807c89cf139c27986bca67b120421e846708a24cee42688648c17182c473430d86060c3435e53398ace) (ReplayFast.packedGroup 6 0xf401d8384828705840a14e219eca3b5c0f18e20a7af17d481d469b8eca210c34d53d5818e243283ac76b0dd241d281fd03f067d4f4e28a9076a7a31ba485d52478dd2491a824d04900d54f3e301878aa79b180c3c3469b8d36231a9e5c1930ce94f2624f85d1244f45f486585330a6a489c35e484b909641ea9e3c50f0936132a9e1c33324730b1c85a51d781f205348eb50eb8b8a4f0a379c799029a43aa307c6f30c1e48e29e2c19107994f0e2ee903aa78319c48dc53bf833a41a244bc6470dbe125444b53bd82361e743e9457f80a244142bf8112a2931acc39b511386aa444c8a453a18b361cda392c51b27411a6e34d872507794eee3298452a773172483d52eb8b924baa8a4c35522914ede20a83ce88e711cc33553af8b1a4eba9dac1ef1c854ece02780510cdd4dfe28e937ea76344bc18e51d7a3ae04da2a5c033006e152a9d0c64727414486015802d2241489e1699226a75f04542a453ad8a5a1cda9d5c69d07854ea637a84a50d794e9e22e84c8a74721142d7869911914e863a588c8a73f040c09853858eca223c44a88c921ba1a6c1e2537f892a16ba9bccfa71c3a07ec7625365807a00e4179535d8056068a9a6c111034541ce3669072a2ef3dbc78c81f31d653b067078eb703f63e1270cce191d8207ec7d24f799ef23bec0f58de49ef3079c0f18e388efb1df47bc8eb503f638323bec77d1dda07ac6f143eb87d645da9a4c1eb1bc1231616883ce85af0b5c46283d0896712cc26286bca68b1ecc44d53438d421abc2634e379c6e3e0c0f18ef8a673076c7b6533582da04c223ac05108ea00ba996c67316c94c6618c83170dea44ba985ce2b09ba3f8a975c51d0b5d4ba6026804b0469421e39a83c70b7d33d68438cf50b154a8e0638232a1731bd485c529585a210541e9528386821b3c38a527595720ffc50141438202050a933d283028e05841c046578d8a1ce432b45bda4ce4a7c2dd85bd0a6a12ac01752678a6612a42dc5263893e02bc36a84cea4ab1cd42dc42cb8d9e0b2c17a52498eca4baa923c2c70d9e1af28f9c6d5252a47cc17c5245869a0f5c93a51cb8eda472a454c647115148de1159364910f05644435155890245521bac16b06e9488e0ab9254a43f193493051a38ec2468a8e1c7612385444e3b69112a25b0144896521781a64dfa3f9c5fd0fe52b8e2ef8ae2912717e4449481186a2204202dc15700b5319e0268c66a41b055c99b51fd81a64d228fdc0d3269947e62469344a3bb054c99c51c181a64d0a8dec295261546960aa811ca2f703348fd507f8576491a40ac29b10293bf614f9262869f17641a74ef787ca4702128c64b04a11ec632587b086e70acc1b94ef3855e4832778c29523b938c63519318844308849964d1982d64912461c6df1185303e06691fc882f0ac420b48b987ea46922ffc5ff237922c60a688b8903f034419592e9103d02ae35280aa90df00f483f4811858210041de477d83c6079c718459b86b2166a120c33322f508fe120823f00f919d624f85d10b7915461fb88b689f30adc68c447f856209ca225c66708f510ee07384f1044244ba196c15f0f59023e35886bb0a0d016e1b3812280af016c0478ef1091a3bf42458ef700ae3a842408ef3065a06ac75b86750af216cc23f86130c2219941118788865b023c778848d1dfa122c77b84891dea016c2408ef31df21df4196843b01e222c221dd2a30a2e4c9c38489b708850cb602880ed0a2e499c25f859d24d1016e0478ef109023bcc2448ef509d23bec02d862d1d6d016e0478ef109123bd42408ef309d23bec02b8ea10c3e06ac77c4057811e3bc42458ef709023bcc2468efd09123bd402b8e5300b6047c77d832d037a1542196ceb7011e3bc42448ef5091a3bf42408ef309163bdc02d8675023f13a42bc926680af015c02dc08f1de2122477a806500c203c407680e71d6e361c6f281dd26f21fdc11e4057811e3bc42448ef500c2047c75b80570fa61eec9b786391b0e12f477c4057823e3adc0478ef109123bd49a785451df2015c25e8d8680af023c778848d1dfa047c75b88111d960ad407d806502360d849a7844b09023bcc2448ef500c2016c02b806701064dbc8fc87b90f8620843cd84f9049a4a8c28b82731daa1bdc16c832c823f023c778848b1dee122477a8171023e3be421d8de5181e1f4c9cf88111d9510ee0478ef109163bdc0b884811de601440308087087601f499f803d1b0e3b2c40887d30f76027a408c08f1de2122c77b848d1dfa019499b87511dc910ee07d808f1de21204779848d1dfa019415a82bb055e3b2c7728ecf06ce093c9c2808700b6015c40887c70f3a10ec437411f811e3bc407d84811de6123477e84891dea019403080670a8a04743e687d30f8220946078de5010e13e408f4c0f904a023c77884811de6123477e84891dea018403384ed023f4a8c28b8ed501531bdc195408f80ca01840478ef3090a120c77b8ef501523a8408f85370aaa394c07d811d0fa61eec25c936f1b0d047e0478ef309063bd42438efd01523a842428ef700ca01840338c0f1816047c75b81710ea23b9425c8d87096a020c04f87b910760754082813123170d841d44eef8042117208fc08f1de6120c77a84b701523a840328c0f1816047c90b8d87020e07640f081dd03be3bec6f28eef01ce428427885170dd2)) (q (ReplayFast.packedGroup 6 0x1aac3518710a9cf0f7488452e3a5c6314aa72c1b9034a440a996d32d16bd538ea6f8a6b07ae3222a70c6a30ef5537e5af94dd84ca29aa8a3c0d7228d536e3a58662a2031ccc880549f8d661a8ca4f54cf8ca2193ca6754d9869a0f641b654d797ae150c66354d58d4606fc0e0877ea9a7070426354d18c9a01e43454ef1874a51e477854a98c9a52a2a67d29f219553360d78129038a440aa65c65105d653261588274a98f099453454c5869a1d0416082651eb2447c1b654c3993a194c69454c180124692a5fc2f9014b49c405290a2a97b19348258438a63f042498f54bb8c9a0abc345501fa976190431f901ea9773e8431d8f9a9daf1aa435887108d233b5c34854b981aa52de0aa823c86df0dbc3bb54b58b321d4aa59c68900f94a3e296928ea96314b489a488d8dce0144025849b111952be828895f20ca1e444b354ad8dd64ecaa55c6850cd54d6601e9358966717942ef8b32a26b0134028858a816b44d405a54a98c9e11eaa53c391050d46d608091b4879b0d541e654a58c76403aa11c21b266142a6474884311d620ac476881b220e1b1c160834d07ae1d0413291b3213e0b8c1b6948906e2196424682a52251181e29385cf0c0d17c62f8851f284642a41e288e927431a5c3c25149869a1cf4a0544ab8ed61acc25593a08b831dac8a485c0a9471d143c2516b8a3a45aaa50c4a70186141aa4fc0a7099d527646f949ba20e46ca34fc6450eca0b0434f5499856a09d2716c1dd1c59525e72981e31bb11c7e71681e31dc916b644588e50b5a16ac34a871f0f0952568e391b0a92706448b4503d881a40f2a48c08d005d4eb63b593aca91f00f401d8382a1ab43541e1472782fe430c39385aa8b63147c0bf85b0a8f7127c366947a84831b3c120548d898e072c265548b895e1c3a9c8c67121812c1e104939093f717ac58345f98bf227f42f889fa8bf317e42fe8b14a9130b9c06b82e2a883103ca2051db8b1e476aa43c1b5098d2266160889892d3127c2e88968a90b17dca4054838582100c1e05481a06e172484d547f8e921e12a3ec5c520f5151e28d8546a8f7174426345478b1e151aa3cc8071079417e3b0835120be427a8cbc5e1232d456628d858f22b151de2e88612a2b31d941a881350e9e45629b9c15526e551d63749072a8e71044484547188e2162a1e6c3e3079951be36693d095e74144579546d884a1c52a35c5d1208d181e25286070b7151a622d9262a8cf13bc35e53df87ea0d0485a4af586824f7a579caf30f22419457a54658b32184aa31c10928c302440d151f58a4e064c8fa545f8326429aa2ec4131211516e1918714a8b309741af545786961d0c463523f8a4a16642c2492f89fa24bc28047dd8fba203c91f5455810202caa29c03f0096039427c54518aee1cdaa27c63f202551361ae83d2a897143c26347eb8f3a1fac0c253b785a206449db54058d9a4a5439990e527a1461e8d883dd04ca501446e43ed87da04bc8c3517f85a245faa24c51f0bde0cfaa23c449022a157aa22c0f92495490e14a9242a7b31ccc9ec53d18eda4f429ddc48d277541ce3b59072a6c708549b15217810e485a2fdc7470bf5460e2e89182a78b10349e253c78d9a4f1a8d9c6c7236541fe025907e86e7095c1b9446d853611b28a3c035228d50ee1d5943aa8870fd41978438a05f090c8175425865e5092a20c243085d446e36391b304ca446aa1fc6cd0e2146fe1fa91bea87b0a4c142502f881e40baa1dc2b5070d5036364940ca8730f5c535543787fe0f12a1ac0c720b550ce0868140a5af222c87551ff87fe4b5a8d6c0f923fd42a642190a9235950c63e89220a5fb085c97e52a98d9e1ba4954542f8486103c30692a2a85b0354862542b85be49fa93ed27d0651241e2e78906a35b46b42d853a98ed612949d485bf032e428a81fc6af099d17d6a0e85f5207d50a609a8a54a84f11242af5425858e0bd28bac0c7081e0cbc37a91748317173c0c55423a1ba23c442487a50a3e17c43c286950b6150862078318a487093c921826a8bab1b2c2ea50c18dce4302a0fc6cb0e45507637085f50f0917ee37085fb0f09506e163831aa8331a9c3578710a82f1bbc3365415814e128426654138d720c72a03c34b280d504625285b8a8070d441e253a3803a500a96bc3510ec605fc9c293a325ad503e0858148a817502c1de540d87b6469ca05d0d50eed5026357831aa80f09f41cb52d385924b4aa02c82b06d9500e0378130a34717e48d185aaa80311c422353ff809a012c116436f86de23729fec60d018e4ff28e3c8dd11ae232444591c6a183143c86053fd88ee126c82d53fb862e0abc8a152d7a5ae0f129fcca3d01454fde34e869920be22f29c2c3ff06a205fc9c2469f8d8e1a7a9fac33900d54fce1a0806aa21f443c7ac53f186460e7421b53ef84ca46cc88cd11906e14b9e1a682c104ca0f0c9738370a7db100c92250bf867242fa34dc4030d364914349905e8d37100c2fe869b11d21e129f5c6bb0639466e365919aa7d3416444d4e3383d638ca9f3c6e90ed61b349e446f18f121e2c3788612a7cb0ce418b53e3a08e06ac82253e18ba24a3a9efc6cf05f14f161f393c4a4c7174493153dda0b2430a9edc0e301914f66437837e8317064c0c553cd8d961de20c5c60503150dde1bb8736a71f16e40db85c09ecb4e3c35793cc9daf) (ReplayFast.packedGroup 6 0x541c55747a3814a0d1c5e683d5298a1d5c3aa864d159a254456486ab0d462b4c3628739235e1c5428a8abf24d2229c70987a31572172c3bb4abf8ce225442878515156649a4461859d157d46be052879515a12f36a6287550eae254456486b50e661a8c326877b08722b4c0b88c39179a1a2a61cc6ab0d461c540789268979b0ad417a837f146e539c5394347814a0d1c215841d18ca53143aa8b4f0e1a190468b4347929e2544a6287330ca21d543ab8b4f05720d041a3807d04ea05b41bf8bdb14e502960528b87a98a0ce45a7c64d20961d52551c64d0ca20aac148419f833e013c5514b4b969e316a551c6ab0d6a10545c3819f8e664a52052c0a5081e067a052c6b50d565314052831b0a7326ec3aa40a5814a067ea6f8bcc814b02945a5819f0ebe1ad43558c8d07aa5314398864d0816537c97c83f1150228c45518a9f127627841a886c905821ce48d3940b108e21142e19107235e533c32a853915321124546817f0abe46d461c52f987ea02920cfcb4b033e02941f88aa8a5772fec0f78ba4a22b154c2d04b4b96960d2c1b0819f014a0f54a6286430c9a19441f383f515f62bcc578827914861d7c39e874d0d8a09946428c8f29be103c95d88d123664fbc3ab89bb0f66218464088dd07221ddc5ff853b02ce2b844a38146987333bc61c8313186533be01d86510c9e0244081802e8d831b0466dc6c516b92f3635586b5063226ec6904b4ba9be4aec05283f5033e336c1a586b50d5632341ea89bb06324f6420f8cef23222d2c88a80a5299e072c05286510c9e4a7ca6781c9179946460bf85e10b8e464288ac6a30c9a01dc00c868a979b19441b08279298a2f340e7817f0ba22d2a677c9db2a0e285a5a5ca5b2a0e2d2a66dcb5f2a0e29aa5dac2c128152d6682c88d0967b52cca7449bb8c9a194440fc2af0521067e1fb80a58d4626ec0528cef0ef6531466d9439103e067c88a9398833f53140cf8cdb287224ec9cc419f8e661ad41e88cdb28721934a47837f0702067c6e18b58903f531466d94390e662cf4605881f291e0e048da810103b2083c11290a318c22ed403f815b208b033c5f0d4e30165207e40f8b3d1816531466d8a81081e46d44f08be102ae4be4660938901b6034406b8c61176a2e0c0b191d923ee54340848c37208a52fa9c4d4c519b6207c59e8c0b25f233041518aa92712208c3ca832aa713531466d92f919820a8c20791b517c240ce0ab9032a5f32a7ca628425067252f4a8e8aa6967b531466d864d0ca20e4465493890521207ea628cdb28721934328839f07424be4654829106260c146e1807b055e2ed46608c8917b6344ca878c0b103e30dc9538b8305ba020493f481f810e07bc40f86731679543e080950ca5f3531466d83a106c219441c88c0b2a1e543403d816104ee4be2a87c361298a336c08092f925aa344c32f8cf929e21d62a86c14103b2086c1078225186e31845da80cf2646538e3e094e18fea08f2a1cc04d009e538a052c0a529c250e40578e30a97f05fc54c54398e6645bc884d0f515f650e455440a5a98a1ccc1bf9109014950866008c250cbe304a9ecc6ab0d6a5082052d4c50e660dfc32880a529324aeea628754814b531435a86a3065e029417c4c33985a2fe41c88c32814b1ccca4780a4a21319346e186ab0d6a1944038804b04ea0cbc18d4b4fa57631524ddc64d29c22d94a628733297e336c677840f13762d3c1c093d916b346d4a714b4f8c9a29945ac865104f2442455149bb8c9a286ca628cdb0e6645bc57989bb137a1aac35a86a30ca2193c19782f505f2370c654831b072247dc0458c0b005e46d40848381186e09dc0bf807b169e41140a354bf8c9a1ccc8b78af3137626f4a6286b50d460f6c1ec8a6515460cbca5f54e398160e4465454df91aa5316a8686b50e661a8ca90877b298a344ca71842107960eb49808ca3065e537aa71c3ad2a1a5314a908d130d461dec35a87332562328c17a916f29bd5316a87951f075a1ccca9086b508420f2c19186a30ef60e7498094e32a462d7457c8aa7065e0f64a628a68aa471a8ca868722aa3f543c35195210ef65454a8686ab0d6a1944388952307660eb4a8f8277154e2be417a83d9298e3222a87c6a32a421dec3ca950eaa435454a905523aa1e2d9aa90c6ab0d6a109c20d8318aa3f1aac35a873322de102c2138318a6434c845fa551d8ce6344aa8cd51918d9546e24384851aa9546662a865f18fd545e24684931a4d545632686512531544e6918653192954465c48b8f0a862db294ac19f2529543e326932ca59f4b3c5e752e38ef6070c3bc41a1a5c631fa0cfc19f0342428aa6bd4d7199d531e5ae94c7154d4e6635a87332731538e5548afb065e538aa85c64d2a1554363a8864d0ca20aec14886ab0d6a1a8c1da950d0842106c2118c8d06361dec96080e724d244eaa86c64d0ca20aec14886ab0d6a0c64a85c33922755406a808c56aa1332cc31f8c54aa0f46cc9f49244aa0b246c48e94b2a9931944a64550398ae0b6c6305151947a4542a6fd0f529be2aa287ad0f507ba0f6c54055018c7e333aa7fcb7518ae0b7462954fd97f22e840f18c26a7334e641e854fb853e0a8c64154f988921572a7bc6ab0d461c52a7ac64119f953ce69b86371a6553c6326864f0afa11f2a77cc810ca632b2a76c5b30c2d53ae2aa9392a9d3)))) (q (q (q (ReplayFast.packedGroup 6 0x4b2408d814d18ce3042964c651082e324c1b594bc8cb730f407d80a90f9e31a40aa811b06c24ac4649836b19e6196c878c427198d196e6348155187a00cc06d87ad0f8a43c432d8bb6a25b545465650f1806631a40aa80db187a00e423081150e621ccc328864f0096022c0178113259a34ac0f090c488c34b4423095150d561ad4211831893eb194416c82dd23da324a230c9f5176e11845c480a9147a4e1a230c9f5176e54546568221008e11840198651082e324c14a90f1036630f404381bf18d205540ee938aa1e3194420b8c9301521f3c679836b0d661a8c26381b5038230f463480fb271127d605482210f9e012c8968c9313ea31a40aa90f10072022c85180f7245233cc95dc36b023548a635986a30396131a878d515195a02a44018221225a324c5c490f1233f109c679512d80960adc0548a3d0ca200f49588275082e0d8416c8b890f7e4c0c0a68c3d263e30424fac0a9100654546568c93291e2e244fa8cf321e30b848de49f5971202a41108a3d03524dbc61e42219a4a036406e8b89291e31a2054d515195a02a4608814d297e00cc02387db106e1ea44fa82211a4927d606f80dd198e10b4634422184422e2401c8cad015230440a694bf0066011c3ed88370f52045439887330e5619344fa8d2725ba44b46919229072a34542108cc701b603446348bb70096022c0d3930c93eb32b40548c11029a52fc01980470fb620dc3d481150e6205cc4fa85610b4212f42af49f581f2053409d83951a2a1084a628cc6906f3044326864f08c21e0c3a88d2f090e348c23d847d09d213b42b08d2b176e07ec45847838e661cac32688371a4d088665680a918220534a5f804700661ccc395864d0f0608840b9816f1a4e31a406a87a908c220de24292dd25751e0e3e180cb0f52118407380f1176e31a40f1945488c34b246924221995a02a4608814d297e03e402380330d561ad43c18cc7063220dc5db80d70f521f6c399872b0c9a088409c856128f244b46958d230456120c23184611a4a13c44fa422181ae20841108d2b03e6079c61e8c69035233cc16f8328906f035c3e1945503f207ec68a82211a551e0e0548c110f861e0c5db80cd28aa07e42108d148f0743c465680a918220534a5f8047101a1f6c019839505064c4c12781f103fa324c61e8d2b007a467c21d88370f5102a63c18d150152108466340a98f063454a628cad052e011c410803329a631a40aa80a90f51534e3c184231a29531606d842318d102a6326951f1a5e02a489d52c9891e4bdc3a88d268f071e0c35586b507fa0c623c1c3fd0d561e0c3c480a48f070ff4656880d0d6a1ccc326864f0f0634ac216842718d20f2ca5f92c92a16484c6978d230cbe0a242008af2a97f0a5c14d92e3a5c6331a110c22108462edc0f18c688443108c63480db03b61ea461e843b1a4a0884a8754798ac21934327856908fa348a97ac2b725e719343288290a5df011c14d87a8a33f0acc8cf92e3aa1634ba8cfd2f3090e03cca6950f7a1ee0e2c2128d14a1ef0e7487b8754874b0e94a3c8266a1ef0ae487b807500de43e287bc6ab0d6619348258a2b0e1a012c0288d25176e140487b8d22945703bc351864d20964b8c934483781b23492001c299008e1944977803b1456467c97a94c518d203bc0b494bf074a20dc41e87ff0506000c12787af19260ac420b8b89019a2edc025807ca98b4bbc8cf92f514560a640238651074e20dc41e87ff0506000c12787af1926035420b8b88a5eb00ec1ce815b02a231a460880ef009a0fcc5a7519f94564bbc01d8299008e1acc35a865107220e2c6088d15009a04048da90a3298a0764112821b013231a45db8c3d082e056ca91932325ea467a515c39d0eaa0e7497794e918220e4403280610d561acc326904b0eae1c340b68d2529ce120c1b08d2329be52a495f8a2aa9d300ec02681612a3e34bc27295250ead4bbe1ce864d2a1a53a41c88c1125de547c697904b0eae1c34a92d4f11a4a543e2418d22a5df0e74a8694e907163454a878c692a462f94649836702ae4bbc14c80472125548e0678309176d547ea8b84872a3b53c4691550f873a5434a748be519260d9c0ab8299298a03dc929550d8e66532c1c09300a9d32f940ab82991926093c1b382830ffe20dc1d254e785324c04649824f05061ffc41b94e718d252fca748be502ae0e92a74d30129ce538c63454e782b6324c1278299050653963ff8837074d52fe1b0930119260d9ca5f54e38d661a8c0dc81bd09994a560d281012529537e6928299008e0e9441b883d0ffe0a0c001824f0f5e324c241803d0562534e8378d22a98b0e441c58c111a2a058c1078140a97f0d8c5f281bb19e552f60df8cf2a91f1acc35194d2a5f34be41c88299074d4be61c88299008e1ccc395864d106e20f43ec87ff235e0a24001800f027604dc2b081e703c6076c6958bb7187a10ec69280dd25f21ebaa1cd02925622f941b0938982aa046a97cc463257744b46915295809a440a8d7c29907220a0a5e6c18f21452e1e3c180a4959b033c06d8bac957f00eca724539aa2a14e24a8d4bb0ea9229e95d81db03ba2e723d1c6ab0d6a012c027832087e71d543ab816d296502965c380a4868f1e5456940a5814a0ff4a6286ab0d6a14e418c40a5814a2b24a6283470eaa19c45e687a307f60fcc1f48a3714e6) (ReplayFast.packedGroup 6 0x265e00380a90af63044380800317ca202635986a31011242e01d949f21451e0e58e8b290b8a2d32003c90b00062f940b680068cb718cc634400780062f943c1814318221c0401d8997299e432c0d781ad034a16846798b8918d204bc003865b1c6223ca4cbc0a9257e348c29c8cad00062f943c1814318221c0469486ab0d661ad4351864d0c2616844dd804b0a021de44cb865f1a5e27d695b870d1919265e4cb85c7137126ee0018be50252000c5f28783028630443808d29015218e431a8c691a4a4d8c55f490b80062f943c1814318221c0435986a312162024634490b80062f943c1814318221c044858d268e03000c5f281b1037a30f4634865b0e011e0e0018be50f06213e0b093568f07304442787831879242e3198d28909f02a40018be50076040c0c782230f46428a3c1c00317ca1acc3518783037a20260dc84ce8ff3012c8e2478398d207648de8701829e000c5f281c9038e33cc5c480d5000e3374982465b80062f940ed81e3187a02345db448f8202428a1f0c6b30d46512a177c151072253948d74221844e161a054c6b30d4602a42678d2b015234a40018be50372188463440a99a56000c5f281bd0c5a31a2046c04b19dd003e326864f08f9001e16c82e105be324ca648cc68007000c0548ce1022a0a8c14f8cc72a1a324a001c003015233840ab8007182203e40078b8905de046c110808c85df02a4670865106c20d9c1b28c9319e60bbc13c400f800e304407c8045000634940548ce102ae0454019865101b2023408d836106ce324ca8692d504f2331c69792f7001d023607c80451a4a02a467081570066193432787cd0fa61f643d792f70906348c23e856102760e444dd8cac800f000c69280a919c2055c019804d07c2123c3e9865b000e2edc02187a9147a02346498367241a046c61e80f70e02099e328864f00725242046c0031a4a196c01983e1015233840ab8007176e010c3d48a3d091e1f4c02686510c9e00f41338361023603dc07d802f187a0234380d3871711099e05481152a1a331c0218ce102ae00cc32892d504f234bc007c2d90e01001e0018d250cb6123c3e983e1009a02a46708157006619443c18cc7000e324c01e931f187a03ec08d836106ca423c96a827919e632b469782d905de4bbc5c48a3d0139001e24787d30f06331c0018d250cb60f8402680a919c2055c0198367241a046c61e8007001e4c7c3d4803910062e2416e82668f0701340548ce102ae0454a868c9306ce483408d8c3d01ee1e0c98f465b8152338406f80d301ba331c5db8c6921ee196a247c0030442123a32dc3071959123e01980031a4a0f840548ce102ae1ebc0218bb70092348c326864f08f653c427b8d270c4634aa1f0c48f090654746934003800630f407d80a919c2196c1b083e102ae494a32dc003187a03ec0548ce102ae196c08d87d5107e0f840548ce102ae0ea204ec08301ae027232dc003187a02a467083e102ae045401987310e661cac32686510c9e0d9c1b28c9319e600f4a8692d5003e09e484782ef198e34bc16c8cad1712035c02393030f721eb4916951f1a464b948914003800631a435986a3106e000c0d38c68800702a46708157022a000c06d80d5019e331c5c48bb72a1a00e40d9804b08764c7c5ed8d2b182251e40f391ac800702a467083e102ae1944001836106ce0d946498cf3007a007c13c908f05de0b646568b890cb6027403f90a302124be4608465b8f7a209c4fa43e18c9a0a4c15382a31a5e331c386868a800702a467081570ff208f49648d1520661ee442788230cb60f84182800319590f8605481150e660e0c6498ce102ae1cc46638dc30f7e2e240da81b31a52157c67982db07c2172c51347bf80660b7404e87bf1216002c40487a89b871ad435182f703660bd232dc0a9022a1944a868cc70cb602a408a950d19c2055c01987330ca20e046e183a3244620f4003800901f21ebc0d98c112a3e2e24697809d05b252626e1c03d0d561ad43268dc3195a0e44608804d263e0c6a819c0a9206633823fcc0a919c2055c08a87f90ff620ec41284611926543466382a3231627d60548ce1022a543466382a30ca2196e13c82d9065111863fc883b05fb055c14f82fc815302a451e87cf08c2196c66390f118d244b44fa8b89036a46f2964c1ed03d234ac21d8bb6a37b18e4694519f89a6119a896c65b198e43c463481550066208c06d863f0c5a349c6958751257e34bc69182a5245927d606d89f5013a0024a1c8c93053a0ca2878c4610d661a8c0d388378356133a32dc65b0d561ad497a84210641196e32d846101521f3c0258091085a31a40aa811b01ee03e48518c110f0701d410c81408cb70d849588c9306d6467a230c65b18d202a451e8c3d08c22e243c1842d198d1e0e06b89f52605196e61e8461171202a451e8155260a4b444fa90f119e5118661e80fb225a02a43e791bd18d2055408d83612562324c230865b053a0a84971446188c2193432780610f061d44697951f090e304441b8d230fbe11ec3e384d309da4d1c5db478381da00e469395170f06121469781651a460aec837512d808e44b28ded2c9198e46f4a5e92d181f602a43e7811b06c20dac9588c92a37b05bc23080ed007202a4401814d182241dc6338cad0566324c0df8cf305b646f2964c461007203ec05487cf056e)) (q (ReplayFast.packedGroup 6 0x134c01f86ab0d6a1944a7581710a2e10943868751104e4f7c29c910129320e9403e829300b644bc0ea841f0631016e5cd8b6b17622eb45d4815700b60d9c06b91cd0f7d0e96026804b173a2e6c5b58bb117562eb45d4814d07220d9c14f824f05ba0e92413c613007e134c25a94eb01e2145c212875102e24e4c29b81d929660134025804f173a2e6c5d88a251755109635586a3084a1c42380c4f90ea910960b8892b068a10ac21288268c27134c05b82170a1b1a8c96186b3099a1d54286817101d200fc83b86ab0d6a514c30942178d464b0c35984cd0d561ad43268217209652ec2868613a3ee084c18c450d977618d45e04217a7261a8c96186b3099a03a40b8803f0d56184ca598787224e0134025890b178902de398939329c648d2003c003016e143400193930006085ca718731000e48d2212c6ab084a1e222abc2972855001e32684d32122001c380803f0d661a8c96184cd034e1cc439984d30d6616fc2ab81130d4619443279415005e222402786ab0d6a4bf2444c4d328c9184e39886a30d664b0c26681a70b7e1aac879946d1211085e00182170c25209e48980a48c271cc425a855b0c2603c42698517097222244134a4588020292512c391241d263e0a691ac911322243d1491380e21ccc35186510efe0e0413b8bdb122524ae35586a30ea210b438849138f2224da444c6ab0d6a109464648278dee1cc42ad81710a6e02c401f86b50e661cac328807d22460a4c1a281a927be47c413c8cc7084614e45ed882716de2db45bf8b7b01f221e61c89222904f03349c387b90f7a1f44413887906562f5a43cd2210246055c603461381e2134c28b8171097212d401f8c6705264c7402686f702e219342699091007e1aac35987310b7e155c2cb80cd270e1ef441381d5068a107c3c680a50bd20cac6694597971613745ca455784222bf210bc003097202c401f9295000653ac32684d3212212e425a82170ac61acc39885b90b0e02c43288abf037604bc038898d131e38c413b892b0bba244c1328c9e842f53ac32690910e62161c25a86ab0d6606942df86110c26085c3c4450d8c9a134c8488c6d09ae13746388c7b09722dd49c387b90fa24e4c29b84b50e6214345e7855b039e488490e8bfa8a1b222425c93930a6e00fca758c75090a14345fd856702a6165a286c129025a02c4026931d220502de001864d016e143463690910aae12d425c84e918ee2dd463d917b03f62feca78861b18e9155e901864d11b6424405886ab0d6631c428192bf0b0231d45fd8557098618bc63b45578a6e1acc3518b75099a4e1c2ab87b928622f3a286c0030a1a12e443c8c3d171521e69c984b9096a02c401f864d11b621e402887310e661cac88181290ab653c489148798e62069443bc5990ab519de0c68bcc8a1b02c400186ab0d661cc4326864f08ba143484894e318d11436001850d01621acc35585010d6a1ccc3288b8929c645b458e8be72932069c0df94d5192a41b467c83d114491436a718a7501621aac35987310d6a1ccc3268ce10a0234f45f38bb70382069c05781bf29aa16fc6208cf907a219dc2868b0b15e60f6c5234677961229141ed8ad48a1b00cc24880d3008619cc33b850d10f221dc0a681590f82304c69a91e303b207dc57e8d3899c31aac35987310c9a42449018c698a064afc91a4a7581621aac35987310c9a34cc84888db2406140c29b92bf0b023054a718be9250e48845c687d30f764e1a05bc00314ea31a405b86ab01621ad46568cc715460c82663c0b10d561ad418e4cad88461d52649c7c1181d081e0b18109040e05023f4c14d2889169640987c8865b16942b487e8824307d42128b84816f117c05b80cd01a20cb425c870d16f902de327845d08be1cc435a86a30ca204843dc87c5270e0cb425a84b90e1a2df405b808716e606940d4855b05f22e0c3a8949917b641ac5bc432d8162324a090c7d10c9e117429b845f01621cc435a86a30ca232b419680090102021c64984b509722dcc0d281a90ab62db417c8751024252645ed432d8162117c6568043016e1f243e18827147a027c64984b916fa0cb437b832b0a720a5c5bd432d8fa2193c22e85370c9a1a2c89d8293056a2dfc5bc803500b60cb45b694eb171d324e35586b30a022e3426186b30d6a1ccc328916d034e53540df81b92932324a656c6ab0d661ad439986510e1a2e2458e916d034e53540df81b90a02105c649c3d1070a33f45f48a25192d1c36326870c865b12141964c6998e212e45ba8c3d8102033404f93a50f691c36386904a94eb000c284863514ea31dc96192c094eb18d453a800298230f6c3bb4a758d66117c35580b10a12140453a8bb697cb0a4465d4bb7963a2e262e9939294eb1acc35a87330ca2069c0e094d5037e06e41e88d0917de45b48f7865104f23274512c36b14ea2a0c1ed8a24963b1acc35184cc957f04a455f4afd8af6184a513c38d26c126ee6ab8d370ad23072485c0a50e621934848858b21d22bf2380cd4909ae34e22b1d2ab0e02158c2b28c128e0334d42b48c1a8cb7058c8e440a9809a0424133400789b21374699400380062f940548d27000e06f431f8c68800f000c5f2865b0202001c05489971215196e60880a91a4e1c04694800317ca202432d49978e62013402885868153265c6348007015215ec60887012379) (ReplayFast.packedGroup 6 0x1ad435181c5024e330484783b919060bd453b8adb04ca28e2050c03900961cc48fb94cf09e213b48718cd30b1617e4052400798064b343168cd28007000c00380a10186250425c83a2818724ac00180c32586001c9c98537024628945c887d118921a8c35984cd12a20554083862d1aae10ec90e8bc103c63072523cc51179210ec6ae4a25800612e400380c3258624ac3208d4492a31fdc00180c3272614dc09180070f9e4d3c96189512442289425c8a470152305431b8c1c948f000c06192c3000e311431b8c48944b000c06192c3000e2e445b98b6f0c4248745ca4951947a1f3ca60809e8747028400380dd01b6333210bcbb9257e2f12050c0a10006030c96193930a6e001c091892b1722035410b8d3712a20e8c62442178006030c96180a117221a8c35984cd0c9a424410b92bf29e2134c5e08d57183a07ec8bd4951800e000c06192c3014224ac5c880d50d461acc266870d1ab6048c0aa8033090e25445e093870f7228f491692ef054e32d4a8a8ce692a3000c06192c30d461acc05084cd0e1a24ac6ad8b9102464e4c29b8007007e012c183931f196a493460e492b8c72001a3e8c0d507474d3c18fd1cd26dd048e00180c3258653ac003863917dd028600180c3258653ac00384b9125602840d980030972030c9c985372586001c0918a250c6e18ac5e08c491aae4d3c95f87cd29e61f0418f4123800e055405081b301d6000c25c80c3272614dc96194eb007e1cc4399804b01160c1c85180f70226059ca78807d0fa253cc14982b90246492c24184871a99048e00381550006030c9c98537009600fc04590a301ee04743ea883f28a6194420b84b901ba0e8c64b836719c502860758651082e000c25c80c3007e2544050945309f21acc35580510a02013c020804d000e05a40aa8003018653ac399838525861934a798123192e33f45dd8c1506d6078c8d6893308ca2492091c00301864e4c29b92c3000e18dc2418c9d183a32d414a87e88143001c4a881550006030ca758651082e02849c9853725862f6c09187d30faa20fc1d18a250c6e18ac64e8ce71aae0a7c95f8d370092120c3d74a25800e000c06184b9258618e46a243a3800612e4003805f01ba05a46718307074632c41c583091a2d254600180c329d612e4961800712572fbc31b8be88187000c06184b5257a001a489d5150fa1209e07d924a8f6f1edc05146138a2a5342247c2bb23d51096026848e863f07748fe40c3800e000c06184b925b1030e21280070d661a8c266870d0186333c3198cd08187000c327873108ba156c094812d007e030c001803f084a193c398845d0ab604b48c492d50d461acc26688270c26001c38689410c9a4b7444488db063e326c16e890ba4fa028a413c70d0c9a0a4ca7d829d052e1a2c64293d319010c7e18f82dd0c66327218fd2df119e121418f46139226001a212c003007e1cc430984b92726156c09681290186109218fc6331a6d030e3278651009a00bc98e8141028a440c0618227063d1096001861327261cc42ad9189097200fc35a8651104e02c42128279003e53348f94425800e193400192dd11b6242c44492df0972244c00184b9084a001c067864d0ca24e1c3dc87ad05262f92413c0030c264e4c398855b025204b400380030972193496e88db1216244c413800701aa00c4326800325ba236c96f864f097200fc328804b01ce00bc03e807f052624aa4a0c0db01aa2df2495c8890f5228f404f8913971e18cc5c8490baa3634d42498d3c911305740a78c1a904f2efc3198bc08fa301240238cae8c274b640034425806a00c45bc416981ba4c6a050c033006a2f4a02dcc6518a60c1c62a824f01ee2f3c398873317f6044c1ca81b324a231843e692ba800f001c001805b174a012c0b484b50972039c63b84250142184c3e8803f0d6a1a8c95987548fa3194413a82b30ea902860b48425097212d462987d1014253fca298754814353ac5e793930a6e2dd401f88270fa61eec40380a30142035c0058c571dfa514c62d4827979e012c9108bfb263e073a3e8c169096a1efe3098c76884b12d463b84250c2718c463a450d8576420a212c4b90e1a10945ba8c5701ae4e4c29b94eb0ea22f3c62d815701461ee43e8812306c24b5495644258ca20b64a4c94fe82d331c496092c30c6a31da05bc6fd2569016e001803f0c9a02dca7592c3272605c402d816901e216643aa88db20ee10943aa86ab0c9a418c216842300962eb43c48bc917722eac37f9316842f13b4848416980b61a8c96186b3099a03a49c9803f0d5619342cc87550a1a236c280804b20c5016e9619393007e1aac35987310d6a1a8c326805b042e13342cc88db0a02012c04593a920ca24ba02dc751258653ac38684b901e24e4c29b92cb02e205a401f86b50e661a8c32685990c264adc3458951299e0a4c15a838305ee016c9b187bf041a47623dfc7bf1842187c60e47bf8f7e209c673861f19d1209e3558787014a209c3c98b32904f0e440a88bf1172a334c64f836701f249948a347bf996a187c65b46138d46143c934804d0096013c5ce8bb117560e444a040b780061d4c05b84b50eae41fc3df43a588461e220b4c3a50ea6184c25a83a502d21efe5df8631178105a607884d30a2e4e4c39884b50ab605a496586a3009649a21d2c613272614dc25c80f1096a))) (q (q (ReplayFast.packedGroup 6 0x29ba046c00301522e2c21e808d08762db45ca81e70ad206269bb88b0824b0354006800725e21c345cc80cf16d60c1c5bd80a91716197c0b4804b263e04920b4c0030c9a00f40b489a6824b003406a8007019e2dac1838b7b25e21c345cc80a91716197c35a87330c9a2dcc0928b8307a22bcc1dc8309170905a63298b78824b049401d8425001a035400380cf16d60c1c5bd92f10e1a2e640548b8b0cbe000ca658b790ca610745b9864d170a077c0608a12824b03540068b73000e033c5b5830716f64bc43868b9901522e2c32f80030d561ad4399864d024a532c5bc865306122e141e981df15e6284c113878d148a2b12092c2370399003600380dd00ba000c22486b50e66194401c8417001a05a49148c970096022c1838cfd214632c407b81890ca635341d18c4507a20494212830904ce0e145f48d170faa0dac1dc81df107e2774987822719c61d446a043a38006112435986a3290d049606e800d000e000c3288417192e06243298d4d057205a402580390116428c06587310e66044c092807c84cf33f401c8406831303743288007082e003464b8169060e32c4127804b0072022c85180f7000611249148cfd00ba1ad439981891a2e0f2c1338801100e1f4c1d18c15080f109495d8be88747017c1ca925084cf093c02f932f04d20f741eb904f15dd0626003800d061205a2006c00d000e030e3868752801b033c00680c31772000c003870d1792194420b8ba90ca600e4065864d03122e745518bab0cbe26a427c8bb107222b120c4c003019e00340618bb9087a001c3868bc90ca2105c5d486530072032c026816700fa0aac5d5865f030a217c9dd418580c2017c42c867e8143017403080a08187000c003870d019e00345e48651082e2ea432980cb00a2003ca5484e90186033c00694a909d22f14a788627177d030e5e28039046e1cc45ce858503ce13e45d88aa317560e444f2822f031a099a006c00d015313b4a54400d800e00340d981b50006012c9538731087602a40ba80390116428c07b83070e1a194420b80cf00ba19342c5818509a6062406183a317962fc45e98bd517ce194c32f85691671030e60e8d5703ce030a1d1c05d00c2000c2a2811d0f9a1f4c431885d08b2000c224951323f253ba0c4cc251946291c5fa8d131a7a079c2b4818786d646b20c2c007009600e404590a3031a4332029c74906a217c2006c04b0072022c8518007060e1c34328841700a61ccc0068185219a0c2445d83a32952062496681872476327c5c38c8e831303dc00186b30e621ccc3268bf902262ffc6008c132842071c127843d102a2bcc2df81891019061e00183a30ca6022c0c28007219a012c01c90a3060e1cc4399864d084a4b3409f85c12476003c052818717e22f542288be6830f022c866923b014a1ccc39885c10006194c0ec804b0072428c07b83070c9a061c1b584071a1a32a467c845195fe197c5a344078006194c02580390116428c07b830700ba01840e5840710be214c40987d7023a151465a8d37049e2052203c00308b2114c2a2843d1a6d061e02e805f02361f343e987e5100e4cbc1358c2d196e002c57f81868747001c045818506124334006870d184a3484966923b170e35720c2c00d009600e404590a301ee001c3868651082e1aac26984f109da06141d183090f1a2e1c69043a38ca2001c20b870d0116012c01c90a301ee003426984f109da061420381e10745101e1838003185a30ac62091f9049e21ac40988148747194400384170e1a022c0258039214603dc00684d309e213b40c287330e621704183805f0006112435586b50c9a0c243c683d3018e02941d194ef0ca6544c8fc8c8f0cbe21ac579881308020a221d1c5df1415062600180370c9a093c329879903062d1a0c2c7330e621704003830700a6000c01b86b50c9a32dc64f8c4d184234e46ae824f030a10f4329865f23f2284c5a38865044a1e641e9818315d906160ef83091a39003600681d903b6079c8fb84f1189902860508138802f10f4233400d8ca2001c20b808b009600e485180f70e621ccc0998113038e0e8c183805f0612005c3f0800d102630b461585f92701005e07b8007060e012c02e80cb25c204dc2b0800f002e0e541c88cdf056e05ac61d401781ee32ac657838d23ba329465982b7002d00360038309011607140258039214603dc1838651082e018402f80030fc21f6c3f3884d080e17e46558ca9077206240c285c5001a11422fcc03901960e541c88cdf056e4202203c851102617e42038c8f270232aa2fccca927023222203c3b9080d0e8e003830700ba017c64e8cb51892093c0ed83091a360e54091d145026d030e099805d00c2000c26984f109da26ec69b8139087a02863ef886908cd001e06d80dd0e621ccc5668941199a012c04580392146001c09980a119a206d40e381128143036c56680dd199a0284278862119a5028606d80dd199a000c050853f199e15145eb816d12822b3402580cb000e030c01c808b214603dc35586b523ee1884669822b0a2e330c18c94b32a2a335c5138cbc81432504566804b0b8600e404590a30006112439880a10252157a050c0db12822b3406e80a11999030e0ec81e723ee13c466940a18b86001c099804b0072022c85186ab0e621ad439980a10c42334c21d822b185e044c1e98cc30632) (ReplayFast.packedGroup 6 0x4c8a00ac0070006112439887330ca2005402d8bfb038206e40d381bf183a2f2c2af8113181615140618b9d01a2017c6018c25082e2ffc836865325f5017e02d80d301a230543868c0280b7005400184490d661a8c02d81c7098e001c00a805b0372194402f8417035a309c0e28c610d46071c3bf8c770006112438681a100ee2e944538087011a1dd461388a70c9a28545ab822d060a5462046c00700ba003ca5484e90ac2482c63d40778ca2105c001844903721c340d08733035a1ad40e283d118c21a8c0e3877f0c9a0c1c06180a92a32049c5798a9b07b22d5a02fc01500b606b400381b9038a1cc435981c70b7e315c0688ba5018604a4093805f20524b543aa405f8d461dfc63b86b505ea314ca818a4c80b7005401c800700ba018400184490e6201dc0d381b3036a2f3c63b855f01f2151408e87cd10c6016c62b80d101be2e94638804b015210ec33b8c6d18f647dc21e8569233d016e0038c61179e005400184490e66194420b805b18a60e1402f8ba480ef01dc00a800700ba000c22487310e66194408980c3011a2f3c5d28c2701f2034c06888a718e2315c20b870d1546314c0d08c550242072c630836b0236481c99741218196005401c8aa3000e2f3c00184490e6231dc2af854512f2483c27c8b4a811b1cc4399811300ee005401c805d00061124359865102e207040df94d50abe16fc04680d102d216842b08121082e1c34551906d024a2fbc6248d09193a07bc0c3412580061124398855f0c9a1e0ca4f90a300a24c84028800301f21514919892919f20dac64a4121800630bc6688bd701fe07bc2a29210811b1cc40e080030892157c0b880c300ba2e6c5e08ba101f215142d0856124664ca410b40778e66005403b805b024204940df87310382194420b906d000611242ae81690e1a02346aa8bed1936340c6a7865306d64b6a0b4c6b30006112435184c6811b194400a84170e62000c224855d25ba003c386808d17de2f4c9768bf50a7e2c5a046c0030892150c0468d3d19f23254a8992fa811b03e40464125800e01740018c75179e2e94613854301f2034c453811d18e21f3496e800f0fb2477463641218ca2105c3988003089215740038733034e06cc63a8bcf18a62e9463083850a86017e1b580d3150e31c438681a080b7194400a8417000e017402f87310e66030c08981a70612016a03bc00700ee315c63a8bcf01a2037c07c8ba518e202a4636808d8ace023203bc0150d661cc439981c1034e53542df8113018601dc0908bbf0ace0492090c56101a2333c0078567199101de090812501a6034466692dd00ed04965d68bb9024a4bfa090c73108be161c03b80d1173603e40468bbe818700e4328864f0ff1023603080030a86221a03bc731000611242ae94d719a22c642e38b14802b001c02e80030892048406b801500ee4b7400780c31992315c601808d037a2f5ca6b80f92465030e03b8015018501de00a812101ae03640038c71199a10b43ab40158242035c06c8007002a31c4666842d0242036400a80d7199a03345dd804b000e31c40b88a2b0ea9005609080d7019a032c0b4817104262eb402582670a2e2cf403b801525e64f6406442678006084c09080d7019a2eb40548cc9180605a40b8873109a613c42c58cd30b4215a429b933c842705a421681898e1a1d520b4c12101ae033400380cb000611243268ba518ae012c054870d060e54643aa84f9007a06844d34125a5ba003a090c00716ea000c2248121037a2022090c1211716003c001844902422e2c0928b95257e54445b68b6f0ac203e40038b7500ba000c22486b30d4648843e687d9027205a441b8b7282d307c40f78b8516d602a45c680df06122df2092cb6d02422e2c5b7800716ea017400187330c9a194432785d9001e158423d88e7014a04942a28b910356070c5b98b83209a07cc71891ad04f20dac5bc412596da03e491087cd0fb217b409c412196de000c398845f087a04945b680f9024217642b4858b02d206241098b6b03f6137405042138ad2000c21e800716ea017403080cb225e134c050846703fa21b45c287e3062604ec5bd839108462dfa0c4c1690ad21764001843d0e621ccc5b985c103e602842ee8a0482d315a42ec8003087a117c0038b750d560764050859716d6084c3c685e9014904860928b6f02422dac0b48b8d01be2df41838b7b16da03e40038b7500be10b4215950d16fe2f6c43c4169972a001c5ba812116d6085402580cb0d561cac351843b09e2032400a851728e64f2430b4121824a2db4001843d16de001c5ba806101a603445c68b7d0e1a2e640b48121172206243298b79085a54320c4c0030a8a115442987d7244104860038b7501a22df45b6805d0356070c5b98b83024246b41b0836b26022de20b4c00716ea2db407c800300ba15842b38b8f02e2168429b9232824b001c5ba81bd011b000c224800d8d661a8c267400780c2032c00180d5019e001c00692f116d61c341838b9916f602a45c5843d0cbe04945b7808d16e603fc0ed8169031211ac28292e0831302a45c5800308921acc2b085690ace2e545c784f102da44549934169801a03540928b6f00c24bc40678b6b000e0c1c5bd870d173202a45c5865f011a2dcc0ed8169000610f402580cb0e6619345b681890ace2e3c27c950d16fe0e0c5bc83670722)) (q (ReplayFast.packedGroup 6 0x319a2cdc0190b3513e600c84f894eb00648164a6f80324a7a272c01909c9291e00c9290948b006498e426f803209ba51cc01923c128ae00c91ca944f00648824a258032431a509c0192255282e00c912293cb0064881433d80320cf24e6c01921f1256600c8958938f0064815434580320d124e0c0192155127600c849c9377006485749b38032428a4d7c01920ed26ae00c907893530064837402f803200ba03ec01900f90236240808c934f1cc4a13800292af1ce44ab48c78c8a1d041a588c69347006486f499d8bce45624c9c76322d50bbe14c82ee8d230d54348498987b245222f8c7470be1261e39a8cf4930b1ceca42497f8e7a461a4bdc73b29012076306881c92f31db48bf4125858204924bbc73d29b102de28480b692eb1b2460849538be64652413c3d712a5046e0a6811a8fa3039c41340178902005a253c4a70fa125be297940087cb0334a2a42cb86820f94165446d890e11b24aec763238d256e3a0911a92a71d049734951806e45524a7c0190572256208dc0f902352526197944092871e444d0494183ba37ba48dc525123524ee49d85c70b8a260a49dc9750b96268243bc52510ed24d63ca89d092571a843538500924f1aa418d491f8dd242fc19c86a91919246e028804d0b32161a48bc1e903ca37c248ac6390c6a3e721f0c06b0a1e126c373864f0c9a000c23e844909fa14041f083091212174430a490d8032430403582b90a1e1b9c24d890d09fa4124072906f0e62167448f858480ef093c03b44fb89f613d435e490f8af6463a47ec6e10bd2147c24a85f50ad618bc26f48e78d9a00ec5f1864d015626dc94482ff20fa1c1a45dc01920c5228e85080c90a2e024c374939a910f17a42ee8a1090f300649b5485d83b604e2230c15708c2041a41fc43d0902115241bc2b306fa4a2c68c482d806203343d0482789da03223f4c01905a20b541e587e9005e10fc67a481d80321bd423b866f286a528414790ab220a04fc2c5480981aa4dba400c033006235b209ec29907220e9c988813c80232c9c13287410d8e0d3416083d7002246cc9f7911b1136228c0ab9059103a0f0ca4482e7063e4852008c80107ae0b041a68b2704ca1d04363898916622024a6c8371104e0a9c0ab83c3108e441c40d86d329120b9c246801090131b1c4c488152362170c33883d705820994416910710361b4c17182e708920c8c37f809b165e202438b806b0d5e145499348278d8e2cc44c483d705820d341328741130a53641b882a702ae03ec08e87d3104e211c883881b0da652249c14827873a2cc492283fd24ea090c21b83390f2a2cba40ac3d705820d3413287410d8e237c46e88d7220e206c41590590da60b8ca4494d906e20f0c24682a302ae209a404c3d705820994363882d10360b8c191943e90031d9c33883d7164e09943638ab910020d343b287410c8a029446887530e6e14643d9874d0e9e2cac58d86ef0aea19aa400c3b7164e09943638ae107ae0d245ac867110022cbc403c6cd0e45200657082c106920f5c1e18175248a0ff433883610ce62cac377866d0cd649d4147828d06be042c00c8755076a41bc12180bb04591fe600c872f21ca42ea3f4c01905aa44fc1ae90ab0fcf006439a9135280200ba3f2c16528651f560a981388fa30b4c06280988f1b0bcc17c825504ed1c9e00c807d09f20ae43aa4701803203cc27287008b4f006402690fc8b2f034c26b80b8871b0e34989455d8e76172484d92ea87d310841c383810562095c13a426783d207e4759412186ce3d4201fd24504ca2d62008c011249500f63a0908880771b8ca5540398696116200cc5970032433c133899d07d2147400c812104ce245c8b98935135e09943a1840b007200ec01e803f07ce4edc8b4916f11fa05d44a483492346101473885451f69099e8db80198032257401c83f7116e1e4c4ad4019803241444a4401984ce157400c85a7122e22dc48a45a787d21e3439f86450b4e00e43a4803b007a0b04827893507ae099482f87270a7a39ba3c6c9af116e26aa00cc55d07ee00644e0475d875a1d522d3c03b007a169a393c917126a20449f486d28d9746c487f86d28cbf1e9434f43e987d200e436880190f221e4c4e040198d9a00621f4c03907d21e444bf45f9881617061f3843487d315744bd86cb0ef6445c4878977128600e48cd941f07d2249c33889530802541a2cbc791007115763c980388a7f01143f445058d0a507a23dc74920bd119e95786d2807300e401d803f0eba41944d18467129d085e10b84ce88cf00e483289b30da2273439c85c7007e00ec99589930e9e176c28f87631172447448d893b0696525222cc64514f511461b38f14884b0b7c7d6412187ca0482203d0d10d3a1c9a1e9c1f703de3b0a1dcce1b03e6377a1d1cf5306d63dca03acf1f23a63ae201cd065007101ce95285aa807341444c3911d127627341d189b30772268c13286c907ba261c3a1807500e600ec01c803d007e172c3bb88df220e1b4c2e8849f099239d4993854328d616847df43b987461b241ee8743007200fc2e4877711ae222c875896f278e1e544e343a39236099e1fa8120842f126c28b42138d922ed20c3c47b0b1504968d983d7221d048619793648187013c02586bb0d5e0c82046c43d00d2455443685372432119a03bcefd00bf481c906405b83ea) (q (ReplayFast.packedGroup 6 0x3f9a008ca8d14a600445704a05940a17b42f385e1166d28165028a110bb62822530c24b117528162f285df1409297e129827b066a0c6252ec62d0c4a3e22233c34d2a0e49143388847108a1d6c883882b073a119a4f8c5eb0bce2c0a2f1c9f113f2178c50449f18bda17a42f289f0949f43a469d4a29a21618fc320900c93e700ac016835e925717a42ef85ed13e5243675681e31c0923f603d85a091df194c246868291cf2abc1a58a8091970d2c51943118622428435e43e1917610da123c90d07c24122122c245048e2afa13ac35704e912ae8328a6109561e4c52e44aba0ca29842a8879114bd12a625484aa915319cc8d948a19d160d9c7d948939176251a442c2b505760e0a19dc513067602fc4958714866302fc198941a90eb28a41ed8a78906b0fc48264459869a11623f4c5e50bbe2cd2220c44108b91f7615b82b305e51ca601880d70f5d1a6616585df22c519a6019815501b61e82091c2970fba1f1405980090016048a2fcc16d0aaa16822b5c57b0422050a26cc0ff0aca217205cc4d9017114163a48599128e1494a5a839d0ce20e6409988a887f70b2c442887508ca23f21dec2d108160c7217fc74905961e942ef87610b8a14742d486950d321e14a2b88e88597177c3c08761109220d447785ad0f261e441659043077a1e14a0e86970d261b5c17f8b0f07f62bdc8b98aa5159e0d2c5ad87410e52147428f850516590fee1fd83d5159e0d4445e8a1d22ea207453383ad248a2a921fdd09f159d0bfe17f90d2877b1d243c9879105960bfc8698ace85971fa41de83fb0bbe23bc2d688a115e60b44374840b067245cc18c8aa1211e2d5c1658a63236619c4a1f43bd8fd20fec2ef88ef0b5a2124565874906a21e1434b88bd11260ef21fdc2ff27990f163718685136e4a249d987550ea60d0e0b9870085ff0d0c17f85df0f260fec2a883c507ee1b445278add164645bc8b9840b276e0d6c54489ff04f209941a78fb8878b1e4c1a1855107f60bfc42483f7078a1b4452782c107ae2a241d6881d13fe22f41a88ab4878b1e4c1a1855105fe21241fd86d1149e204455a434385fe1e4c1a183c50ad61e442fc8685156e52d455e45f98f222b3a2b5c3c50686170c2ef88ef0f261d1c28f87850d2a1e4444e888f110615ac56743c586860bfc2e185df11de1e4c2d688350ec21d243c2941d0f221a5436b93b30bf2147c44e888f11060f142b58b5b22ce1a1c33491bb00722a92334c58d0ea2167c4a98a1300fa28742078247086d15ae01d868508be1d4c2c6856a8bf31e443a48505078b0f145964505a76614145878b41237216644a384770d0e46ec1ce84d1280e2a92282c685067252d438b87551602144c45d434385fe177c47787930b5a21244508781208614143a48785283a1e4434b86d713722ca45858b570bf2147c59f8599296a251c8dd8671154222ec8d985130686298a2fcc3390b8619a42fc8af31196427c449ca1910f70f5481746698b86070c12181ab143242f44498af28a0b1e442ef88ef0b5a2b2a1e2c6cd0a0a2c7217fc6690f2221ec1e285df11de16b447386cd155605fc05582ff205e2862555c5df11de16b443d86690d9a0f140ba80ab217a0bfc57948e78cd221ec45b481d881e090c219466991de0f1443d8791209e170c2ef87930b5a1e048218175217a2bdc0bf8a1d048619a44e2851d0bbe1a5437085a9161e223c40e80c7081e220c5a0822d0e8e04cc858487b8f22239c1f385df07ee1e4c424887b07e20fd4552924514cd239e3c885df11de16b442483e707ee0fc41fa887b0d9a141453192451541141605582fe878b177c1e2850507ce1e441fb887a85ff1bbc01d868505fe2f8a43dc8ef0b5a2bcc3c987e915ed19a63c28749159d0bfe4db948b05fe19a2282c87b0f261e4428e85c30a0a17d43a48aab159e1fa634288068a0b0f142ef887b0f261e442e1907b111e14143f4904f15ee2b5c73588e68fd3220c82787930f224edc55889c5161e287485e916f0816465c1a78199032a1cd43f48b4095631934366946f095e4a22282c7930f2219342828ab115571e4c45b90c88a0b2ab42828aaa95631db41688ab1273a2b3a43dc5df11de16b41e28af30eda1e0443d86d90dc2410c45b879113722c2c1688acd273921ee2ef85ad0f021e143c887490f26410c45b8aca8b5b1b74a5143c58bbe170c2d6887b0a3a23bc4248781162e0f5458c86970db21b7437083c50e3a0d241a687911636410c45b8b1da7ea2c2a58dc51d0b86413c58e8685163643045414b1d954a2c6e8dd93af20992c662e1851d0bbe23bc4248b1707aa1e143c887210e921e4c1e282c1209e2b3c9e18a34962f01cc1e087212741130e0188035006e00cc73a8d6f098639ca58ac24b04922afa584c35d13812bf62fe8135215a2bf2082c10526692bfe3af851d229e40da57ec5fd20c12bb688c86d295b700d401b87410cb1152e28e854a90e30dc488f82e68a7703f429d811c8bdf0e448eb409d81ae0a5c696809c87e71d2c23286df0bde125428f887109bd006600c83f28cef006433b4ad5803230ea0cfc019033d2b3600c9398958b0064a674abf803252ca255c019095508fe00c823e8e33006438c4ab98032501216bc01905ad2a8e00c9226953700649f3457f803215fa53dc019222511d600c84748b7b00642de4a778032) (ReplayFast.packedGroup 6 0x79c7a64c019e4a3e740f98ebe97ff0684a7f84aa83eb387476281f91f1d01d60fa807497f300a40d14bf585460a5c73b4113822626ca5f9c64f22412f9e5f381db03c23c325f6cdfd03c63a925f5cf611eee3c9403b8f5697d307ac6ee4be79e8e079c75441df9e0e076c7a1407580ea077c6fa81f91d352f9674f81e11dc12f860ed81e503ce3cfa358c1550d612f5e14e82a31ea52f5604081e317c12f4e5e98fdf09023f8a5e9c48d090e3f725e7c25704f2194439b4bcd85b612aa5e4c29f06ce1cba5e2c3650e5d2efe01a8653091a4ae2416cc9310592ef602782ab00f92ee65dc8ec906d63b925ddd1cf1b390e8e1d1836506ce3d525dcc36506ce3b2a5dbc51f23fd2eb67b58f3103b63b725c8cbad172109be2e9826e976b02048fd4bb182ae05540a68eb4975b2eb40ee81db1ba12eb672581ef1ba907d60ef81f503d207946ee475d9d363c5c2f78f1a84df09bc3ae4bab875a10e2196c1f306592ea637e8ee2974b2e9406a80dd1b792e966d080d91ed52e6e4e0905a86af0d5c70580cd1b4127364e68b9b01b2034c6b04b9b9b56033470b49cd81aa03740678d64910b078c0f38e288d63056c0a78e5081c3012c070807c8b733dac37e8f708a573a1437e8e808a533a0c6eb84dd1cfd0fb67058eb303f63dba1abc0d5019e358a137c12f0dee21dc1ab83f9015e075c0ea826f0ea2167c1f68387206249c415a87350d16090c125801b160626a403e81a309a252b424f85b90dda1862137c3f9025e02bc0eb91890e6a2214818913b04de2e6c4e64357825e0fc41d6904d070e0d5ca4c423184621e12137c3f9231214a4295868b015e42d436a86b1276609ba5d0c6a50d6e13325cec0bf01e92c6e0a88b1a97371bbc9d94b99887205c4125807c9723374c72c81e31c912e3e70081e31d512e3616e80a2875f0ebc03e4b87808637aa5c2c0d101ae35822afc0f902751116222855e96c707ac0f18f129617078c0f48f02953304240a2421b843642ca547c58102911d9e3818e968e5f055c8ea41f183e22e1a38cca8f153116164588b63244107c60f88b8d0b0a18a431d93711aa516165c685d3170907c65c68b8f171a07c40d58b8483e32e345c281bd0e5a44d4530858504862e442be8b8d170a07041ea81f10e321cb489a876b0ed21cbc3b6876707022e64077833d00fa442415882ab12562c2c5cb8ceb189e2fcc65c82e100ed2e465c68b85038207c439691350b0629845cc894f0ea916165c68b85172207c438c81bd038216145cc86b90d5a092c21189af06312e661ea86b90d4a0be43b587690e5e1db43b383812212090c4958b9719aa33ac5f9879105be0d9451745858e5a161438c913501de1c9a5c8cb8d171f2e140e186291a1d2e1631a8b8483e31adc85c81f08e331cb40b181710b0907c60f88b8d084618d435286ad0d6e13f42388b8d0c5235644a381c123bd07c65c686290e321adc35684fd171a347c5c7863b0c6a354c6ac857d184606ac0f88c4e971f1da43b38a210f2a02ac50f47198d6e1ab428180e30e5a44d45c686a50ece18a468f8b8f080618ec3c887931aa628740b892690e312e3e3b687670f221e4c0558af693f717844fd4b8d8486352c3b587690e5a1adc3568a05226a2e342c28c1702e22e3c2818bbd125607ec4434b8f81c601f45c78c470356187c6a34b8f8ed61da4502856103e6187c6a381bd03862fac67f898f06ca0dac67282b319312e366a5876b0ed2281435b86ad02c605040118109188e2e3407180c909fa15f43128d42971b352c3b587690d6e1ab42818bbd125607dc443c88713f12e1e5c68641170d2e366a5862d18e52e2e3b4876b0c292e2635186b309952e1e3148c7c970b18a46ac437b86f61cda050c43d01412c2628d8afd8e8e2bf24c3c35d130d1a6628e869892f3102c8b7897905aa2c22092c34d07ae04949f8895a96ff1bfc7574b7d8dfe381a5bdce0f1e3a07bc75b41f59d463c7c0f18dfa83bf2dec0fa81df03e2377a5bdc07503ba076c6f343d387720f4c0ed81e11be104f609e8d7487732dec1e983b896f737d474d81fb1e5104f60ad8d69027a35c25bccd9f1ada35fc6d18d9d029a0e4414c83671de12dce6fa8e0d1c1248346ea4b6f9cca39840a8813c96db0a5c1518ecc96d7055c9254b598f8a4d7a425c5c51095116e22d802e9697147c8a0944880a705fc029416f82de03c443c47f98e661fe256ac04b15a92d1e21e885510b648bc2344b3f8d661aac2804b3d89ae485c3e58468812f024404b831c86e70dcc39b852508812ce607c9350966f149c2528b2b8b9e16e21e9c1dd07a52c9e6fb8f1903c63a7a591c645069a1d943a59345115124be37a892e96031bd45804b1d84b60a42099c1330d1a076c0f18e029637055c0ad8e4a96330d341a88a729577410440842318e921d143a38aba818f08b411880c70c21232e1a688ca962f2b9c2ed8aea96173ef431d8fc0909717840bf884b21852c0e02782af00f92c06063914295bb4194518425784ae09e201fc34d07ae00fa565d16503452af633894b4956b088c30a4ab18582500a547c5df0bca2a3a54cca990bb62a4a54fc73f0e862a7a555c04b01ca01f2212d293084a0b6c1708dbe884b10946d8446787ae119a45ec351058222f2546c2e10ca612aa544ca890e061bfc7a44a899e621bf479b4a798dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc0d981110ea2106c0fa4111826606bc82382f10cc6044470c83ed198d198e1ab8bc3183e31e45ea8b92822304440994267811e1664828813f0c1633341fa83e707e2144413384b9038a06cc4208b910a8a1e4c0084267a08e16642ce808f20a224ec45d83e70dee1d545818267180e117464b89271875099e0e78cf90d5a1ae418d424d9ab231e40f08c4a827f142437b8ce3248248c462a813f0ed614b47b2928f093e41540ba81af0d4a0fc41fa81970af61764828808f07aa42148ae824d0ea2106c6668b0b04cd093682884370eaa19c4666824d07fa0d1c64286d713f61b0c38288c1117e210c4728ab120c2136e3ca8afa849b19c494d83fd05e20d241ab835f190a0934377834709b62f5c3318cdf0df20e447a782dd1b3d1be67a982dd1b45198e1948b7927f2208226dc6f90df618e466b89fb0f261e545b28b1315f6191c3a683bf185a211c86d86630cc20bbc26d8dee868f1e4c1a349fb8f2a1e4c53546a58ed6421c84242679c42099c6f081e51c1504fe832813e87db079c0f58dee822342140888aca827f1bdc671924118aa023c30b83ed0eda1ab435c872d0d4a0fc418d813f08360c7209fc5990eaa04fc0e7909719e904fe6039331027d227e62c8baf03d633521f6c08f0c2e1bdc6718c5520a2227c3a884b107d9227e2cc8cf90dee315467192412462023c30b905107ce0fd40e78bf907e209cc935889f198e33343168e18913f1bdc62a861720a2187c3ca86390f26227c55443ed87da33320facccf03ea1bfc1338e2683eb30440fa492b98ce27f42e38a00830f185c0c34887910e24ac4fd48879256221a258c59d2865023e047842919c904fe225858a811f3394047804b0ea222ec0738c6c811f16646728429011e33940d9841b19dd023e04780f519ca05cc4d78ceb062d023e37b8cdd096249040d9860d19de08bc2bb857d027e1adc0474cdd99ca1d4467590fb07663372675c41b19cb33ac0df8ce499fb20ec1d3408f809a089404785070d561cda67cc3f102091ade35686b70a0d33ae67581bb19c90de639b837902091a9635286b7099d33ce9c9800c99d733ac12181ce9837306c6794cf588ba480c297858a99e73a544c78f0a99df08b42bd823299d706a4672c40f086d338e073851699c31acc355850299bf35fc16e8eb08f8f1f1c4584cdd862e457c8a190992666325a3e3c7df0f8e0f9266bceeb1c5e2f546e2431f81b20c7a669c7e916a9333e80a86ff1fb524d63c9893494f3427453c9024999b1e543c98a209993185430c84a526cd2a8e9f58aa297af2f5c7a8829f1ec511462288e5884b71a843548318811f1bd40478b9b04b60c6a663c3571c8637347fb8fa51e22056c5ea4cc385b60b7c6ce4275856209d265ec033225109d613a827a99731dc43ba8cb90ca93156078851696c73e9c70e84dd1f2d0fb61f686ff16c64de2601cc0318a92dfe5bf8e9e9973226c82c83be970b05cc2d04885896a075a1f6c88507d90d5e5c28356910b22149a48ee08247368c6b08d7f0246367a65bc7031cc532ce5f29176996338d40f18ef498e731cc76e4caf8f2a277a585c6ff03ea2c2c31c8e4495970fc456547678c6a19043b34cab8f2a2402652c3f503ad328e09087031825277603a841d0eb917be09085ee93a7277c4e983db13b917be7598f631eba17bc7314c9b99ba2022505c7330e62282a453c8a729f92e1606d8b8499331b5417c4c978d4240fa649c2991f99323e70e8f2b03de3b12642d29b06be097418d468d8b722a240ed868d17531c0c5d4468d8b722eb437f868c98e71bfc7874941a1c20c4c337476792823e6a295c52b0dfe1d9a636cb8f17db18e42dc4b8f98e631b24a0c7031ed921064208bed03ba076c6f4475d964e32143ae8941171d31ce3818c728d1b1a345444c858e062c9a641c4290ea931ce37e8fe898db3f9437f902298373eec60d8e94928307740ed87031bd91d76381894088a311443ae4b27964e31b40ee81db1bc131b670581ef1d651c9e072872698833b7c99c8f3297d72fac6d549419d7e385c0f78f248d1b076c7874133988204cc4a0868c98d31a1c03e40b7a56a02dc37f8ccc8b733e7c2dc4c678b9617145074c459e8a076c7854beb97d60b747ab4b6396c631146f94c6582a2048a013c4c9004e117262dc1c124b1128626381c717110266250809888a3114478d44c78d461acc263427584ea0e02612c49d08b6309213ac275070d044e3998731022531567628fa703e63caa628c06f0b41048e1c88122970f01145c34c4583ce391a620c1331d5530f60b38a98982b305406b8b7897cb2f940f381db1e6930ee10b84c88f6f0ae455541078f6e041a59fd2bf167d30be0ad909285f71a8c35a82fa97631a8c35a82f88d631a9c8cc42f18d622ec2174c2e905e130b6160924884ab095413c4c2ba6aa006c0d149d793ae0f644ec4c25805e26ec22343a3a6163faa1b1c3a31cbe39941b18e66984752dc846934e98370d9c7fa4c13982639a260acf191cc63d8c7a880771eb9048673181211ec5304e7bb83671ead2fae5f58e6885d74c0415882eb22ba1cda5fcc02517f1302e0198037006235e258ec2ad16392e965d28c0a970f01245c34bb19762392c0a88e6498232c2c7224ba581b62e92605cba501be035c6d54c07804e4d72601cc0303b607847894c039d5e) (ReplayFast.packedGroup 6 0xc7c08d418797d62eb200bc08f0bae1bec0db8017011e00142eb86fb0b86072415a84c30d0e0a4c2e887510b3a166404781b7012615e42b981c905e2072c5d283f107ce2fcc22e818709a619040ef808d04b9061e832818684bb3d040ed8f0482470bc41ab81230f8e2dba049c8c1012507de12e8c7d185207dc5d3425d84ba313c0f58ba284bb07740f08bc68473182c288893500f9024e65987031801005e32088be800b023c0e1859d011e158429585770af615f400281c90b7212f425d84af096a3e4404980171b423dc47b78f691ece382c26e8b47021b1ee49c3401792de1bfc7cb8f931c3a2d8c00b88550f8a303a049c5b90dee338c56a84f309a6024c62c8f711ed23d9c273843d002e219442693bb1ea20ddc174825481270a4c400896f01ae1bfc7368f971f26005c046886502ae28f47bd86d705663d6a002c08f124e12f4295857b039212ec25a809303b20434002889f096100162be8bd30b3a2b5414986f719c6134c2bd857d04ba158411c823b0092302c00287a9011a28f404f8db884bb07646658fe103d607b471289f31fb104360ec8c0b0afa15ec2bb859d0dee158406d86ff021a0e8c12e85290fce0c944a48297053a17ac7e18fd11abe0ddc84749498fce120402480db0f5a1ee49c385eb1c8d0c9606d83248fcf373c0f58d668a53405c0f58e3e84bb338c56a84f309a60a4c046825c874705545fb84b084bb07646989017062207b4804410d83b234fc80e81eb03da39044f9900a81271bdc0478927097a14ac2be857b039209743f380931b82035408683a322f638aa049c08f039214ac2bd857d124e12f412e87e7096a2f4c25d84af0ac2024c1ab894902aa35cc73e85291bae2d1c5ac494993fa08f43fa87f710c628f442693871292388a049c57d17a6302c2bd859d0dee338c56a829313fa27c40aa8bd9012527f63168dbe93e30124a1647e78c5a3f8212ec4b50dee12f42be857b0b3a158406d86ff13fa043412e806502aa35ec7498ddb1d3210f426e925d26bd097637f8c0b04ba18b46e7425d80921bfc3f38a25090209746ed84dd1d310976a5c89f104ba1fda512d01709ba38fa3f3c6ff01b62894192c017011a219412ec32522a1043625a84af097612f42bd859d19c62b542698293151205545fb809389ce5144049810d04ba1f9a544cc0b144a0236024808c944b18b480b49fd8c5a40724f9cce309e60c424f8c0db2189252621e922f08d5249e295857b0c5a29e2434c14f047a1fd434687d9116235ca295c08f036e023c0e486f70ac214ac2dc892710d2252437f8b27085232ca4a4cc030852323a434c6f70b7212f44a48da11e32398c45887db0fbe28f4434936f01960d5c28b84b509a613b47b380171ed125264a486ff1e5525264b780d7129125be37f8dac92931bfc6d687671cd9249e76286ff1d6514ae04781c90dee14ac45e81d91292249c0ed81e703c62df4671842909e62f8462784bb0621249e37b894916fe077437f892692932c9c2148be4924f300c2148df2917b1bdc04781c90a5612f42b088bd0196035406d83570a2e25246c984d309da12d407f8dbb014236e245ec08f039214ac25e8561117a249c0a7823d0d1b1fd43fb87d9147a482409c452b811e14ac34681cb17491a3648a85610d1a22c43ec88e78fea053c11e48bd9292053c47388bd1b25239e47386ff1b3525266c186ff1b21249e5bf8c9b02aa393c37f8e56922b2ea463948e7829e22f607f81390fb2538242ecdab0ecf22c4877936e8abf1fd43fb87d9147a157c4048ea9116239722afcd971b1a110607f855e822343ec27f408f811e000c2248111098d10a62788ce281c314b482a408f811e03843a88437022216641f883e7037e13245d0813388822fcc22e40e182222e3c3aa842917d9023e088859907e20f9c047852d275a41540d984c913e61172047c41f0222166404780e1036604ca070c08f0b32044420f88bd0ece217407088e58af607c493540e1883e106c088808f01c227723b3c1c502650386828859d039e47dc070860b055e0d1c3b3863918821c0c62247678ece3ddc7b083911d7d2306659870317cd22fe60b81db188d22f620f811118d91a362dc8a890d1a07842bd8a78912f06cc60393a690bb023c382d0510df7419466643e9883a0fa237ccf791d81028e06c80a28a9b153422046d781ae2e3234cc5c50d310f4e0ba83d280a7100402946c38ec6225a35bc5ed13e11a9658c88e68cc70ffc45e40b981a602e226cc15d09b10cee374833a8aff0fd44a4455f829e2172251c61f12290a5614a9204880f2cfc670436f829a157a18cc4a312dd00a6014857e84cf1cd4512424d8bc2101a0fac73d06dd04ce1f38ba1004e33e49a681ce8223166437b81110266182c09fc793014904ce9208cf2822341442cc808f027e411c3058111009a15ec2be81f501ce22ec1f883e7212e518c6668133083e013407388bb0b3a13cc3aa8b0306321ae4a19413389e6134c2b08133039e12e4126863918d62f446378545267907d6088857d0af604fc2ce808f0d6e50ca088c13f208e16742cc808f07e20f9c088804b2142039c27984f109da22ec67a858b0e5a14c43aa810528c22c0c09981bf083e096c2674133886e073c25f83108223044421480f1083e16743aa8b03062d04460479051027e182c66683e704ce)) (q (ReplayFast.packedGroup 6 0x482088d051000a02f41f383f507e216641ea8b0f0bd206fc4b48187022249b20dfc3e707e20482088c1f70af205d41128671022102f61f383f507e241442cc800507aa2a9c5b38af913962cbc53481bf0e7a0d342e5913702ea084c46b83fd111649b45a9823521d6090c6778b11086e02f445d413f91be2054a4d403f8d8e00fa090d05103c204fa03ac59d0b3201d43668515024214b42e8849f22fa06cc26787231dde2afa090c6cd00d60f9c1fa81210f2241443918abf127625ac4d8891913062684a5793d70dc2125432f41218d9a26dc03583e707ea0fc41ea812104720ff411e843704861d543448abf2a0a240c0088973134a1b244c2423d8ea21c8a11cc7230ce21a2455f9505167624fca8394ae824341445aa8b3116ca29ac57d8b130dbe125487587a50d3e2d7a03ac0751906048211acb5315f2287c0bf81be824301d41f383f507e241442cc800507aa04842968969030e45f42ec857902ea06fc3c8822595ee299c0fb82c10782437447885ad22be410a0dfcaa716ce2be45978a6905820d342e590d5226d04861f383f507e241442cc8005024206fc3c881e195ee100456741bf800a16641f883f507ce04843c8813fa0a22a945968b5105fe2b3a090d05116a62a9c5b38af913962cbc53485c723620b04364898911ae0ff4445843721d622ec2888b1080eb048433883e707ea0fc4828859d000a04fc12581bf0486107c62a93e31606126c12d84cf089201d40f0879103ef2bdc2018a1c83c32d4c5538b5d16ce29a42e386ca827f1d441f383f507e2414409f843683bf272c3c889c4827f0ff4338800500e904863a8867107ce0fd41f89051000a070c21b83fd00eb01d43c8811195ee2d6c552950714cd01d65538b5d15f2541c5344005800a01d4355841d0f1204fa054d38724020f9203ac3f700e902860258726811f11c4017407580ea02840024075800a01d4090849b08561074054860b022215ec2bc8501011e27746664111800a01d4090849b08561074054860b09fe140c2be808f01ea3332054c60d022101d600280750143012c0504075800a10740548789024201d4047c6af0d4206cc0db84cc80eb0014047857301521da41f8841d02420bac9e7860f0af610ac2b08075195e166449581e106f210742158075084e077c0e5850b183507863ca89f683bf273417881df0a16304a0efc23d0c82157a054c0a9000904f63148f9a811f001420e878b0242023c09e81878a5a127c9c7413d800a10ac20e823507ce00142158ccd0b3227740db8896811f023c002413986020c2c35e41239c320fb478881e31c85048682880050dee4a8430580a9926a02862ce8a12811f01340b38a12800b023c0db80a1011e001496180a9016e12f40e187310e560fd41f88bcf17fe16743aa88bd07662b5445340a9811e06dc04781c9011e001496186f7256e1a8c05080a90d66523495b872b097a10a450540a98d661cc439586a30b1607240e5948d0152282a050c0050d5615ec3c3813e800b023c0e18004802f120c59e4005811e06dc00b8005081e33ba046c43d090211aa002c005002e02341128751086d023604781b7002e00143a8808f03920bc40e581d90b3a15840c384b5011a0d5c11785730af20fc41fa80a1024631647598e63179e04844c74123970e0d5c60582f1027a048c5eb81390fb61f7c51e87cf0f5e2dcc9c38da90902369a09cc8b1027203fc72c412384a62f3c0918ba6827b2ff475e8d7f1d6a3aec5e784810546337c46740a1847a1fdc51e87cf03be028409e8bcf1d8e3a7c727920d1da5077e3fa87d9116204e434680ff1ad504f60508bcf03be35a46c08d7d266e3612050cb9f270e2dc2046c2f1030e1bdc67180e715aa13b42698b0305260ad405084510bde02341938c14811b302c178808d16de22c44c787db271a2eea046cebd011a3aea050c1e101aa036c09e8d931b7236ec6c180fb01410786605823d0fee28f40fb81e11db2023476d41f78fea1f64458868d027907860ef8d89011a362a0efc8090dae3a720c3cba5030e08f43fb8a3d0abe1c0c4348e9f1012360a0c3cba5030e3afc792885d1cd1061e3818cb71d663c643b38da0823705fc34c409590c611aa00bc08f002e16740db85d7012a2b5408d857b0df607dc935411b802e167404a8ad5000a1bdc345808f0ba2175c0db84af097608e437d807501ea15e430b87690dd60c3c2684095811e005c25a86f7000a12f40e48c0b0bae06dc25d87510b3a0a4c15a923109a6182c04a857b0afa12c435c82f70df6046c62c8bd118de2ddc6358c5d01ae055c046411b9816046c0aa815b17b9046e08d81e1186230fc62180db0119046e5cb8cd519420b744fd4095800a1bdc00b92310c16134c149808f096a12f40e48c0b0bae06dc25d87510b3a0bc404a8357199a210404680f50af2046c70a8ebd03de3c8a08dc11b1bfe078c753411b83ba076c6f540f587a60ee448681e717d102569188751085213cc276858b0e5a0c4421b40938936025200bc8e5000a1bdc00b868b011e17442eb81b70396167407a875d0126012c2bc807d02362e7430b411b82361a2a07ac08f039632ac666807d22e21bac07a85791281046e3758940802f167400b857b03e250ca00bc005055e0ad404785d7036e072c0e487510df6005c65181870e0632dc7598da11e32) (ReplayFast.packedGroup 6 0x3c96081c7205207240b58003006e19343a9870d057644eca8a88a12a021bdc17d9509103e011c04e845909fe0404a548153114502760238003006e0134025805102a6229c3fa90c5184e2dd4661809c88b321e407389e485f7000c01b8d03186e22245c18c89198232a424582dd008e027217cc2fb105a000a117c2272369003e20d800f25821d4c3868c57045e06d45ba88690b721ad435181b718c20be416f8613122222ea007c7530c9a4b0489d86f70e1a001c11781b5112e000c01b86b50d4619440db82f9293254041da95152a12207c522804725ba003c451422f845e106e3df863908b108be960822f097a0732117c3b3076a4b04398864d0836109c3a9913b22fa184c214806b1352169c11793ff0f8d228e3fa8d049143001c62b80d716e9227e2c081468ac719448f6422f8096229c4cb8563045e23da3fac7f500052226630815d1a05054e444815287f3194496a83f92931225e984931490d3000c22492ce90bb000c224864d18ee3184a8c81a10eea2d5a420c2b50d1520b66298c6116ea2a3463f415398ea054c5fd481f853a0a5c64048159376156a2dbc76b0b6d202630b80e10c3109de13b82f28e3f1c7c7b948019d42078c6fc47f58902122c69a47e98d8a32e23f3c45d0c5d1f1e48486168f1b0bcc96982f884b7096c9e841df926a077a3c5c0750ead1aa6354910c8ed30a9c64947678a4a161a393c1570ecd1bee80287270df51d9e0a88e528b1300bc51394708b0716240288a38844308842c1475d85ba09a23acc59d00f91c9e31386231efd1c6636a878c8e07099436382e68df7400431e8f84824b0494a8346eb892a51245a588910c7649e2364c51f0bb6257235cc7930d431e445a0469f8f222a92346c7910f262a92343c34508610a363a78038824b0ff4092419f851a1a1c33640c3833e1054a3780c315711a0e3638265218201ac3388323222246ca1f0c81f0ea5091612283e0879b10341e646778e9e0d44464465f8dd24a0a31bc8a11fdd0a860aa82a08c5f127c99246298b3e284a2f7c043105917a60688c648b7b1cf44ae91b0888b11f446d84448b7731340ed8c208aaf02042ab45b98e6253e400145b5800611245c4437b97620dec1794579806600c46bb455f854649fa2acc13913a514ae169809888a338f479f81ef1e010c9e31894a4864b2a2c2c78a9083a307740ed8de48273275c1eb83dd13d9049e09c8acd0a56000c22486a30efe11442af867703a2527c4d98127064e15640018449098e184419287568abf281430a85599aae31ec3198d508a572b1409c45299376156401745039c7a3c040f18f8c899b12dca3344bf899a10e2176c2ed04e904e609c84bf109e074209cc377097e04e430a86110a0608b427883788a0704e4207861489ff144c84144bf86ee04e41bc8611156a0c94219410781aa041a193c327097e1c641ec8b1689a30cf422dc6d50d6242d426782cd0592116a266c3410d9e22cc17c87dd059209da25fcae3064e0f6438c43258a2222ea18fc325063d0ee61dc84be8987149c2ad413982720de225fd0c92356287a1dcd0c908020ee2257ca3f07ba29f2241c73f13390eaea148a3485671334241862f0c663e1a09cc49f05664d9c82a81d10a6a04e40b584fe8273074c25f849f0ed604e421c42b3856610ec1bb42b383261dac15980f3095e0adc1bb861909de420c0eb84b924560b3c1d544af86ee064c15984c30c3213bc2748433095e01ec18284d10eb112be272875a827304e421943b9880a27aa1d5c1930b7a0ee430c42b3832612bc1bb85110a06075c24f84ef0756133c1dc86a908720acc84143ab89d213bc288850303ae066c0cb849f0ed612dc35e843902d6420c16783ab184a04c2281c3770972064c3b5861909de0ee4167922a89ff0eb409843b9894a16f453785b5077113ce39d87390e7a2a1a273c2d108164d6a261c3790a2a130a136c26d06fd02f636480bc899b120c80686371f11130e45d8c910eb512c62018405155912be30c837689074044807863d1f15116631f8d4e88a3340c684863318c110ae3b2845886af0d5c21543a38b7e16ec252861886f30e8c80f437786ee0de21d8c2cf28e90ebe1d883ae8857400c7c1863d1ffd10a628a807c87ef0a94341435786ae18cc31b8ffc86f30de4312862d1f410a8615088ee87db0b2401743d38a4e33242dd43c18c7218c47c443b989d2111a1d1c6350c7218c47cc43778c3e0dda1bcd0270c7e3e921bbc6310c723e8a193c7e9064e2d121abcf810c5e3dfa193c5db19a50c9631886391f010c7e801863f1f050c3e7488ff306ce3ee20fcce1b03f23b0a186c003177e254464a41e18dce143c0f0806a827b18b409e430b8da6511c1b8430181ce228a178cf11276a3d2a175caa50b8e2a52174c2e903ca078c71d42e99dfe07a46f742b385160c6a12ec003091a120469e40a181422b5438a423d9a8a190463b4239914e52bc47988f52a0e23e211acad5063508962e88ac4838b071400641f7a93e044a090c5ed02410786186850080eb419403a41bf8f22240203ac1bf067201d20dfd05100ea167400281df1425061e82085ac80eb419403a41338426502c05ec6c5095501d62cc8075017a02ac1f383f10d9a1c543578133291904862ef8a0c822341440f040bd817a1e4405e83e707e21664002811128d6))) (q (q (ReplayFast.packedGroup 6 0x78628786cd093e4a2412381e128f6180446d43eda8760ad40dc82f287a319d42e88808879b05d434c43cb89ce42fc85082388777171c12643b183220f321d2c2c1069a0f5c425438580ea16743434383910215c21c0c5a507c90dfe36d87a686eb429c0cb9469059a0fb218dc6a906350dce156931884670644119408f87ce102c8b4916f05aa06540cc808f130d0d660bf873b069a0f643bb855d11ae1a749ee4315957616b215dc31505750c460849035229644c2186c0e7225d000e00185b684b7000c12d43018006229217dc00324c10be600184cc85ef000c1d842f5800651d20f0c00303c10bae001925e85d3000c4bc42bb80060c42150c00306e50416001810484cf000c259425d800613ea12ac003060108f600194328473000c9e84235800641d2014c003005108960019152842f000c83942138006491a0fbc0032739072e00183748393000c38341c7800649aa0e2c003245506d600188aa8343000c842419f80061af20b5c0030e6d05a638d877682a710f4235413d8db21b745b04113822a07d205bc0030fc902b6a0792668033174c00c40a586a250da050c61f027902762f3919c812b1bbc0cf4077a53a2a8a020d23f19e9007e12a8a5e80371d04591401986b2099a00ac74b07f5003e04a87a0801b05cc56a400789e248da001c00d0006112435986a3099e006c003800f001a1a8c3bc8019009601340dc81a7134e432c9b8893b0ac234246248c1d17822fbc0f7898f06c20dac00f8c9c801b006435586b5002a00344fa8754803b0f6c109400d801a001c00d8751085a1a8c3bd8019000e1aac38883a503bd006e00c875300361c3435a86ab1919006e00386a300321d4c95b87570d5610b438a401980822b140078019000e00740b8801b01e201f4351877f0006112439987010eaa30e415782b50a2e085c1bf81b9034e269c5ed93710c16029403b879305d501de6848cd119ce32d464e8bef18920b6c03b4041800e006c00e81710e02006400381bd001e19443998381038238c413c8bdb003a05c400d80f10d461dec3aa8c390a2e0a84305868d0149007600c8756803700540b4401994c2001a00ac007038216d2007c00f00ea001c00681bb134e4dc2007d5210ead00360e18007813a02b432880070e6600341bf84170d6a2d3c57a94c8801b02b400387550e1a0054007801d001a4cd42a980a0801b02b498080070eaa1c340078015013a000c22484c70006112435986a3099619345ed893312421d34498877b126e1ce40258407124a013c02686b50e66190c2e985d1036a24a449683d11866177457f800d295d005605680070eaa1c340b480ad000e1d543868b4f013a1a8c3bd800f00061124359870b099600649348167002900361dd800c802b029c0da8112801b53d46304007815a02740078003006e112435181730ea20adc3bd80072052054c00d80f32a2a1c044d485a71976010412e885d002a05ac0a787af0fbe02dc0978c510ac2110400681ad219624ec62440b7813a003c3a88153000e40a40b9801b2a2a1a8c3bd80ad056e03cc4d4885d0e02169c0b5814f197602dc9d1416b8c7230720a9c007001e02b40b9855300361c041d693a28037001c00184490941001e1d6809d0d46003c3bd80ad056e1d440b98003006e11243599301000e1c2c26389a92a2a2b54489825d0b4e32ec42e801502d61084862863905d1001e0569301056e003c3a88173013a000c01b84490d661ad439986a30e1626a4489825d000e12f4a8a93550b4e006c17c8cbb002a10841e585d1039a05ac0e381a2800f003c05682b702e6000c22486b30d461c2c4d489130ea2419421087a3044a1d644978a4f0c22001a05bc0150006193432785370b32254423e8d3d25be0c32056c09d0872000c22480ad098e003407686ab0d6a02dc64683ae816f003c3a88003089202b42639515001a03b404e86a30efe193432792b1034202dc0a9859908fa18e442e4153a74622ea05bc09d001e1d4405692b103421a8c355871100061124263800d01da1dfc4d39241170a411c49d88ba815b027421c80ad001e1ad40b995150d560ecc11a40ad8ba6027439980ad016e0dfc35586a30c9a1c544208754816f02b42da80b7015e158a05bc09d0006112439984a1070902b604e843900061124250809d2562003c3a880b729ee16d42e880a7015a06d421a81c507661d640a989ac838b1934327847d18a2244c089918f082608a40528b33000d068635a86a305ea000c2248d0919a2356c64e94c317990626832861482d705540a78bca813b02740018449038a003c04e8075134e31442d081670006112400681b303ed028611e86390c6a31c204ec1c9013a05ac0c4800f02d601d404e86ab0d6a1ccc39586a30eaa19c405087870f120ff40db83f903960a841c182f703420f9ca2e918f0472282a0d0c4f1045651da050c09d0eaa003c0b580750d561ad435183f905421a2429c81a10b3e028418d41a1839606dc00184490d661cc42d081a102ce0aec9c793c7149e327c63d8ce917e22e542dd8460857713c42e886108543193434585d311f9071e0ec90c483431cac2d08c5102ce282a0b5c00308921acc351948c82a7000c22481a1258a194c963409d801e01d42e98b84800f000c01b8c7b1a9235745f88c9f000e1bf4150400f8eae106c00781b10836) (ReplayFast.packedGroup 6 0x1754a498a028187064406145d583b217542f7c6cd079517562ea8b2e8bbf1e749834499869a0f64892436da0a22cc2144c2a7069a1ea43d087990ffe0a243d8425185820f5c1a682650d8e14743a087ad0f421ee43ff8499022e0cec1738819102e2184415842b20b20db41e1924503060e3c144865904a211343cb42898cba0a2219dc33b013d126616083d7069a09943638741104e21c40c1809e86770f5c0418499067516c62f985b08bbb171444e45d5a0a21e5459845afa93a46c219dc51d05820d3441383c3108e212488387a50da615142d7431b8952144c05f833b20e20c6a198c6f5066116ee5998b530bb62d0a2dcd05120ca2c843c88b1e84db059c2734015802a09b2261c01509850dd600a8374882f005420b4407802a101a250c01509410df600a837c88c300542304385802a0e12047c015011d16d600a8892868700541a1416f802a05ba2d2c0151029166e00a8c688b2300543ac4589802a1622122c015048915c600a8628824f00540934429802a10a222dc01508b50d1600a834480ef005403b42e9802a0ba22b1c0151735154e00a8b988a1b005458a448f802a123a27cc0150ff1139e00a89a289cb00544a744bb802a1432254c015157d127600a84a8847f005411f42d7802a0b5a232c0151535114600a8a7a87e7005427c4353802a4cfa19ec01514e90bc600a84e485870054523427f802a1a42116c01523d5088e00a8a2a83bf00545134019802a00620dfc015142501f600a833c80e300544ac406f802a271a036c0151381014600a849c805f0054017404f802a01f2026c0151175012e25d819e8043079c708401580420b0c1f98553037e012c026802107e60b0c3c0801503b21854028840300e20edc037806d1856114407a842320a2013c3c8817f132217c47978ead1e760d4c1774015a0a206fc2dc8015120106fe16183f320a2250a00ac2430586088c1f990510b6a139c01087810b7226e4116888d0c2225ac97483fd00290146161805120a252bc2b881be80a3014416190510f222532028c021058641440ef82c320a216d427380510f2226e2028c02107e60b0c3c081d90c2a013420281351e020144205895480a30b0c20285ad11d6220c026802107e61e040ec861500a204d4784846308ca013c768827f1e02012c6f890510b6a01bc036807112a616442f78d8f0816257c61585c7097a0bc21f9d05107e60b0c3c085ba87e70b0c11185e520a216d427380210f02014428485d118a216e44c183f30b1e406c80c86390c32090c7ca4223a0a2008416181df8f222642010c0210b720b0c3c085b520a2077c4d084e7123626e44c1893b0e8a1474287896b0bea0ff42b14021a962088c121822d0042246c2cd926d0b66069c3f3459b85861e0444686168447088c116c2c30f021692111c22d02ea176416185b520a2139c111819d032652bc2cd88b908061e444dc89190b5a23a44218ab11299088e161878120a216d4287822d0c2e07643c889010446158a116d26d045a0b0c82887810c2e16ee44681de845b0b0c025804d045a183430283fd20a216e44b589a10596246c3d2893b27ae260a2dcc791058516de2e991888b370b0c3c8859a8aa717942ef898c89cf01b4028803b27661bb428b43f38aa625aa1d7d3cd036e22da161c05105860ebc83286310c4a0fcc2ea89d1123600ec876888d132a1d2c4b9850908ca1b7c37589a487e71b440ef43af85860fcc27383af134a246c4468509a8be186489343af875e139e2da806d0a2e1b440ef86070b7226821f9c2c30b6a419428480510da2077c4e8850f123600ec876897307e62652161ceef058616d4028804b20a241944c581df13a2172c01d850f21da26d44b986c50b6e16ec992862f0d7626949ef85dd12f6139c48e45bb8d8a172c02580af123a16ec4d285dd12f6139e1ed84e712cd16ee057891d00de01b4025804d00e225a4936926f120606cc0d3896707b638da2dbc98b00a2265462884650b1e40621acc1cf083e0752161c04b0b6e41440ef89d109ce16dc4b3898b0b8616d4037806d00a2013c02680710ede077c01d89bd136a1b142dd89030c12168c2f0817f06b230ac83d893f0a1e22441d689730c2e1b0c7568f3b1e5e0b0c17745bb8b7618262e889a48b771dbc0ef898b0b6a143c4b985dd10f625ea2dbc5b500da16dca5680710c162234628913c8b731e544cc45b7875e145a2dad065123e169682881de8b374144480457180960134121840d032208b22b1c04f00964f922a9c46513710ebe37294ad009601c419c841122850cfe2ee833e84db00942cd83af04d9153e3a785c70d9114e657b8aa507ae299a295c7430e49130e09381a5098514a630493ca86eb129459b876b24c6460c1ba82f889ff288c1ed8a708827460c057923125421c62039c17f0a3e0d441ff84130ee601ca1dec6f5077913ee053852a86fb174c29441cb8202072c0a2425386fa094a279d25d23c513462a7816a899b01d42d044c78722053c8f2432d81060cb210fc4f104a9072e2bb81ca831b024427690910fa2456c10f818d24b611d2259c4e922b512862e78a7488c3174c268445989e61dda21ecb310b5a2ca209bc0ff072a04da20dc1e92089105ea1d807c88271d3c5db4407962a32b21fdc3fb10ea0f741ec8a3a87f72ba452c83d7152d0fe607c85450239)) (q (ReplayFast.packedGroup 6 0x21c5d981810322329a119c7511a22019403186470c8a19fa112c05d00b20154325864903722e040418225181203fc3cb87b5013d089612191b483e306e45c041b7834a30d20c8c64b0c8e0a120c0c0e3135505f634294b482f30eb41c2875682331a143aa4117a2ae42443b340c38a5a4a042c38605016d02262a09220803f007c36680890dce143c06180af07ea0d043c687128187007c04480c30232154428785d50b8a44240c088df11ae441c40d888b022e17640f88246822f14742d585a90d3a05e422493c70136045c0bf89e10e06276a08bc117150105e628e85a90d1e2a7c9c886548187007c04480c302331b3424d82388187007c04485510232030c30693d482334fcc88440c3803e02242ea85c50aa2143c37386cd153e030c5548a930d8a1ddc46f88dd11ae206c43f888b0a8e1774224869d278e026c0578a3128b60b92061c01f011217542e28551153e030c57d8ae70d8a1ddc46f88dd11ae206c43f888b0a8e1774224869d278e026c05781178e06290a061c01f011217542a88a9f022e05e40614117869a4fcc36285c50eee237428786e70d9a1d8c944870f0ce216bc52b852b14c9030e53582c10d05022600f85510112175400f85c5153e045c0618a85162646c4362877714960f6485b8ad88187175400f85c50112045c54f80c30d8a1ddc1ea817d015e090c08c417da1ea064411240c38baa007c2e2851d0ec62aa419f888f112a20ac86e817915a600e40618aa9069629ac8848afb007a0e3c9224179815e17d208cc341097d045e28e88d71116045c19f8b12822f045c08c88b91495046696b88d6822f147446b888b02320f7408b4119867e2a1208bc8d7111643ac3628a9f11ba21fc2a588d720b2222c41588df10361474542897104ca16bc365844f089a04640bc811701862b6421582c1248a182c4bb870329120e3c041828882f320ac1b8834b1565046608c85950a9102262ea85c50a3a2a7c2d18887011241440db8a8512e227e44b68b1302fe05f40bc86c515b242dc52583dd236209942d786cb11be237446b844f089a206c415888b0b521a743818f592912027c15287b90f5a1e6c08c8260836f41442ea801f0b8a02240ba85a3110e40ec0db86c512f622e411241b78f4a23840db8aa8844b45a487a4089803e175404483af153e168c443907b0f4a2384366823315521b143bb83cb044908ce2d1888720f61e944708a9f036e1b143bb85ef044b22e488441b78b46185c44386cd036e0f5411286e909f245ba112c8b9030106de51081b703022bec9ef834d057a212a0dbd0b707ce08947d9825722dd022600f85d50112168c44386171e96175c0db4225a9ba2aa20dbc5a3110e41ec3d288e10c2e06dc79e83e7030106de1ea90bd22110606884895715522bec51083a514d5022616393de803f414412881810baa007c57c808911722bec2e486bf0a3a1d8c5219109236216bc2ae88dd0ce219cc24a8af315b246e4557828d15cd022657d85c915f21afc4b289610a3a2a7c32287631172290c8848265236216bc36588dd11ae19c4339844d10562bcc377866b155e1a94146837115ce045c23b8ad9130a0dfc04482bf0fd5007e85b8233044a09442ea916904c605d42e486c505a214743b1826507ba46c42ae88df11ba1a7424a910710363d6458888a906462c34377840b1566007c18e834b00722c1c4bf839d071e10bc0db8fb6846708941288b671626175419d8b65216e29ac87580950dde1b6c24a8891220e21cc8d986710cd6117c28584df09c217642fb80b11442105411f823286772b4c1a5851d153e19143b18c630ce61ecc44d91b3216e29aa112c76d04a2175428e8a9f0c8a1d8c112833b16ce29ac569834b08122d944548c63268910263b6822514d6147432287630812223c24b86712366226c9428b4527fa28842e285e122f241ea24bc6f50a3a19143b191b90cd62d1422f874f28ae22042ed905c8813218414691b327822d1219dc7630baa2a7c28e8251067617248d888dd11be441c20488a923a22b42204c5d50b9246c42d7867111ba14743b18409292627a450d828d23722822204c5c92362235c44585e122f24ee219dc76d044a098e3ca8a6884a32a9c3ca8183a0a22aa20c0c5d511720944553905114621afc1db851d153e19143b19109155217243bb88dd03022c6446441818c8a1afc1608a9f0b921ddc46b837f150a147446f9107103612641319059127224f4390801d218618241fe89e102ea06040c182430c26125c3cf885113c250bc19d84088c27222c2d485d925450dfe3b1849506fd126616086bf0cae1bfc171433b8e9e2a4a128c8b90baa147454f86450ec60d341288a69298e272436383d7058241445b385c90eee16bc365897f003a126446f88dd089e0a9c3d9881b10560e3ca448cbd06e1094645c83b70baa2a7c828910904a21e5453542518b8a0d3428e86450ec60e94128888b20b21ecc87592450676206440d882b11be00f489b838f15a50cee1289059248a1474322834d0ec61ecc16082650d7e1c0ca44833b0f7a2144204838f250a1d344bf8b4516ca28849fe8b1284a30b0413286bf069a226c40b8829224a2b6c8d9948906e2273c33c867b02320942305c5c90c124dfc1a68a848c134eac2ae4607943e1e5451045f586820fd412184be8bab175445c80108bab) (ReplayFast.packedGroup 6 0x16406681f08027005c1038c35000233c401b864b0c9203ec014820d1766010c043879710ae089468080630a6e4dc40008cf10c9200dc00b8207186a03ec014820d1766010c32580870f2e215c1128d01002621b432385610afa023467b4029802e081c61a80fb000233c402a864723b215840148865011a33dc2be8d010a8648f41124029802e081c61a80fb000233c401b864b0c9221341128d010afa018c67b85450092341c3cc808303822e02011c01702c6000467886470422227c8da91d9121e33dc5ef85611a0212140a9933b02bd005e0008cf1006e192c3248c5f002e07640148bdf0046342c113821d176630d402180cf010e03ec3cc87c3264500a600b81d918be00046788647109e15840118d0b0af6089c10e85811a022ecc61a8cf70916033c0a988550f8a4c8a011c62d18bd005e62f91b517be00046788647002e340424586270a86057c685885710a6218c3eb934f234a30d407b90b3151e15840a98cf6802f243c0074001800233ec00b802318be18f43158d01121e342a011c01723b246140858b690a6205aa00bc0171a02000467d80231a1608440ad4023800233ec00b86231a01005e01180171869008e0ec800119f6192490e8109187a0864685921b0ac22ecc67b936d0f96165a00bc01718be000467d8023010e00a2011c01718be000467d802300532ecc113805c8047000467d80550c56106c685822919d9005e0ec800119f6192c3248647040e083c108820d186a33b46858bb3002e010c0438cf70172486c3e180f702021e640198bde800300d465f8b69000234040118c5f14ee081c1498c35038e07641068bb301a2021c05987c510aa20144078191194e0ab415482af19b2321c68881cb029a213c5ef4023800234045b481c7006a32fc06d80011a02059c0ec8023109e2a642d08bdf186a14dc6114023800234042bd800f8c5a342a000c035197e015402d8c5f0046017c00091b517be01ec0b28cd900520a8c06d8049090a003c3d785610fa6163c0a480f72349003e3248647090a003a03dd1b5009e40d407681cc80bf00cc0188bdf17020584076804e800300046888493006a32fc152805b18be051c014400180b6317c01a8cbf16d201ec0008ca700be33dc0a2814705460a7466c8c8702ca0a8417541478092076406d80550c92191c3d787a10ff6218c2358561109e52dc5ef41458062050625c8b8080bf10fc27584b700bd000614b800080f7016c0a08c5e80bf3bcc33382590886067a011c035197e016c62f807900f60a4c011805f1a222c0c653800102831214014ccf7087e484c014405f83b20a4c06d80550926000465382ad19b20604433934a8003076406d805500022ecc11380298c4e342a000c0470c96191c14287ff101e1e843e280010165008e149807b00f2016c62f8035197e192c32490350282051c8da8c35004603dc085856117be00a40198cd9091e26bc6888ca70926011c02f8669176601c6043879680b700d465f80550c9619240b18a77040e03c41498c3500b647648c291b50ac2008c07b810b17be00cc0148cd9091e26bc6888ca70926011c02f8bb301a2021c469405f8c961f442368cf680532f7c32386450052344415a8b03190e091c6534029804615845b486490c8e124c0c088ad10c611ac0148cf680b7081c61a829302c600d465f864b0c8e083c1068ced1766034402d87c5101e219c1428ca7055a2c0c66c81811a2100d63258647006a03cc0388cd900be317c0b18a7705e22ef414982b11a22329c64381451a02060445688af0ffe200c14381cb07162f7c676820f2369051653b82b1190e0514427937117be14dc5e4405f806a01c466c8157109e2f7c31f8d0104da30f414982b1186a017c6434157806a051431f8d00828b059c13682f105260ac4688823f190d01c615b8232806b01c462f8cfb006a18f4680403580e2317c0ae8cd919f62da40b380351a220ae43db822d176603ac5c082eb0c9215842bd857d1a1633dc5da87cb26d900d60b380dd00aa192c32482a7092200d464382b1009e2aac0758bb31702010c018924f0102055c3cb80f7028900d6153803502ae30f44278c3517be017e02f81ca80e3057466c86470c8a08e468084e500e2056468887690562329c643823f109e2f7c123c367248508fe01a86470c8a05340ab818510d508e6077816302ba33643258647177a013c6538293057234440c092251159057615b85a719f603bc0728c5f176608e40ae8d00847305945b486490c8e18ac685890f243a15ec1148c35028a33b400b802b19ee487c23e423381e6169a112c48b02bd072e325864506ce09aa0c0c6470c8a0a9c249867e82bf1924322854308a9057667d80ef02b718f462f4159855601c20abc57d19ee012402a814d090e4dea0aac0dd01b633ec65f82ab09cd053e3208cfa829b192432385610afa33dc243846a80cb0a5c14d8cbf09ca3442031c6490c8a115a02ec62b1a15015602a8c5f029e30240aa8bdf0202056c66c815d1a0201940a58b690c92191c322884f0396486c2b085370aaa33dc9ba8cf080ab01541038c09029a06945ef405580ba01943248c3500aa33640af815702a234045ef8c090ad646d44278d0b03b208342b0857d176633dc02cc4dd09e5015661a822517be056468080fb00b20154031864b0c9208cc45687ff0f2e)))) (q (q (q (ReplayFast.packedGroup 6 0x12d421f8d0726a6342c02c87b5002e188462f40598026008c678809f270e020c5d9818d186900c6038805d02da192c32280310f92016c0278059056a203464388030eb900c6007806100e2017400980011812204c02c80f118be00b401888e680b7004c0788c5f005a039c1f28bb28063004c038805d102601640738bb301e2317c01687c107c9003e038805d006e008c67880130002302402280550c92191c03d88630ffe00a465f80d70f56216402d8d1100b203c462f800f19ee00c4235405b80e2191c322805a805301740b6801300023024323834301e6139c5de82b1005101ee038805d006e0004604804500aa191c32288ad0f42035406b8c5f197e139433f8d1080e3008c678805d0aaa05b4009829309ce32fc151829d19b220dc643405d8026008c6788d0100ca2e0402e8069896a341a032c013004612e4678405d8c66317c0db8049006e004c0008c09008a2da4325864901fe020c3cc87db0faa07640f981ef1a16087c5d940498ac2004c0118cf1000230242b285671a1612cc67b4037804633c40a28012806315842fc40138026053c62f401399f6000460480450c9619240248c3501fe004c5c0803101b2020c3cb87b526dd004e00981b917bd004e0e08d07000230240248c3501fe33ec02a8033006e14dc08e87cd00c6158402e81c10026419466440638002302402280550c9603fc01986490bbe021c5d9811d0f9a218c03f86470b0a4ca40ec8d0b27b64df402fc4d308de33da01bc02319e200dc68081c11a0e0d4c0248647098a4dc4070877f012a1e0a02ec61d1a1501260d58cfb0c6a341a01bc63b19f500d632586490169008e3248645004600d4680848b08a500d601186490c8a114c02e8cfb006e317c0b880f1009e0a4c01a8bdf091a12040248d1119ee20340b79359100633640e58c86806f017467d8037005b00040168c08806f017467d80370002302402280550c8a017c66c8343197e1d4406d8d110dfe12341fb405f806a2f7c011800118121924322805f1a0e151422a883f241e16142468cf7072215846889071194d017e32486450046017c5c08453091a344406a803517be000460480f900aa4dcc083836106ce0b6493d8c8680bf017425e8cfa80bb008c32486450912114a01ac0230c92191401a8d11091a114a02dc6ff0cf900d601186490c8a114c0b6864b0c8a019c244848119f633dc1788cbf001e317c02480f1101a4d644018c8704d20b740f8400f80023024007802d83b6078c0f38c35176610ec685400f805a2ecc073811f001d00b60b682f1197e0004604802d09762c0c66c85e9194d00b6325864701da2e040168ca707020a12016c02d09d2003a016c44b005a3bca011c0370002302442f8857109a204c3e087f70046317c01a806700c2122c244848d0902340467d8d1119ee016c5ef805901ce03b45d98b8103c60f9202dc00118120114325864901f252dc3cb81d903c601fc3e88bb280b30004604864b0c8e05b425d8b0319b2529c65340358046317c42b87d910a600dc0008c09006a340402e806317be05b402c80db01ba055402d8cbf19f6329c61a8343098e336202cc03710a600d468080011812011402a806900b2017c65f405980023024022805510a600dc0348293006a34040318bdf02da139c67d805915562eca02cc0351a02018c5ef816d10b61ee442b8863006e019467b805901d64e1c5c040658c92191c03d4063806e214c0118c5f00ba00d468088570fb20004604804500aa192c32480f90f2e0194034806300be2ecc65f8081170203ac03883f319b101ee26b846880e300046048299071a329c1828cec80cb008c62f88530fae0004604805501aa03745c08cfb07f212f468340638002302402e804500aa01a402f8cbf00c60c246764063800230249898395060e329a02fc2a3054a33643a88d1080bb0004604804500aa078c0f28bb319da0c2465f80db00d20a5c1898ca6806b008c62f88530fae0004604803517be03e42a191a480b703540d68b80806b00dc42b88530046317c01a8c350046317c0d886331a0d00d63ec80011812011402a864b0c9211040ed80ff09b215842b387971a1633dc043808317662e0427b91f7045633b409b8ca7060e41c465f8d1101b60a94034402390ae00dc01180351a02150c00b8bde806b217c409804910b61ee44298857006e0004604804500aa192c324803519f6016c06580ef01c603a40348cbf17662e0403282a3053a47040408ca719b2321c16c879704a603e45ef405b806a33ec0b8885f1026012442b8863006e000460486490c8e016467b84d5011a11a4685856109a6004c899405990a6217c0008c09008a0154323864513520a4c03480d301be2ecc65f87b7030a344201ac17110be204c02480230a6e215c431885900023024323864501e2013c9b882930ac219fc0468d11006a33da024c0011812191c2458489091a12046808cfb1a2233dc0b880f1006b2c0c0b793590053329c66c8295190d008e42987d700023024011922117bd008e42b8037002f000460480450c9619240dc81a5170230d404180ff0f2d004e0008c09008a192c324820b042a30d45d980ff00e1000600b80231a16004c5ef8101000233dc90d8d010c3606f46834001802e004c5ef91b5041a2ecc427856103b2008c6858207186a000467886490902) (ReplayFast.packedGroup 6 0x94e8288a0684a3414456b4247a0a227da11fd051150508e682889e684674144572422ba0a229fa114d051141d089e8288ae8844b414459a421da0a22d3210cd051154908568288a0084234144510420fa0a22b4a106d05113d9082e8288a18841341445a241f3a0a22bea0f8d05116c907be8288b4083cf41445ad41e5a0a22c3a0f0d05116cd076e8288a6a83ab414457b41d3a0a22c120e5d05116a907268288b50838b41444e141c1a0a229c20dbd05113bd067e8288a908323414454b418fa0a228ba0c6d051154106168288a588303414452a416fa0a229220b2d05113b1058e8288a4082c34144531415fa0a2299a0aed0511691056e8288a1482b3414454e4157a0a22bba0aad05116ad054e8288ab6829f4144592414da0a22cb20a4d0511515038e8288a508193414456f40c5a0a225f2060c35d005d029e1ab85b30df501ce2c7813500e502664f083dd13b5024e8288a350f22419451b408b8dd2197c0e2824080a31ba425483450e21012e82885ed0bce2d12020d05124722932013c027008236dc16d8dae80830b8416f8faa804f3ec47ea82dd1b9100960de81a50b7d005639a859d009a013c00a8025011601440ef40258e6a01540288098802b01d439a916f0aee15d42b9852d0e5a013402a85990082009c04c802517f20052020c5750ae606ac02086f5094e126c025850680831cd42ce804d009e0104028c2cf0516097c15a8754808314b42b990e3110e01d402a92390e6a06f4826916f0aee14c4396804d0132014404982550082132a049c0550d9a09e4212905100b618dc3c7404b81261cb40ef80c9059e1bd402584fc802b00540ea40278b3a038c02780750aee1cd439683010ae61494298852d004e077c00a82cf05160754071820928c2102c98c40278182031412a80268133077c39a85730e5a0c04298856305a601d429280a7011a02642a984072462009a04cc1ab0131051e8288a21026a2b4a0a2c2650e822bb20a0c17507a104ee30091e8826f2974a278f8c8263146c39f80b4820309241f68100824f023419c83b3076a1a1421a81010e2d047ea8382650d8e1d0416083d7069a211c4229107103620ac3698f59291200f41b8848d054632f2086c26510c220ac185410ba51a49ec3aa4109a82e457c1478474820f063c06084fa805b00b486440ff87ea104a039cc19133900b62f9874f0ebe01cc3b880fe80571b5405783f503a607541248055049600b435884cf009e09c40158089026100ae015812908b904167738f7503ce3fca080c0f1009d03fe1a883ff0a3e4fdc2d8851f270903be0d780ee81f7045441340f98d5a504a07bc0f720a22b1a07bd0650f222b22079d0210c823e92077c1b1024d03b606b832a81d72314168931881d312a438b40e796a6007c5ae40df85aa09da06ec07906e5036e0ce82d681b3134499a40d58d422d0a069c339086d000e0cb819d28b2000a068c4010629033616083db0bc205fc83383bb07861e9438e88e112e9032e1fa808c81870f9c04640b98ed6030a05ac7650ced02ce3b581e0811f524c04740a989360be2044c0af011102362188055086502262e9845a80ef1dac03b40879ee63adc1c88f5e80ff167c027407b96be007c5aa4065803e285a030c06100c901c634f8aa680d30d1c86440618ede01841ee83d91465019651a8aad07ae29c2031c9e713c60f6c4ea406189fe29b202fd05106720176024860680b744243c887930a710166024905120ca181a02ac42d0eae13943aa40498f221e4c01bd051143900d63c984da8063042c94d402d815e01f41794029815e1182011c0752375005e0f780a8802b16442c581050a5e00540ef40138a6e4dc2007c0330c9619249de40018026003c5ef80171a020124014802d18be008c683854100022e040d380631869000600b8d01001e2f7c0118d070a82004c014802d18be03c401880490002302407c8037008a015432586490c8e02242ef87cd00fe02044318bb30fa2017c06440238026008c25a8cf080630764014c0011812003c5ef80f9002e340402487d50fb60004604800f17be1f3c00b8d01004633c4009808900d1005e0078013002e0194011888519e1005e01880291766005c67b80651702008c67880130002302402a8b69160e095425a8c35042a341c1968d0a8063004c0148bb301ce005c67b80011812003c5ef864b0c92191c26984f11a1615a4237886b10da204c3f188b1167207f462f8ced02e20c4c027943d194d00a60008c09006e003c5ef80f900ca2e0402286490c9602043cd810c802f01945c080011812003c5ef80f9006e004c0118cf1008a192c324843f26a6342c00b84790ac200a45d9808103f61bca014c031004633c421f80651702004c9a98d0b002e11e42b084b51a0e0004604802903b207cc1868c34806301945c08013004633c421f93531a16005c5b480d501ae033462f8cbf176612b462a8303039100a60078bdf0002302445887db0c4228f462f936f160e30d200bc0011812003c5ef80f9006e004c02284d309da2ecc066808103f600d2007c02319e2004c0a0802319e201742aa816d0026000460480550c8a003c65f834301e6139c5de82b1005233646538c87101a204c1c888030fc24cbc2d083610ac204c407b813a801f003c030802319e2017401b8013064600c4688848719ee)) (q (ReplayFast.packedGroup 6 0x2e2022c0450352011e0db8013011901169b8801304860592009c4110013092c02a8171001212a4065400982e216842e98017049608440fd8243001205c42d082a1140a18540db840b083e0d64057805b021618da005cb2f0f220532004c2390cb606ac12181a702ea102c20f83fd002e01540db8237001600042bc80131daa3b9477c8ecf1ca6361c606805716da1c9c02380d70f521ca484587cf107a0e241c9853b07520da446487ef108a0efc02280090102492c10085cb041901166c380d7008e015c3d687b9013d004e0058239035605c40ba841f0496005c02a81b7008a3f4c7438d951f8e035c14b8013244214fc3e987bb0b42013c0a384451fda121c7f882b50dae3eba022c1b700aa005c20f82390016196c39380451f8a435c73d8299074e20e43e78060808b005c20f865b00161c9c0b881b7034e06ac11c824b054601141d383911cf236cc17e80d71f52004c29f85a1009e0ad40a38fcd088a121c7e44045802e107c0d381ab001620e43e780451aee01860099220808b20e43e78a3d107a011420f824b002e06dc0b887290b42013c29b9221028e111474484871d1a0ad436b8e6e8017005c12582110472090c0b881a702ea102c20f8055046e002c832823109522f8c76b8af500c1012e82185ad03c1002e11c865b0356090c0d38055036e002c7758ecd1da636143ba82970aae035c16f803f1bc61044194804b10423bb451e843b01463ba2005c0170472196c0d58243034e05d41fe8055036e08dc03f8e4f1c9a35a45fa8e550aae035c16f8775007e08043f683290abe210c411882100160214407880b050602941ef407f84964dc429b807f05262f12030c061055a0a6c3c8823d0dba1fcc119818107ae067a11ecaf3031a0f5c0b04239849605c458181b70ea908c602e8069045304d406a82af0f2a082206dc5d901b6281210ac29d212908460db8171083e105c3aa420b8d6e178a0dbc17107660b1a0b2c6f10f121abc9b440638f261e54031891482b7316c9a14143a12215342c540b9a0ca0842045c6bb281100fe832805d011606dc01f823906961bdc0b283fd20ca084413882770816083409c815b05822044a8382650d8e211c4229107103620ac3698f59291200f424682a507423412045c0590156022c0db803f017201d41fa825307aa4194108827702ca08e41a5840b041a056c16088110c8a09943638741108e211423d881b0262148ca448142836f06dc01f906500ba030e1f88339080e2eaa01fc0b9007e082c3a880c28417201c02c40cb8dd250fa024c337017e0ef201fc0cb075a06dc05c8751041a41941088239007e05949548048807f41941088401007e056a065c20d20ca084411c8401017202341ea807504a61794065816510221e4c86e803711e216b408c820a817302e41fe82a720ca0844114823908020834168821522de2c7402e83392149085610a80b8845302e41fe808d042b4194108823908020f9c106413b8b9e156c1d181af098502e611c875720ca0844153820b0dba1d1432383ad076a01340db834b0ea619c4118813b11da23ac86d88310cc2141422f82150172264c114413b876a419410882a704161b743a287930f0a00dc2ec80ab047a0a2c09d8944846306fc338906504220a9c10586dd04a6091c118879305b600dc373831a848f419410886dd11da23a486d88431186536c123827d017e0cc41de8165248a0832153c7530d0a00dc83282a6858f092c02742a78f260842123c24720ca1e444fc41d196f6074440040f3894603ca150c5cf07a507ee03881bb8f2a1e4c0c140f1864e18fc0788f8a82631914098408b858e022a0a3c59b0ea9050e1328861105646cc369803d06e20a9c2468b6a8033429c0cd801881bf0fbc1f587dd01bd01e603c8335276103362078b00810701742f08b52802f092c00b4063828e082200bc1bb002e01340464017837606948b48411002d01062e380cc802f090c0d281bd002e07ec6649370802f090c0d281bd0372108c02a8a050c2a005c0318fef1b8e3cec7fb82df0106010493f829300fd005e30a8a05034a06f40dc81430bf23f5c79a8cd51b7e3b8400b9239099238a49b882bb025e1b3402d40638c2a28140a182a300c6372c79e8efb05c2020c1c8855f1f960b64437842480c70a8c502861500c6366406b82df1215018e30a8a0502860b946c78dcd0eea0a8416c842510de36d41c8806304ae05fc12a42a18eea050c50286151b1e010409782eb04820a8415642eb80d2016c1c882f3211e36d2172c2df0106157a170cdcb1e7a3fbc7eb8efb01ae4dbc0a88cfd0f7107ee483937081f30eb4046406780ce2f12010c1fb004100c607c8317006205aa16ec1d506a2425205bc76b016e181417d40d5a0a2035216dd0512071016e828805a806b414401a4071a0a201c203dd05100f501a6828806880c341440304063a0a2018a02ed05100b90b4e828843c857f41441fd413da0a204f215cd05109610abe82886b8855b41442ac42aba0a20c92154d05126590a8682883aa853b41441a34139a0a204e214dd05122110a568288a4c851f41448f3428ba0a23c9a144d0511e410a1e8288962850b41446314277a0a223fa138d05111f509b6828899e84d741444cd4269a0a226fa131d05116bd0986828894a84b341444c04257a0a22ab212ad0511581) (ReplayFast.packedGroup 6 0x2be2000c03714d2172c39d83db12ea237401b873b0a360fc400080b515a1003e079805320ca017402c801507e204440568b4302f605dc1b089c9006e172c39d8ad1133a04d404e8073075a301408a800f002e2c6a088c05320ca017402c801502fe2d4c07980370b961cec2968ad1281a0eb4534849d021e0094a21401580a6419408880f300b2017401b85cb0e762b44a06809d14d22d0c1d683f1021e510c8dd832f0372092c0d281bd002a312c1bd411181e6014c02c805d20ca00dc2e5873b022a2b44a068a69021f0fc41d69443011a46ec125821081e7014c832805d154e0edc1dc805320ca00dc2e5805d069a1cec00e80e7917229a202ed06500ba039c86440f180be10e2073d0650a6e03c4079805301ce0f9c8328053006e172c39d9397022a02745a1845104fe069407cc05f1755027604e887d23b503ce03380f1a0ca01f2033c3e700cd03661f880f881071d1c1a6869a80a71e4401b404b895e0f641ed8a2c806f079c06c804b01e20ff402981c901060754079803702fe1a640a685251172057c2cc85b708ce0862079c40f01e3020c0ea80530392012c8c681e101e200dc0bf84030d3205342cc85b50ba6092c1bb82b30a22185a078c04b021608648c681e10106014c0e48243212a044417f814d0b3204dc51483c10c1a145c2e980f12021020e83283e7292600dc02981c9009607840419095081645cc8b482d5043206540cc82ff029a03be2cc837c8107101484a405380a6020c0f0405381de014c2f6803681df03bc079817501060784025860103ca1b8402980372192101483088e91086043c0ea8ab11172057a087c19d01e749b402540ef8096021629693e08107012c040c60321c5014e4b4804ba12a012c0299493006d012e07781e103aa014c01b81ef0096053404081c9010614a40f24083880217ec475813103cd02060ea81e108020bfc121821901020eb40418baa809707842f281d50802517c0e480850096043c0f3408583ce17940ea84010a3e0b2c12187a5021e17eca3f81e50d2a16a4079840f0a220212087c1d50ba6147c3b288eb11d20a3404081d508021d9416e874f0486517c0e4851f0be2231c0ba9053043103be0298419006d014e02980d9a0ca0782029c40503de17f40ec8053029a03640ea80ef11d651fc349848303cd03be44180ee81b3014c0a680d9080a4efc83483cd0391014e02980d9020704bc00c883481b310140f785fd0f0204d40ec874f04d2071410c834b020605340879057027a16b447588e91062220c421839907360e841cf828100a6149c86781d501b204ec0ba858d014a1fcc57e856f058a08ec290852308c6234a087c1ef04320d2c20285fd026a1d3c3778053021e19bc22f812507320e74095888324ee15ba095c103029a101442288eb0bf60794079804906620754922815e824b079c377866d0ce2040c0a68405106620c488388eb236617ec0af81e5066203ca087c219020605340da834b080a09f41cd883111d617ec0f284a501e6012494d810f26d1040e1a584050bfa1d8409a874f0a361d0c8e190570dde040c13e839b105e20c4a2b88eb0d2651fa081c74f0cde079c22f88c70705014e0f781c900a6075420285fd0f0204d40ec840b07ce468430a8f0081df00dc864814d013a07ba06cc1ef006e0274150814c810f03640438e3903d23fea06ccf7d1c1e07fc7c2409f9656068a043c1ed1c65020e046805f865e017c1f4805f025606fa02fc40f00bd01f6041809e80bf021c0a3841d00aa01f40e6821b00bd021e02a8147083a01f40e6831100bf051c20e805500fa073418481d7024a0ce402f841108421be42d981fb0c2a05c42b082b1060a44c427380870c8232c2043ce671b4a383c75b8087270e43bc1b7407d824a017c20e8055236a059402a841103520c24092805f083a46d437c81510302036403e80ee81b30ac4081915d01de2e2c06c415180aa049402f841d236a0c240d88e370c720154210812500be10748da83090e3e0a7c0d48147067210446d28e0f1d6e05449c387b9107608a41d341a9a36a049402f841d084201544a38165273e06c40b6831e83033d5470f81e31d95059618481d0828f049402f841d00aa0c240a381ad236a07420a3c165067210440fd812500be107421082ed06121074210805506c605c4a11814703020d9c6ec81dd1cb5060670f81dd1e5905c61b1871f292e0d9c5dc81e31c3d05962108756828f38b479c4125865e0ce4208840b00b5019e19e819d069e0b5a02fc41100bd00ce1b280330b26019a019c033185d01f60b6807c82431e543c982088147028c046410b804603e2079c095009a035e709804e81970b540468127253102e63c8803e814701fc21b40a184c6076c1328182813f00d457c40858c7218d47c340838f261e440ea408187e2086203fc33900fe1e4c83283f50f22057c19183d507e207ec1f381d5042a0b04408884710363d640f3407fa0ca02043ca83f503b60fc4832842704c601540fd83e700fe07ca040c42720ca01545ae83f514d20fc40fd83e715f201fe46a812480c30284079404795d6171c0f940458242020a00bc171036e092c00b84a90ea9005e0b885a1008e092c0098243008a06a41508a050386005c0db8cc907e20f9c0278755056a01841dc805d00d20ffc01a4061861e07ea02bca030b96))) (q (q (ReplayFast.packedGroup 6 0xff421a824b0492013ca49824b01d642f416a82d10116000404a83e1002e00140a880790286056a024d493116a0124867861680930ff48b7835d0e6a0b5485e949305a21bd402483bd09ee13d404b802f088e023402983b5045902a6168876d04cd016e37a82d10eda02a4280401987ce0b548b481950332524c45a861722de45cc00c802f0c2e0c640ef822f00b6155499a40b9805e11cc148403f80060a2c01f4099812610140ed408b8486026203ec2cf04be022c92a403b81aa00ec2748066805701f4a0d4021804200aa057cbd707521cbc41e8d6d1cc6209407640578bb22814a08820a8043015c0108de703d63ae2015c02b0a050266103944d230900ae48b81f8805300a41fa85d3015e015464c802b05920b3402e40298ba602bc652812d025200a2044c52722fa065c0444065819a0aea02bc02103da07fc6ef403f8bc2072a00ec2430029000e8328003017227a4032803f07ea007201fc03f0f2a02e44f089db0132030c5018057226e235c82c80b913b602cc86783d113de05d40d840c3807e02e404c89db0f2a27841a5873d0a4e12842e789ef0582285c0868845027205d4088406581860fd401f80b91422171c00189e113d20d2c39e89db2362237c883854f1412278450b8065157a46ca061c03f017228442e389050006278406189db23621e5450b8065019614dc09f89ee819706b40d1840b0d4e032c0c040c38006007601f8795035a02ac0538113284a040c850908f0115000e05c803f0e0a06b483289e9075a45cc4f78a1706a21ce40018a110b8e0fc45d5808d07fa00744ed81a1020204ba001c0b920ca1c144f4917313de0d441f8803f0172285c39c917313de0eb404683fd021e276c00e800300ad012e061817880070eb4137804b011a251c0014089a3060fd40448375029a06b2037c19d0ed617441e8806f01fd06c61608138835f12949b44139869a04e41e140378a4e04ea000c0370001030e06180008197032c00041ad867200020d4c3c50001049e093800080a3014400040d381a60002074c0e9000105e60bc800082fb05f40004119823200020d1c3cb000102ce05980008097012c00041a18cbe00020c0c25b0001008e011800082f70bdc000417785ea00020b8cc91000105a6873800082cb10a4000415f868a00020a8c6f718a9053637b92a0828f14340004045808a000209ed419000104de76b8000807700ec000412fa5520002095c24100010496a1f8000822742fc000411188ca0002087c2350001042e10b80008207084c00040ff83ee000207cd395000103ce161800081e339ac00040e797c60002035c06b000102ae055800081bb1c8c00040d58d0a0002066c709000103063748000815b1b8c00040a78d9e000204ec6cd00010206344800080fb0ccc00040738a2a0002038c513000101a638a800080cf1c5c000405d8356069443b80170b49016e2c1858708e2185a01bc3e7067210d4046850d036e1d4a002c76d000a071c16a83cf005a06542c4403186b60302016c1992351006627a84f7032a06643b6873506b60f1c1e4802f03ae097426084468017142c2f584e28007108c00b87568003419401b80030002171c00c40018002002c01b805b00620f6c1ec802d00e204bc087405b806e016c03883dd216e00b202dc001119a002a029c2b701b9008e19c8244802b008c00a402183fa0082025c3391755011619c8ed68063014c57c402d80a629a200cc05300b6000459780370032149402589470b3243240fd839d069607d408a9234803300640ec80030b460114029805b00022cbc01b8b430c2a00b43bb88d7111641642e9824d200e0f9c57c402d80a600640018037006200b457c405b80a6336c01b40318002014c59780370e7a23345534019803200c402e405981e20232014c3f5005100c600080370486183c005840f0a4a012c2cc94b5128e01a40fd839d07660ed41a59493237e016c02c8067091e06fc01880bb062e4a5c066909080630884018858680cf455c49185c30225006600c805d806e1e448328a1e80b302f401b4019883200dc00185c70b4616ec06a87910a3e006481e93c5076229a40348349154e1d3c2de40198486000400580370f22000c2e3807d081e46fc00c80a314d22a9c1ce834d12fe2d7200cc3ad07e204bc1c3857f04ea5102001c01900b2019c00140598032000c02c8001094227fa007c19d0541000e832807d001e432402c83b90032000c01b8053054205d402e919307b2040c553405da192000c02c8019001e00dc1dc80531686287c15081750bce04d43a786c106a2211442490dd1062220c3f888e30732080c1ce82370c7218fca2181030ada0a6c0b4405980321064a2f800e803300dc3c8906516a5000e832800300a62d4a001c00303160062025c3ad128d0066040800e80070204000800b0942166429685cd0ab646d42c38753224e180408b866522c2429c0da8037003206bc0d2800301fe12dc02580a680331734296876b231200640d0400f801600060078419006e1e44007800129262be2000c05911ba20ac0008aa7006e003c121840f237e028c1ce94c712ed016601b85cb0e7625d40734001875a00042bf800e802b03e40854001806e172c39d8a6900022d0c568801515f20d4400e83fd021500560008b43001e10341aa83e30445000600780010762) (ReplayFast.packedGroup 6 0x4600380b3000e001400185ed00d216b447488430126018c0088162800b22e40028009800e0022007c007002900160038005006a008401380510082003c1ce8947008e017404e85d124de03840d4803100aa05d401587651132209c0298847108a441c01c853d0da5003e0288017008200841a580270ce2003c4ad4017800e001401a94b5008a05dc02e400580be0144002801b004a433c02a400580a2017c00d80250042009c00e80170eca00c41f3819d1916495c002401d800e06b43a080410696146428d80470b9e12840868031108a2264160924502ea43641fe93670006030403b813d0176008a00bc007035a01043a785610e820d2c32287fd11924a148838845105246cc01e8671073a1d6c00b843700b20ff41f392450061006e02080210e820d2c01386c70c8a1d8c28f928511a2003e0008054800f1e543c98001006201bc003826f008e1cfc1f883ad001e00d43228041133a207400140078f2a1e4c00e8025219e1e4c3ca801d004a003c00d804728be001a00dc7950f2600c445c802705820154037805f003a0094010800f006a1afc28d801b0056007c40c884505c649148c0832307fa05d492d917d0a6a14cc017810700820ffc001401f8f261e54010800f006a01bc018851b0e82191402b401d8f2a1e4c010806f003e00740148026803b1e543c9801d000200c200ec06f0f261e5400780350a3e1d0432285d3003a015e05a8040803b0f5c160834d00de09942d1800f0d7e206442282e7248a4604861809b07fa05d4001824300ae213c0e7400f80de1e543c9800f004a0004018801d0042007c1a680290ba616642929235004e01548ab81150892051200ec01d0f2a1e4c02d80030f261e540078025000200c40bf8079008e00fca3e889521ba01ca03cc7950f260004018806f04de00a42cc8525246a008407d802680e71e4c3ca800f004a000401886630081003e3ca8793001e016e45c8026801f25a400187950f26433c018804107fe49b40cd819702ea01bc5588847220e016c8d9800f0041016e3ca87930ce2042402d406f8f2a1e4c028401980160062027c251047e4fb40b740198032013c8d38adc80cf06b41da80e900ce1d441258378809741940254043a0ca010a036d0650a110026832800880d3419404c403fa0ca00fa031d06500dd00de832803680bf4194050405da0ca01ea00fd065003d016e83282a880af41940634055a0ca0a6a029d065050901468328262809f4194539404da0ca1842023d06506d90106832820e806b41941044031a0ca07ca015d06503e1009e83281da804b41940e54021a0ca060a00cd0651501005604e80c102be01440398068802341940ec83d102ee05d415e80a4801b4194a76400b8f224194000800b0f2a06b4060800d15e200442d78671024900468328001001a1e540ec85cb008e2b841e8817b0a12066c0cb80ee801b41943ca80c1035a000400582d906c200640928073001a172c040804d01ae0042006d06500820f7439e81d92362503446b9059230205d41e88ac280174194006873d06c20764000800b07fa017c46587950f220064060829b148601cc092919109560134338814714b6042c0b883d10ba2127c15e81b302ea4c9c09984490fd1002e832800d00020d8400587910535002e832800d0002002c3c88a428017003405e834d0f22003400a81d90056235c005802701620084012402ba0ca1cf43ca8777035a030404e85c70062037408980ab0352296c9fd821f224d002e83288df11ae21cc4459059004e0eec15e86970d3a296c0058176804f41940ec888b20b20eec1e1814114b5009615e879502d100863ca81ac802b41943c88a4a801b1e541fa836103b2029c095942523ee423c0064007a0ca001a007c52d093a036400a91bb0496009410840078a4e001c09d400d818200aa003c76b002e4194137800f0a4e173c1508197000e1d440b5805900fe013c05885270b9e419415080070ea2005c02c876b01460ff41ea800f02d60d240ba80570006008410287ed10860efc01a4007a0ca0a840cb876b0b9e149c02b800f04de15c400383b3009a05ac027800d017e009a003c571002e10dc2b890650542066c0cb8527001e09bc029849f013e18642778007190a06d2029c571231e4194031404f990a4a6c9a0835f0dea186403e404b851216e40c881cb044a089c0c28743051e020a024c1ad00d5010e00880c90292038c0a790a905a500ce03985d306f100c62e58a52805b180459b4027804e29e2000c3e7276e00040014009835a0fc45d580d90096051c0049272804f52d430c4021853a04d40904019813a044a002d17304f10006205801900aa45a400288b507ce00b40ce81ab034a069c00082d5272e017404683b301be09cc01382951ff23a3c0108fb6803317048b9801880430dac0dd4019803201fc16a916903b2001445a8ef722de0cd423f873506ba00b40ce80310092185c4438021010e3e3471e8fb9229a46d49988043019e3fcc7489013053e00ca024c2d10dea01b419080b91de6416c02d8446803301fc16a916903b202441978307219a039423f82e90d4e45a4048916f00621cd40ec8005116a006404790b301b63c047e78fb9049e0bbc0268104803345a40ce86f503b222d427b8615088e02a400c4005800a0cdc02a83fd009a028a002c3e70092)) (q (ReplayFast.packedGroup 4 0x90c0d6840f003a10da006c00d0022007e003802d0316173c0be89470b32331405b81168023001c00684a1035a00440028009033e0704044822b0bca063c160806d000e00142008b3723ea06bc01d800302ea06340c380a4801b00440028013001a0a1c002800902920aac0cf823f03821b845848003292608ac200947f11d604c40ac400d8a5a4f8493686050006004c008800502ea067400683d507e20fd411f822b031e520c86e88f10bfe0702006c00d00b200761da800e801b003400ac2490496001c079400d80260214302926d001a01d400a80178492003a00ac00700b205cc03383b302c9004e00380488023000400280150006004415c801304c2095c9f6811f01ed004e003800500060b641b08013108a23ac2ff80b3009d004e00280030572004c4748843248a001c43081ad02ae46cc3388137002d006e2ce800e802f001c0bb4013800e20c4415834b000a1d2400182b90bda0b641b085ad00260e5c13e80e7047a00f40aa4013800e000c00285ed057216b42ff8749105621841a58761073a0e841cf8013002e1d04132803923661b4c1b8848d0a7a03f434088d90239005e003811902a9004e00382d906c20f541eb823d024e016412880f927c6004a008c011002b064c00381108023001c0d688b90022058405680d50249) (q (ReplayFast.packedGroup 3 0x1c007800d0eb64dc4069840f000e0042007c007028e01643c58007001e00460249132801f001c0a38010801b00342cf800e8023103c069400d8ba6001c006824328be0ddc009804d006616d2006c00d003e00da006c5d3000e00541bb83792272062403885b4800b001c0028011035a0034035800f0ba644e4124859f06ed0016004800d002200840008003000a0ae401280230456046c0a44025800a0ae412b811b02a5008e003800500060ae401f82ff04b2031445c809d0352010a010c00700120034008803f00060014135826d032209540008227117205740c282bf01a242a4025821d0bfe03c40e94011800e) (ReplayFast.packedGroup 2 0xe8017000e001445c80bd0016170c0068009035a016406983d5081e116400188d720b201ac45c8001001200143c880188017001c0078755028e0ddc0068059099a05b40b3814b0012510c040827b00c2034c05581ad000a103c001806500921df407a8123001606cc31c85cb015d003e007875b0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30645 : (runProg 6 (evenMask 217) (s30645,get4 s30645 0) p30645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h96 h100 h102 h112 h114 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7756,(R u1 Z4 1)⟩,⟨Z726,Z5019,Z726,Z726⟩,⟨Z1566,Z6182,Z1566,Z1566⟩,⟨Z2438,Z6926,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z176 1),Z3718,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z932,Z5339,Z932,Z932⟩,⟨(R u4 Z1822 4),Z6350,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2691 u60 60),Z7112,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1157 87),Z5723,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2026,Z6549,Z2026,Z2026⟩,⟨Z2878,Z7262,Z2878,Z2878⟩⟩,⟨⟨Z618,Z4583,Z618,Z618⟩,⟨(R Z1337 u122 122),Z5989,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2233,Z6750,Z2233,Z2233⟩,⟨Z3211,Z7448,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3546,Z7837,(R u65 Z27 65)⟩,⟨Z746,Z5056,Z746,Z746⟩,⟨(R u96 Z1637 96),Z6222,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u48 Z2458 48),Z6973,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3782,(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨(R u4 Z986 4),Z5410,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6392,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2737 117),Z7178,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4256 u91 91),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1181 87),Z5767,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2097 57),Z6594,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),Z7299,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z639,Z4644,Z639,Z639⟩,⟨Z1397,Z6038,Z1397,Z1397⟩,⟨(R (R Z2290 u100 100) u112 112),Z6781,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3327,Z7479,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u78 Z786 78),Z5113,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u65 Z1694 65),Z6266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7020,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u87 Z321 87),Z3827,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u53 Z1032 53),(R Z5486 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1967 102),Z6454,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2755 53),Z7198,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4328 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u96 Z1223 96),Z5812,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2149,Z6654,Z2149,Z2149⟩,⟨(R u57 Z2955 57),Z7371,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4714,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1471,Z6086,Z1471,Z1471⟩,⟨Z2347,Z6827,Z2347,Z2347⟩,⟨Z3382,Z7558,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z869,(R Z5182 u114 114),Z869,Z869⟩,⟨Z1770,Z6310,Z1770,Z1770⟩,⟨Z2634,Z7069,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z361 68),Z3878,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1093,Z5550,Z1093,Z1093⟩,⟨Z2000,Z6502,Z2000,Z2000⟩,⟨(R u53 Z2820 53),Z7235,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4417,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1288,Z5864,Z1288,Z1288⟩,⟨Z2189,Z6716,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7417,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z709,Z4951,Z709,Z709⟩,⟨(R (R Z1526 u14 14) u32 32),Z6130,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2405 48),Z6905,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3428,Z7670,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7774,(R u1 Z12 1)⟩,⟨Z733,Z5028,Z733,Z733⟩,⟨(R (R Z1578 u23 23) u32 32),Z6193,(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2442,Z6932,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z192 1),Z3727,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z942 u23 23),Z5378,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1831 4),Z6362,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2710 124),Z7130,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4126,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1163 87),(R Z5741 u114 114),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2030,Z6554,Z2030,Z2030⟩,⟨Z2897,Z7275,Z2897,Z2897⟩⟩,⟨⟨(R Z622 u14 14),Z4587,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1343,Z5998,Z1343,Z1343⟩,⟨(R Z2240 u123 123),Z6756,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7456,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,Z5080,Z750,Z750⟩,⟨(R u96 Z1644 96),Z6236,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6979,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u102 Z264 102),Z3787,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u68 Z999 68),Z5417,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1914 117),Z6410,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7182,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z473 78),Z4276,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1203 u23 23) u32 32),Z5781,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2929 57),Z7304,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4676 u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6046,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2316,Z6786,Z2316,Z2316⟩,⟨Z3351,Z7491,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3595,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z5146,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1712,Z6278,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7037,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z329,Z3837,Z329,Z329⟩,⟨(R u117 Z1056 117),(R (R Z5498 u91 91) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1972 102),Z6466,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u53 Z2762 53),Z7204,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4362 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1235,(R Z5826 u114 114),Z1235,Z1235⟩,⟨Z2159,Z6662,Z2159,Z2159⟩,⟨(R u57 Z3012 57),Z7386,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4719,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1490,Z6094,Z1490,Z1490⟩,⟨Z2354,Z6839,Z2354,Z2354⟩,⟨Z3388,Z7590,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z887,Z5189,Z887,Z887⟩,⟨Z1788,Z6318,Z1788,Z1788⟩,⟨Z2658,Z7076,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z371 68),Z3882,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1107,Z5564,Z1107,Z1107⟩,⟨Z2008,Z6522,Z2008,Z2008⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7242,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4546,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1304,Z5914,Z1304,Z1304⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7427,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z713,(R Z4965 u91 91),Z713,Z713⟩,⟨(R u96 Z1530 96),Z6146,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2409 48),Z6909,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,Z7683,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,Z7787,(R u1 Z16 1)⟩,⟨Z738,Z5035,Z738,Z738⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6202,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R Z2448 u112 112),Z6937,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3738,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z967 u91 91),Z5388,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1837 4),Z6368,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7142,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4152,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1169 87),Z5749,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u102 Z2060 102),Z6561,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2907 u128 128),Z7287,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z628 78),Z4616,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1349,Z6014,Z1349,Z1349⟩,⟨(R u48 Z2249 48),Z6762,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7461,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3575,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z754,Z5087,Z754,Z754⟩,⟨(R (R u96 Z1654 96) u128 128),Z6248,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6989,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z281,Z3795,Z281,Z281⟩,⟨(R u68 Z1008 68),(R Z5462 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1954 102),Z6426,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2745 117),Z7188,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z490,(R Z4292 u114 114),Z490,Z490⟩,⟨(R u87 Z1211 87),Z5788,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u121 Z2125 121),Z6624,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z7337,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4688 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u124 Z1436 124),Z6058,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2321,Z6803,Z2321,Z2321⟩,⟨Z3357,Z7522,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3611,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z833,Z5155,Z833,Z833⟩,⟨(R Z1734 u38 38),Z6286,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7042,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5505 u91 91),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u102 Z1976 102),Z6478,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7224,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4368 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1248 57),Z5833,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z6678,Z2173,Z2173⟩,⟨(R u124 Z3098 124),Z7399,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4732,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1498,Z6112,Z1498,Z1498⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6884,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3415,Z7630,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z901,(R Z5325 u91 91),Z901,Z901⟩,⟨Z1802,Z6326,Z1802,Z1802⟩,⟨Z2666,Z7086,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z378 68),Z3886,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1120,(R Z5576 u114 114),Z1120,Z1120⟩,⟨Z2012,Z6537,Z2012,Z2012⟩,⟨(R u117 Z2846 117),Z7249,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4551,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1313,Z5964,Z1313,Z1313⟩,⟨Z2215,Z6735,Z2215,Z2215⟩,⟨(R u64 Z3170 64),Z7432,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z717,Z5003,Z717,Z717⟩,⟨(R u96 (R u78 Z1538 78) 96),Z6158,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2413,Z6914,Z2413,Z2413⟩,⟨Z3465,Z7695,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,Z7823,(R u65 Z22 65)⟩,⟨Z742,Z5049,Z742,Z742⟩,⟨(R u87 Z1599 87),Z6213,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2452 u112 112),Z6942,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z225,Z3763,Z225,Z225⟩,⟨(R u4 Z978 4),Z5396,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z6380,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),Z7170,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z456,Z4184,Z456,Z456⟩,⟨(R u87 Z1177 87),Z5759,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨(R Z2911 u128 128),Z7295,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4636,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1364,Z6022,Z1364,Z1364⟩,⟨(R u124 Z2271 124),Z6776,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3319,Z7474,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3582,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 Z765 48),Z5105,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6258,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6998,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z306 u23 23),Z3806,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u68 Z1015 68),(R Z5472 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1963 102),Z6440,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2750 117),Z7193,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z515,Z4309,Z515,Z515⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5802 u114 114),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2141,Z6642,Z2141,Z2141⟩,⟨(R u57 Z2951 57),Z7343,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4704,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1450,Z6074,Z1450,Z1450⟩,⟨Z2342,Z6821,Z2342,Z2342⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u65 Z849 65),Z5170,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u38 38),Z6304,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2585,Z7053,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z347 4),Z3874,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1076,Z5541,Z1076,Z1076⟩,⟨Z1986,Z6493,Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z7230,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4400 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1271 121),(R Z5856 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u122 122),Z6692,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7408,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z705,Z4919,Z705,Z705⟩,⟨Z1507,Z6124,Z1507,Z1507⟩,⟨Z2401,Z6891,Z2401,Z2401⟩,⟨Z3422,Z7653,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z915 u114 114),Z5332,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1813 u100 100),Z6336,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2678,Z7097,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1126,Z5583,Z1126,Z1126⟩,⟨Z2022,Z6542,Z2022,Z2022⟩,⟨(R u64 Z2868 64),Z7253,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z612,(R Z4568 u114 114),Z612,Z612⟩,⟨Z1320,Z5974,Z1320,Z1320⟩,⟨Z2220,Z6740,Z2220,Z2220⟩,⟨(R (R Z3205 u122 122) u128 128),Z7441,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z722,Z5011,Z722,Z722⟩,⟨(R u78 Z1543 78),Z6170,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2417,Z6922,Z2417,Z2417⟩,⟨Z3471,Z7737,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7759,(R u1 Z6 1)⟩,⟨Z728,Z5020,Z728,Z728⟩,⟨Z1569,Z6186,Z1569,Z1569⟩,⟨Z2439,Z6928,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z180 1),Z3719,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z938 u23 23),Z5371,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1825 4),Z6354,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2692 u60 60),Z7115,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z418 65),Z4118,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u87 Z1158 87),Z5724,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2027,Z6550,Z2027,Z2027⟩,⟨(R u64 Z2879 64),Z7263,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z619,Z4584,Z619,Z619⟩,⟨(R Z1338 u122 122),Z5990,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2236 u123 123),Z6752,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3221 64),Z7449,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3547,Z7838,(R u65 Z28 65)⟩,⟨Z747,(R Z5073 u91 91),Z747,Z747⟩,⟨(R u96 Z1638 96),Z6224,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u48 Z2459 48),Z6974,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3783,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨(R u4 Z987 4),Z5411,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z7179,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4258,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1182,(R Z5775 u114 114),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z6602,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2926 57),Z7300,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z651,Z4646,Z651,Z651⟩,⟨(R Z1415 u32 32),Z6040,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z6782,Z2295,Z2295⟩,⟨Z3331,Z7480,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3591,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),Z5114,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u65 Z1698 65),Z6268,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z7031,Z2507,Z2507⟩⟩,⟨⟨Z322,Z3830,Z322,Z322⟩,⟨(R u53 Z1041 53),(R Z5487 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1968 102),Z6458,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2757 53),Z7199,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z541,(R Z4330 u91 91),Z541,Z541⟩,⟨Z1224,Z5813,Z1224,Z1224⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,⟨(R u57 Z2956 57),Z7377,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4715,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1472,Z6088,Z1472,Z1472⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,⟨Z3384,Z7564,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z871,Z5185,Z871,Z871⟩,⟨Z1773,Z6312,Z1773,Z1773⟩,⟨Z2635,Z7070,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z365 68),Z3879,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1098,Z5551,Z1098,Z1098⟩,⟨Z2001,Z6510,Z2001,Z2001⟩,⟨(R u117 Z2833 117),Z7236,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4418,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1299,Z5865,Z1299,Z1299⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7423,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z710,(R Z4952 u91 91),Z710,Z710⟩,⟨(R u96 Z1527 96),Z6132,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u48 Z2406 48),Z6906,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3430,Z7671,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7780,(R u1 Z13 1)⟩,⟨Z735,(R Z5030 u114 114),Z735,Z735⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6194,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2444,Z6934,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z202 65),Z3733,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z944 87),Z5380,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1833 4),Z6363,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7134,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z427 65),Z4127,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1164 87),Z5745,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u48 Z2038 48),Z6557,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2901,Z7279,Z2901,Z2901⟩⟩,⟨⟨(R Z623 u14 14),Z4588,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1346,Z6002,Z1346,Z1346⟩,⟨(R Z2241 u123 123),Z6757,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3260 u123 123) u128 128),Z7457,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z751,(R Z5082 u114 114),Z751,Z751⟩,⟨(R u96 Z1646 96),Z6238,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2463 48),Z6980,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3789,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1002 68),(R Z5427 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1917 117),Z6414,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7184,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4280,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1207 u23 23) u32 32),Z5782,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2119 121),Z6618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2939 121),Z7305,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4678 u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1431 96),Z6050,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2318,Z6787,Z2318,Z2318⟩,⟨Z3352,Z7503,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3596,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 (R u78 Z798 78) 96),Z5147,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1714,Z6280,Z1714,Z1714⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7038,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨(R u117 Z1058 117),(R Z5501 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u102 Z1973 102),Z6468,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2781 117),Z7205,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z546,(R Z4363 u91 91),Z546,Z546⟩,⟨(R u57 Z1239 57),(R Z5827 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,Z6664,Z2161,Z2161⟩,⟨(R u57 Z3013 57),Z7392,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4720,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1495,Z6102,Z1495,Z1495⟩,⟨(R u48 Z2360 48),Z6845,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3390,Z7594,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3649,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z888,Z5192,Z888,Z888⟩,⟨Z1789,Z6320,Z1789,Z1789⟩,⟨(R Z2660 u123 123),Z7079,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z372 68),Z3883,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1113,Z5565,Z1113,Z1113⟩,⟨Z2009,Z6524,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z7244,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4548,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1305,Z5954,Z1305,Z1305⟩,⟨Z2210,Z6732,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7428,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z714,Z4975,Z714,Z714⟩,⟨Z1531,Z6148,Z1531,Z1531⟩,⟨(R u48 Z2410 48),Z6910,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,Z7685,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,Z7788,(R u1 Z18 1)⟩,⟨Z739,(R Z5042 u114 114),Z739,Z739⟩,⟨(R u96 Z1589 96),Z6206,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2449 u112 112),Z6938,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3739,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z970,Z5389,Z970,Z970⟩,⟨(R u4 Z1838 4),Z6370,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z7150,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,⟨(R u87 Z1172 87),Z5752,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2066,Z6562,Z2066,Z2066⟩,⟨Z2908,Z7290,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z629 78),Z4618,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1350,Z6016,Z1350,Z1350⟩,⟨(R u48 Z2253 48),Z6767,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7466,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3577,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z755,(R Z5088 u91 91),Z755,Z755⟩,⟨(R (R u96 Z1655 96) u128 128),Z6250,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u48 Z2467 48),Z6992,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z302 u23 23),Z3799,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u68 Z1010 68),(R Z5463 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1957 102),Z6430,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z4296,Z493,Z493⟩,⟨(R u87 Z1212 87),Z5792,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u121 Z2126 121),Z6630,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z7339,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4690 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6061,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2325,Z6808,Z2325,Z2325⟩,⟨Z3359,Z7528,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u65 Z840 65),Z5156,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),Z6294,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2576,Z7043,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5508 u91 91),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1977,Z6482,Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z7227,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4382,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u57 Z1253 57),Z5834,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2175,Z6680,Z2175,Z2175⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7400,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z702 78),Z4905,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1499,Z6114,Z1499,Z1499⟩,⟨(R u102 (R u78 Z2392 78) 102),Z6885,(R u102 (R u78 Z2392 78) 102),(R u102 (R u78 Z2392 78) 102)⟩,⟨Z3417,Z7633,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3684,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z911,(R Z5326 u91 91),Z911,Z911⟩,⟨Z1803,Z6328,Z1803,Z1803⟩,⟨Z2667,Z7087,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z379 68),Z4052,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1123,Z5579,Z1123,Z1123⟩,⟨Z2013,Z6538,Z2013,Z2013⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7250,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4552,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1316,Z5966,Z1316,Z1316⟩,⟨Z2216,Z6736,Z2216,Z2216⟩,⟨(R u64 Z3171 64),Z7434,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z718,Z5004,Z718,Z718⟩,⟨(R u96 Z1539 96),Z6160,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2414,Z6915,Z2414,Z2414⟩,⟨Z3467,Z7702,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,Z7824,(R u65 Z24 65)⟩,⟨Z743,Z5050,Z743,Z743⟩,⟨(R u96 Z1633 96),Z6214,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u48 Z2455 48),Z6943,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z228,Z3775,Z228,Z228⟩,⟨(R u4 Z980 4),(R Z5403 u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6382,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2732 53),Z7173,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4186,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1178 87),Z5760,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u57 Z2086 57),Z6586,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z7296,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4641,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1367,Z6030,Z1367,Z1367⟩,⟨Z2272,Z6777,Z2272,Z2272⟩,⟨Z3321,Z7475,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u48 Z767 48),Z5107,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7005,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u87 Z315 87),Z3808,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u68 Z1016 68),(R Z5476 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1964 102),Z6442,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 Z2751 117),Z7194,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨(R u87 Z1218 87),(R Z5805 u114 114),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2143,Z6644,Z2143,Z2143⟩,⟨(R u57 Z2952 57),Z7350,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4706,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1453,Z6078,Z1453,Z1453⟩,⟨Z2344,Z6822,Z2344,Z2344⟩,⟨Z3376,Z7553,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3635,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u65 Z851 65),Z5171,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1743 102),Z6306,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2613,Z7058,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1087,(R Z5545 u114 114),Z1087,Z1087⟩,⟨Z1990,Z6494,Z1990,Z1990⟩,⟨(R u53 Z2809 53),Z7231,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4406,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1279 121),(R Z5858 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u122 122),Z6694,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7409,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨Z706,Z4920,Z706,Z706⟩,⟨Z1509,Z6126,Z1509,Z1509⟩,⟨(R u48 Z2402 48),Z6899,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,Z7656,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z916 u114 114),(R Z5334 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1814 u100 100),Z6338,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2679,Z7108,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z4113,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1127,Z5586,Z1127,Z1127⟩,⟨Z2023,Z6545,Z2023,Z2023⟩,⟨(R u64 Z2874 64),Z7254,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z613,Z4574,Z613,Z613⟩,⟨Z1322,Z5978,Z1322,Z1322⟩,⟨Z2222,Z6746,Z2222,Z2222⟩,⟨(R (R Z3206 u122 122) u128 128),Z7442,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z723,Z5012,Z723,Z723⟩,⟨(R u78 Z1546 78),Z6174,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2418,Z6923,Z2418,Z2418⟩,⟨Z3472,Z7738,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,Z7760,(R u1 Z8 1)⟩,⟨Z731,Z5021,Z731,Z731⟩,⟨Z1572,Z6189,Z1572,Z1572⟩,⟨Z2440,Z6929,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z181 1),Z3722,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z940 u23 23),Z5372,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1827 4),Z6358,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2697 124),Z7116,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4119,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u87 Z1160 87),Z5730,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2028,Z6552,Z2028,Z2028⟩,⟨Z2882,Z7266,Z2882,Z2882⟩⟩,⟨⟨(R Z620 u14 14),Z4585,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1339 u122 122),Z5994,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2238 u123 123),Z6753,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3237,Z7450,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z7840,(R u65 Z29 65)⟩,⟨Z748,Z5077,Z748,Z748⟩,⟨(R u96 Z1640 96),Z6226,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6975,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3784,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u4 Z989 4),Z5413,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1911 117),Z6406,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2739 117),Z7180,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4272,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1195,(R Z5777 u114 114),Z1195,Z1195⟩,⟨(R u121 Z2112 121),Z6606,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2927 57),Z7301,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4648,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1418 u60 60),Z6042,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2299,Z6783,Z2299,Z2299⟩,⟨Z3337,Z7483,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3593,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z790 96),(R Z5142 u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1700 65),Z6270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7032,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u87 Z323 87),Z3833,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u53 Z1043 53),(R (R Z5494 u91 91) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z1969 102),Z6460,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2758 53),Z7200,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4338 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1226 96),Z5816,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2154,Z6658,Z2154,Z2154⟩,⟨(R u57 Z3010 57),Z7384,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4716,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1473,Z6090,Z1473,Z1473⟩,⟨(R u48 Z2349 48),Z6835,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7568,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z882,Z5186,Z882,Z882⟩,⟨Z1782,Z6314,Z1782,Z1782⟩,⟨Z2645,Z7071,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z366 68),Z3880,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1100,Z5557,Z1100,Z1100⟩,⟨Z2004,Z6512,Z2004,Z2004⟩,⟨(R u117 Z2834 117),Z7238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4419,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1300,Z5868,Z1300,Z1300⟩,⟨Z2196,Z6725,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7425,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z711,(R (R Z4960 u91 91) u114 114),Z711,Z711⟩,⟨(R u96 Z1528 96),Z6138,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u48 Z2407 48),Z6907,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3441,Z7674,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,Z7782,(R u1 Z14 1)⟩,⟨Z736,Z5032,Z736,Z736⟩,⟨(R u96 Z1582 96),Z6195,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2445,Z6935,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z206 65),Z3735,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z950 87),Z5381,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1834 4),Z6364,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),Z7135,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4134,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1165 87),Z5746,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2053 u38 38),Z6558,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2904,Z7280,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z626 78),Z4592,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨(R Z3263 u123 123),Z7458,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z752,Z5084,Z752,Z752⟩,⟨(R u96 Z1649 96),Z6242,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6982,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3793,(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨(R u68 Z1004 68),(R Z5429 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 Z1951 102),Z6418,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2743 117),Z7185,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z479 78),Z4284,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1208 u32 32),Z5784,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z6620,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z7310,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4680 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6054,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2319,Z6791,Z2319,Z2319⟩,⟨Z3353,Z7509,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3599,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z811,Z5149,Z811,Z811⟩,⟨Z1720,Z6282,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7040,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1059 117),(R Z5502 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u102 Z1974 102),Z6470,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z7216,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4364 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1242 57),Z5830,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6666,Z2164,Z2164⟩,⟨(R u57 Z3014 57),Z7395,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4730,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1496,Z6106,Z1496,Z1496⟩,⟨(R u102 Z2379 102),Z6878,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3412,Z7595,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z892,(R Z5313 u91 91),Z892,Z892⟩,⟨Z1790,Z6322,Z1790,Z1790⟩,⟨(R Z2661 u123 123),Z7080,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z373 68),Z3884,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1114,(R Z5572 u114 114),Z1114,Z1114⟩,⟨Z2010,Z6533,Z2010,Z2010⟩,⟨(R u117 Z2844 117),Z7245,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4549,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1310,Z5958,Z1310,Z1310⟩,⟨Z2212,Z6733,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7430,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z715,Z4977,Z715,Z715⟩,⟨(R u78 Z1532 78),Z6150,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2411 48),Z6911,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,Z7690,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7792,(R u65 Z20 65)⟩,⟨Z740,(R Z5045 u114 114),Z740,Z740⟩,⟨(R u87 Z1593 87),Z6210,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R Z2450 u112 112),Z6939,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3741,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z973 4),Z5393,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z6374,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),Z7159,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z440,Z4174,Z440,Z440⟩,⟨(R u87 Z1175 87),Z5753,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u102 Z2072 102),Z6570,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2909 u128 128),Z7293,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4620,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1358,Z6018,Z1358,Z1358⟩,⟨(R u48 Z2255 48),Z6768,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7469,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3578,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z756,(R Z5100 u91 91),Z756,Z756⟩,⟨(R (R u96 Z1656 96) u128 128),Z6253,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6995,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z303,Z3801,Z303,Z303⟩,⟨(R u68 Z1012 68),(R Z5469 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1961 102),Z6434,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5794,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R u121 Z2128 121),Z6634,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z7340,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4692 u114 114),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6062,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨Z3372,Z7531,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u65 Z843 65),Z5163,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z6298,Z1736,Z1736⟩,⟨Z2581,Z7049,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u117 Z1067 117),(R Z5536 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,Z6484,Z1982,Z1982⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7228,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1268 121),Z5837,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,Z6682,Z2177,Z2177⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7401,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4906 u91 91),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1500,Z6118,Z1500,Z1500⟩,⟨(R u78 Z2393 78),Z6886,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3418,Z7643,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3686,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z913 u114 114),Z5329,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1805,Z6330,Z1805,Z1805⟩,⟨Z2669,Z7091,Z2669,Z2669⟩⟩,⟨⟨Z384,Z4060,Z384,Z384⟩,⟨Z1124,Z5580,Z1124,Z1124⟩,⟨Z2018,Z6540,Z2018,Z2018⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7251,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z599,Z4560,Z599,Z599⟩,⟨Z1317,Z5970,Z1317,Z1317⟩,⟨Z2217,Z6737,Z2217,Z2217⟩,⟨(R u64 Z3174 64),Z7435,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z719,Z5007,Z719,Z719⟩,⟨(R u96 (R u78 Z1540 78) 96),Z6162,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2415,Z6917,Z2415,Z2415⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,Z7830,(R u65 Z25 65)⟩,⟨Z744,Z5052,Z744,Z744⟩,⟨(R u96 Z1634 96),Z6218,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u48 Z2456 48),Z6944,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3778,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u4 Z982 4),(R Z5406 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6386,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2735 53),Z7174,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4188,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1179 87),Z5763,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2089 57),Z6590,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z7297,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4642,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z6779,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3323,Z7476,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z5109 u114 114),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),Z6262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2472 48),Z7006,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z316,Z3823,Z316,Z316⟩,⟨Z1023,(R Z5479 u91 91),Z1023,Z1023⟩,⟨(R u102 Z1965 102),Z6450,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2752 117),Z7195,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z518,Z4311,Z518,Z518⟩,⟨(R u96 Z1219 96),(R Z5806 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2145,Z6646,Z2145,Z2145⟩,⟨(R u57 Z2953 57),Z7359,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4708,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1469,Z6080,Z1469,Z1469⟩,⟨Z2345,Z6823,Z2345,Z2345⟩,⟨Z3378,Z7554,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u65 Z854 65),(R Z5179 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6308,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2622,Z7062,Z2622,Z2622⟩⟩,⟨⟨(R u4 Z352 4),Z3876,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1088,Z5547,Z1088,Z1088⟩,⟨Z1995,Z6496,Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7232,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4414,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1280 121),(R Z5859 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z6702,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3105,Z7411,Z3105,Z3105⟩⟩,⟨⟨Z707,Z4938,Z707,Z707⟩,⟨Z1518,Z6128,Z1518,Z1518⟩,⟨(R u48 Z2403 48),Z6901,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3425,Z7660,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3708,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z917,Z5336,Z917,Z917⟩,⟨(R Z1815 u100 100),Z6340,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2689,Z7110,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z396 1),Z4114,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1128,Z5717,Z1128,Z1128⟩,⟨Z2024,Z6546,Z2024,Z2024⟩,⟨(R u64 Z2876 64),Z7255,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z614,Z4581,Z614,Z614⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨Z2224,Z6748,Z2224,Z2224⟩,⟨(R (R Z3207 u122 122) u128 128),Z7444,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z724,Z5013,Z724,Z724⟩,⟨Z1553,Z6176,Z1553,Z1553⟩,⟨Z2420,Z6924,Z2420,Z2420⟩,⟨Z3477,Z7754,Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,Z7763,(R u1 Z9 1)⟩,⟨Z732,Z5027,Z732,Z732⟩,⟨(R (R Z1574 u23 23) u32 32),Z6190,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2441,Z6930,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z186 1),Z3726,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z941,(R Z5376 u114 114),Z941,Z941⟩,⟨(R u4 Z1828 4),Z6361,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2701 124),Z7118,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4120,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u87 Z1161 87),Z5731,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2029,Z6553,Z2029,Z2029⟩,⟨Z2895,Z7272,Z2895,Z2895⟩⟩,⟨⟨(R Z621 u14 14),Z4586,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1340 u122 122),Z5996,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2239 u123 123),Z6754,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7455,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z7843,(R u65 Z30 65)⟩,⟨Z749,Z5078,Z749,Z749⟩,⟨(R u96 Z1643 96),Z6234,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z6978,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3786,(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨(R u4 Z990 4),Z5414,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1913 117),Z6409,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z7181,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4274,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1198,(R Z5778 u114 114),Z1198,Z1198⟩,⟨(R u121 Z2115 121),Z6610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2928 57),Z7303,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4674 u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6044,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2302,Z6785,Z2302,Z2302⟩,⟨Z3341,Z7486,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3594,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z792 96),Z5143,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1706,Z6272,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 Z327 87),Z3835,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5497 u91 91) u114 114),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u102 Z1971 102),Z6462,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2760 53),Z7203,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4350 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1228 96),(R Z5823 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2157,Z6660,Z2157,Z2157⟩,⟨(R u57 Z3011 57),Z7385,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4718,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1479,Z6092,Z1479,Z1479⟩,⟨(R u48 Z2351 48),Z6836,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3386,Z7578,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z885,Z5188,Z885,Z885⟩,⟨Z1787,Z6316,Z1787,Z1787⟩,⟨Z2649,Z7072,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z367 68),Z3881,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1101,Z5558,Z1101,Z1101⟩,⟨Z2007,Z6518,Z2007,Z2007⟩,⟨(R u117 Z2835 117),Z7239,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4420,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1302,Z5871,Z1302,Z1302⟩,⟨Z2198,Z6729,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7426,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z712,(R Z4964 u91 91),Z712,Z712⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6142,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2408 48),Z6908,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,Z7675,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,Z7783,(R u1 Z15 1)⟩,⟨Z737,Z5034,Z737,Z737⟩,⟨(R u96 (R u87 Z1587 87) 96),Z6196,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2446,Z6936,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z207 65),Z3737,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z956 87),Z5382,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1836 4),Z6366,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7141,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4150,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1166 87),Z5748,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u102 Z2059 102),Z6560,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2906 u128 128),Z7281,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4600 u114 114),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1348,Z6010,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6761,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u64 Z3266 64),Z7459,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z753,Z5086,Z753,Z753⟩,⟨(R u96 Z1653 96),Z6246,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z6988,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3794,(R u102 (R u78 Z274 78) 102),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u68 Z1006 68),(R Z5430 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1952 102),Z6422,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u117 Z2744 117),Z7186,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4290 u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z5785,(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R u121 Z2123 121),Z6622,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z7329,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4686 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u124 Z1435 124),Z6056,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2320,Z6797,Z2320,Z2320⟩,⟨Z3355,Z7512,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3601,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u1 Z814 1),Z5153,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z6284,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7041,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5504 u91 91),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u102 Z1975 102),Z6474,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2783 117),Z7217,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4366 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1244 57),Z5831,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2166,Z6674,Z2166,Z2166⟩,⟨(R u57 Z3015 57),Z7398,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4731,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨(R u78 Z2381 78),Z6881,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3413,Z7602,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3682,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z895,(R Z5322 u91 91),Z895,Z895⟩,⟨Z1791,Z6324,Z1791,Z1791⟩,⟨(R Z2665 u123 123),Z7085,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z377 68),Z3885,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1119,(R Z5575 u114 114),Z1119,Z1119⟩,⟨Z2011,Z6534,Z2011,Z2011⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7248,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4550,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1311,Z5962,Z1311,Z1311⟩,⟨Z2214,Z6734,Z2214,Z2214⟩,⟨Z3158,Z7431,Z3158,Z3158⟩⟩,⟨⟨Z716,Z4978,Z716,Z716⟩,⟨(R u78 Z1534 78),Z6154,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2412,Z6913,Z2412,Z2412⟩,⟨Z3463,Z7694,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,Z7815,(R u65 Z21 65)⟩,⟨Z741,(R Z5046 u114 114),Z741,Z741⟩,⟨(R u87 Z1594 87),Z6212,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2451 u112 112),Z6940,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3756,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z976 4),Z5395,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z6378,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z7161,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z450,Z4182,Z450,Z450⟩,⟨(R u87 Z1176 87),(R Z5755 u114 114),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6578,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z2910 u128 128),Z7294,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),Z4632,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1363,Z6020,Z1363,Z1363⟩,⟨(R Z2266 u60 60),Z6773,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,Z7472,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3581,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z758,(R Z5101 u91 91),Z758,Z758⟩,⟨(R (R u96 Z1657 96) u128 128),Z6254,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u48 Z2469 48),Z6997,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z304 u23 23),Z3803,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u68 Z1013 68),(R Z5471 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1962 102),Z6438,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2749 117),Z7192,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z514,Z4308,Z514,Z514⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5795,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2136,Z6638,Z2136,Z2136⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7341,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z688 78),Z4702,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1447,Z6070,Z1447,Z1447⟩,⟨Z2336,Z6820,Z2336,Z2336⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3632,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u65 Z845 65),Z5164,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1737 u38 38),Z6302,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2582,Z7051,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u117 Z1069 117),Z5540,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,Z6486,Z1984,Z1984⟩,⟨Z2806,Z7229,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),(R Z4398 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1270 121),(R Z5855 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z6690,Z2180,Z2180⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7405,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z704 78),Z4907,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1505,Z6122,Z1505,Z1505⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6889,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3420,Z7649,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3689,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z914 u114 114),Z5330,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1808,Z6334,Z1808,Z1808⟩,⟨Z2670,Z7096,Z2670,Z2670⟩⟩,⟨⟨Z387,Z4088,Z387,Z387⟩,⟨Z1125,Z5582,Z1125,Z1125⟩,⟨Z2021,Z6541,Z2021,Z2021⟩,⟨Z2859,Z7252,Z2859,Z2859⟩⟩,⟨⟨Z611,(R Z4566 u114 114),Z611,Z611⟩,⟨Z1319,Z5972,Z1319,Z1319⟩,⟨Z2219,Z6738,Z2219,Z2219⟩,⟨Z3183,Z7438,Z3183,Z3183⟩⟩,⟨⟨Z720,Z5010,Z720,Z720⟩,⟨(R u96 (R u78 Z1542 78) 96),Z6164,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2416,Z6920,Z2416,Z2416⟩,⟨Z3470,Z7727,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,Z7833,(R u65 Z26 65)⟩,⟨Z745,Z5053,Z745,Z745⟩,⟨(R u96 Z1635 96),Z6220,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6949,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3780,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u4 Z984 4),(R Z5407 u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6390,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2736 53),Z7176,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z464,(R Z4254 u91 91),Z464,Z464⟩,⟨(R u87 Z1180 87),Z5766,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 Z2095 57),Z6592,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z7298,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z637,Z4643,Z637,Z637⟩,⟨Z1396,Z6036,Z1396,Z1396⟩,⟨(R u124 Z2284 124),Z6780,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3325,Z7477,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z785 78),Z5111,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1689 65),Z6264,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7014,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u87 Z317 87),Z3826,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u53 Z1030 53),(R Z5480 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u102 Z1966 102),Z6453,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2754 53),Z7196,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z532,Z4312,Z532,Z532⟩,⟨(R u96 Z1222 96),Z5809,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2147,Z6648,Z2147,Z2147⟩,⟨(R u57 Z2954 57),Z7367,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4713,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1470,Z6082,Z1470,Z1470⟩,⟨Z2346,Z6826,Z2346,Z2346⟩,⟨Z3380,Z7557,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z859,(R Z5181 u114 114),Z859,Z859⟩,⟨Z1765,Z6309,Z1765,Z1765⟩,⟨Z2623,Z7068,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z353 4),Z3877,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1090,Z5549,Z1090,Z1090⟩,⟨Z1998,Z6498,Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z7234,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4416,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1282 u91 91),(R Z5862 u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2187 u122 122),Z6704,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7413,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z708,Z4950,Z708,Z708⟩,⟨(R (R Z1524 u14 14) u32 32),Z6129,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u48 Z2404 48),Z6902,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3427,Z7665,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z175,Z3710,Z175,Z175⟩,⟨Z926,Z5338,Z926,Z926⟩,⟨(R Z1816 u100 100),Z6342,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2690 u60 60),Z7111,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z398 1),Z4115,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u87 Z1156 87),(R Z5719 u114 114),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2025,Z6548,Z2025,Z2025⟩,⟨(R u64 Z2877 64),Z7261,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z615,Z4582,Z615,Z615⟩,⟨(R Z1336 u122 122),Z5986,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2230,Z6749,Z2230,Z2230⟩,⟨(R Z3208 u128 128),Z7447,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z725,Z5017,Z725,Z725⟩,⟨Z1565,Z6178,Z1565,Z1565⟩,⟨Z2421,Z6925,Z2421,Z2421⟩,⟨Z3481,Z7755,Z3481,Z3481⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30645 ok30645)
