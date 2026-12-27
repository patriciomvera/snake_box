import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s31471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 5234933767) (lf 114361557975096) (lf 90117)) (node (lf 8486285992611741450374) (lf 8043618180232095678508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 126458064961614) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523800663) (lf 6125039686479826386958) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476770955) (lf 94561624227868) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 1144009971320078382) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311307415701) (lf 139654889193596) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293461) (lf 6493992585651732906004) (lf 3293461) (lf 3293461))) (node (node (lf 12013723795) (lf 14362001436) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 119858847760436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053766861) (lf 1022418282294476848) (lf 139103053766861) (lf 139103053766861)) (node (lf 3375437) (lf 101165136543766) (lf 3375437) (lf 3375437))) (node (node (lf 119859250872458) (lf 8043618172535514284062) (lf 119859250872458) (lf 119859250872458)) (node (lf 103366442483872) (lf 1144052852273938486) (lf 103366442483872) (lf 103366442483872)) (node (lf 1024109) (lf 82472767504396) (lf 1024109) (lf 1024109)) (node (lf 3539327) (lf 14765260832) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204359) (lf 123154362794062) (lf 120959567183934) (lf 1204359)) (node (lf 3959775243) (lf 8043744281021662281772) (lf 3959775243) (lf 3959775243)) (node (lf 12322920481182758551566) (lf 139653412798542) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056411) (lf 7305658328797149446158) (lf 2056411) (lf 2056411))) (node (node (lf 112711552868493) (lf 981883680853491740) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 9371954891426951331886) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1022431474152505358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178789) (lf 7231952420594004721684) (lf 3178789) (lf 3178789))) (node (node (lf 954862087049461892) (lf 138553901154332) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104750433446281258) (lf 954865381221548086) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101305049) (lf 15235252284) (lf 15101305049) (lf 15101305049)) (node (lf 3277145) (lf 114359276273686) (lf 3277145) (lf 3277145))) (node (node (lf 1288063580368977934) (lf 1144001175227056158) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111747289283) (lf 8265096210403906191418) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449731119) (lf 7674593209172499939340) (lf 7449731119) (lf 7449731119)) (node (lf 138546786828295) (lf 14765293604) (lf 138546786828295) (lf 138546786828295)))) (node (node (node (lf 1613957) (lf 1135024762902249558) (lf 14765654096) (lf 1613957)) (node (lf 90673421184014633310388236) (lf 810743594062610478) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1008921229187940496) (lf 139652204838996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 14093884496544902529086) (lf 936826793187852302) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 783705509597364358) (lf 139646432886812) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 837768498751226002) (lf 7527109350565335220276) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 1022405086409916438) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375413) (lf 118757188632596) (lf 3375413) (lf 3375413))) (node (node (lf 1253401) (lf 6862972508620426952734) (lf 1253401) (lf 1253401)) (node (lf 11658617006051033448476) (lf 119852807864374) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1108016365720846534) (lf 15235481688) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 6789194540624220913696) (lf 3457387) (lf 3457387))) (node (node (lf 15100813471) (lf 9371954882630858309662) (lf 15100813471) (lf 15100813471)) (node (lf 1035945575462789254) (lf 15436562490) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 679987) (lf 7674692288364302270476) (lf 679987) (lf 679987)) (node (lf 126454441500702) (lf 114360350015526) (lf 126454441500702) (lf 126454441500702)))) (node (node (node (lf 1646727) (lf 17046683655) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 1144009971319881774) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569875) (lf 9298167939321234718810) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 11879456911) (lf 1135019264605519900) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 963869282075787316) (lf 103916265447573) (lf 103916265447573)) (node (lf 977398781112287384) (lf 1022425977802244128) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3522875) (lf 6789149499130388987926) (lf 3522875) (lf 3522875))) (node (node (lf 12416393365) (lf 9371756724247253647390) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705583) (lf 1135024762163740726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 6124985642184786214924) (lf 1958125) (lf 1958125)) (node (lf 3449251) (lf 7969840204539308245024) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552483) (lf 7822230229749414133804) (lf 95119098552483) (lf 95119098552483)) (node (lf 14698504387) (lf 9298122895628379537484) (lf 14698504387) (lf 14698504387)) (node (lf 9224480056518695862450) (lf 14765096972) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 837765197128482862) (lf 114361021104176) (lf 837765197128482862) (lf 837765197128482862))))) (node (node (node (node (lf 286727) (lf 138547391594550) (lf 882808885621538876) (lf 286727)) (node (lf 11342766245) (lf 9371783753541599313964) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 14362001486) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783959) (lf 720654009865863182) (lf 17114783959) (lf 17114783959))) (node (node (lf 13624270987) (lf 981879282806915100) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 9371900848231422787630) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 1022407284762116108) (lf 134704470204565) (lf 134704470204565)) (node (lf 3277079) (lf 7674584206371291693076) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 1008926169741606940) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329612) (lf 124809335144496) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3457359) (lf 990895282181341206) (lf 3457359) (lf 3457359))) (node (node (lf 33537319477261) (lf 918821190637289502) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 8265060181606887161914) (lf 13624713411) (lf 13624713411)) (node (lf 8389500973) (lf 6789122472035066576908) (lf 8389500973) (lf 8389500973)) (node (lf 95666437472284) (lf 96768029491236) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 1597579) (lf 138547525812302) (lf 120960775290942) (lf 1597579)) (node (lf 11611234443) (lf 119858310889516) (lf 11611234443) (lf 11611234443)) (node (lf 6510223439) (lf 1035945576267169876) (lf 6510223439) (lf 6510223439)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 918828891648401540) (lf 1135006070465789980) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 1135033561612517422) (lf 11879686289) (lf 11879686289)) (node (lf 135804250415303) (lf 15234875406) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326245) (lf 101165002326036) (lf 3326245) (lf 3326245))) (node (node (lf 47832447049751) (lf 6641602572536254922782) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126003273486450858) (lf 12482723894) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101304993) (lf 15235317828) (lf 15101304993) (lf 15101304993)) (node (lf 3473755) (lf 6789140497428692369440) (lf 3473755) (lf 3473755))) (node (node (lf 87971601760398) (lf 116558836432926) (lf 87971601760398) (lf 87971601760398)) (node (lf 954873085387358340) (lf 8265105217603160948794) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139654017630382) (lf 792710504392294412) (lf 139654017630382) (lf 139654017630382)) (node (lf 139647037456412) (lf 96768163708966) (lf 139647037456412) (lf 139647037456412)))) (node (node (node (lf 581639) (lf 15033475168) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 9297969756748374245422) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151171) (lf 119861129461846) (lf 5839151171) (lf 5839151171)) (node (lf 17114783983) (lf 7969885230639977381902) (lf 17114783983) (lf 17114783983))) (node (node (lf 1140973581) (lf 963872580610506780) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 8043618184630142189620) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385241) (lf 1022425977131155478) (lf 5973385241) (lf 5973385241)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031))) (node (node (lf 5972893719) (lf 7895990176750040891422) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 138546787237942) (lf 16980091067) (lf 16980091067)) (node (lf 9076870067985174806694) (lf 5903597691702104670220) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7969786161343779700768) (lf 3408241) (lf 3408241))) (node (node (lf 2617548835) (lf 1135033560538775582) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 954875276826361932) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 936825693676224524) (lf 2007267) (lf 2007267)) (node (lf 1144001175831429150) (lf 7674674293757002055728) (lf 1144001175831429150) (lf 1144001175831429150)))) (node (node (node (lf 1646725) (lf 86865042718748) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 102266258800686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972254741) (lf 139652607492186) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 6125039689778361270292) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 123151745400860) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 126455917428788) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547387064394) (lf 120957017284640) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244351) (lf 7969741119849947774998) (lf 3244351) (lf 3244351))) (node (node (lf 7969822190145161576596) (lf 954849988058726430) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 126458467663926) (lf 69823216672799) (lf 69823216672799)) (node (lf 1941675) (lf 666609714825691148) (lf 1941675) (lf 1941675)) (node (lf 3391869) (lf 936836688792502304) (lf 3391869) (lf 3391869))) (node (node (lf 774711505958748292) (lf 9371756731943835041836) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 6789068429939049660430) (lf 958517) (lf 958517)) (node (lf 837768495663366196) (lf 846777889176649784) (lf 837768495663366196) (lf 837768495663366196))))) (node (node (node (node (lf 548875) (lf 981886982274367546) (lf 12616974396) (lf 548875)) (node (lf 12416524453) (lf 963864884029276204) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 1135026961187029070) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 729145) (lf 7969714093854136991758) (lf 729145) (lf 729145))) (node (node (lf 42333143932939) (lf 1144008871808172060) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781442908838841073806) (lf 9371909855430677545006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9002984002601856041108) (lf 1022420478901846028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3359007) (lf 6789194534027151147028) (lf 3359007) (lf 3359007))) (node (node (lf 83418980732527781374738436) (lf 1144034160575987740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405154423445291032) (lf 15436513332) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1135030266232471756) (lf 1022420481854636088) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3391829) (lf 10066837526) (lf 3391829) (lf 3391829))) (node (node (lf 1279055281669775372) (lf 1035940075085070366) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 8338874188302428700867) (lf 954865381221711930) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 7674566187574735667212) (lf 15906480301) (lf 15906480301)) (node (lf 8925921308) (lf 7674692301558441803812) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 7158066364012550996100) (lf 14228185172) (lf 990906280384790596) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1035951071141036076) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632502292496) (lf 119860995244116) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980549853) (lf 7305739393590442262542) (lf 16980549853) (lf 16980549853))) (node (node (lf 43433863667727) (lf 5234933788) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 98961281433652) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1022418280415428628) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309863) (lf 990895282047123476) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279848181766) (lf 7895981169550786134046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 68723570860085) (lf 963882476215304246) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101206689) (lf 972891875365814352) (lf 15101206689) (lf 15101206689)) (node (lf 3375457) (lf 990882088712699936) (lf 3375457) (lf 3375457))) (node (node (lf 53328528777241) (lf 8043744273325080887326) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 8265123232001670463546) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 958563) (lf 96766418878476) (lf 958563) (lf 958563)) (node (lf 783713205641134110) (lf 846767993571999782) (lf 783713205641134110) (lf 783713205641134110)))) (node (node (node (lf 1630343) (lf 1884165) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 95662746550318) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1035951073959608406) (lf 14430150867) (lf 14430150867)) (node (lf 2072801) (lf 114358739402766) (lf 2072801) (lf 2072801))) (node (node (lf 2214731789) (lf 1135009369000722460) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337364) (lf 918833285265195060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441764553) (lf 16845553686) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227961) (lf 7305631311597431685142) (lf 3227961) (lf 3227961))) (node (node (lf 3825475609) (lf 810734797969588254) (lf 3825475609) (lf 3825475609)) (node (lf 16980091061) (lf 1008922871206674486) (lf 16980091061) (lf 16980091061)) (node (lf 892971) (lf 639588117061419020) (lf 892971) (lf 892971)) (node (lf 3359091) (lf 828750296527601696) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 6862972516317008347180) (lf 11476983971) (lf 11476983971)) (node (lf 972891882211819716) (lf 126457528041548) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2023651) (lf 7969876222341210996748) (lf 2023651) (lf 2023651)) (node (lf 918828891043889196) (lf 7969840213335401267248) (lf 918828891043889196) (lf 918828891043889196)))) (node (node (node (lf 1384601) (lf 963857187447488540) (lf 1384601) (lf 1384601)) (node (lf 26941189349391) (lf 8043699246124900122670) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237843) (lf 15436873824) (lf 121510599237843) (lf 121510599237843)) (node (lf 3162383) (lf 720657308400746516) (lf 3162383) (lf 3162383))) (node (node (lf 7674638256168252850316) (lf 139646433083420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 8265096207105371308084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 1022418281489170468) (lf 14832853203) (lf 14832853203)) (node (lf 3195205) (lf 6936768487716607623190) (lf 3195205) (lf 3195205))) (node (node (lf 14698143883) (lf 10603642910) (lf 14698143883) (lf 14698143883)) (node (lf 11732696719070564040734) (lf 126458870366262) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1958059) (lf 990873291277369356) (lf 1958059) (lf 1958059)) (node (lf 3506557) (lf 7674728328156437577760) (lf 3506557) (lf 3506557))) (node (node (lf 1368103) (lf 963864884029079596) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 138552156323916) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980549845) (lf 990873291411587086) (lf 16980549845) (lf 16980549845)) (node (lf 1008905281637974068) (lf 103366441533496) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 1138821) (lf 963882479503720524) (lf 990910677894496316) (lf 1138821)) (node (lf 3154485291) (lf 1135001672419491884) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1144037459110920270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007707) (lf 90169483231246) (lf 1007707) (lf 1007707))) (node (node (lf 81000833945388945089052676) (lf 126455514513436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 9371927869829187059758) (lf 1450033) (lf 1450033)) (node (lf 48934106587159) (lf 1022405085873045518) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211553) (lf 7969786154746709934100) (lf 3211553) (lf 3211553))) (node (node (lf 117110136316053) (lf 1144037459110920220) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 1144040761269927988) (lf 1531963) (lf 1531963)) (node (lf 193520556769312) (lf 124809335210040) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359063) (lf 990900779739562006) (lf 3359063) (lf 3359063))) (node (node (lf 34636831121431) (lf 963857187447881758) (lf 34636831121431) (lf 34636831121431)) (node (lf 1459208065340948484) (lf 12482887738) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 909391) (lf 7231862344203410636812) (lf 909391) (lf 909391)) (node (lf 229383) (lf 11006361636) (lf 229383) (lf 229383)))) (node (node (node (lf 565253) (lf 14362386518) (lf 118760544075846) (lf 565253)) (node (lf 33538393350181) (lf 138550008840236) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229187940496) (lf 123159530176596) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16980353213) (lf 7674692289463813898254) (lf 16980353213) (lf 16980353213))) (node (node (lf 96216999387275) (lf 123151745204252) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170915) (lf 12080037940) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 1022431474555158548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 9932619796) (lf 3178801) (lf 3178801))) (node (node (lf 711652314142883974) (lf 9297933719155262193694) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661785629) (lf 1135019264605519926) (lf 33538661785629) (lf 33538661785629)) (node (lf 1859779) (lf 15235416144) (lf 1859779) (lf 1859779)) (node (lf 3490145) (lf 6936723457217891975200) (lf 3490145) (lf 3490145))) (node (node (lf 10625756950164884619280) (lf 119857371365406) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023044291) (lf 123157785346106) (lf 127008023044291) (lf 127008023044291)) (node (lf 974931) (lf 7969822179145682452492) (lf 974931) (lf 974931)) (node (lf 981871586225405957) (lf 936839987327385638) (lf 981871586225405957) (lf 981871586225405957)))) (node (node (node (lf 1188963496839135236) (lf 16912449543) (lf 1188963496839135236) (lf 1188963496839135236)) (node (lf 130304007577741) (lf 1008901980485500974) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 138552827412566) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 6493929535256949604372) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 981896874993221660) (lf 5436088337) (lf 5436088337)) (node (lf 103915996995749) (lf 1035940076561465396) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622493385) (lf 1022418281220735008) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391803) (lf 87970996813846) (lf 3391803) (lf 3391803))) (node (node (lf 10805780631) (lf 7822230222052832739358) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 1144030862041055286) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 78074720927756) (lf 811083) (lf 811083)) (node (lf 3252619) (lf 990893083829141536) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 810742494550982700) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 9298113888429124780108) (lf 6107553867) (lf 6107553867)) (node (lf 2056371) (lf 990906276626694156) (lf 2056371) (lf 2056371)) (node (lf 11543814188) (lf 11811668016) (lf 11543814188) (lf 11543814188)))) (node (node (node (lf 1138699) (lf 126454440640540) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 963865983540903982) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237829) (lf 1144040764222718048) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 1220755) (lf 126458064961564) (lf 1220755) (lf 1220755)) (node (lf 34638441930775) (lf 117659824472116) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709890977997) (lf 15235055652) (lf 123709890977997) (lf 123709890977997)) (node (lf 3342661) (lf 6936804516513626652694) (lf 3342661) (lf 3342661))) (node (node (lf 102265185779850) (lf 7527109338470707314718) (lf 102265185779850) (lf 102265185779850)) (node (lf 12416589985) (lf 16912449590) (lf 12416589985) (lf 12416589985)) (node (lf 2056363) (lf 6936651388628737638412) (lf 2056363) (lf 2056363)) (node (lf 3408255) (lf 990906277968871456) (lf 3408255) (lf 3408255))) (node (node (lf 127004935774371) (lf 1144008871808253996) (lf 127004935774371) (lf 127004935774371)) (node (lf 121509793849485) (lf 9372081008709192351820) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023543) (lf 7674521152677973508110) (lf 2023543) (lf 2023543)) (node (lf 1144013270325116980) (lf 990899682509619256) (lf 1144013270325116980) (lf 1144013270325116980)))))) (node (node (node (node (node (lf 155653) (lf 116557158711350) (lf 990910677626060856) (lf 155653)) (node (lf 1035920284480454790) (lf 8264979109117012951084) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 1135023662652096590) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800631) (lf 6493974567954688507918) (lf 8523800631) (lf 8523800631))) (node (node (lf 13624254603) (lf 837764092583575580) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 116559910174766) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704738771093) (lf 1144052859253276796) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162391) (lf 6789140490831622602772) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 126458199195676) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1035947773142974516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890928845) (lf 1022420481317765168) (lf 123709890928845) (lf 123709890928845)) (node (lf 3391821) (lf 846759197478977558) (lf 3391821) (lf 3391821))) (node (node (lf 981886983952547978) (lf 8264979101420431556638) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 1597507) (lf 918836583800078394) (lf 1597507) (lf 1597507)) (node (lf 893005) (lf 6051252709085342334988) (lf 893005) (lf 893005)) (node (lf 86870344319004) (lf 6789194542823244169252) (lf 86870344319004) (lf 86870344319004)))) (node (node (node (lf 1597575) (lf 1089614) (lf 13288128574) (lf 1597575)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 1144052852273938510) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 7969741115451901263886) (lf 2056379) (lf 2056379))) (node (node (lf 774698310208405636) (lf 1008905279020367900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702697) (lf 15436464174) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419007622332438) (lf 1022435872199081998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 7674674278363839266836) (lf 3195173) (lf 3195173))) (node (node (lf 954862087250813060) (lf 139653412798492) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909034) (lf 963872580610506806) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709890961569) (lf 118753900298302) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359067) (lf 118757322850326) (lf 3359067) (lf 3359067))) (node (node (lf 10805829783) (lf 7896161313535881281566) (lf 10805829783) (lf 10805829783)) (node (lf 117111747322053) (lf 116560715481146) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114718439) (lf 7969741114352389636108) (lf 17114718439) (lf 17114718439)) (node (lf 139646432673797) (lf 6936768496512700645414) (lf 139646432673797) (lf 139646432673797)))) (node (node (node (lf 122887) (lf 1144031962157006934) (lf 14765719640) (lf 122887)) (node (lf 90673421238059478307651596) (lf 6862999539014284247086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5839167571) (lf 1135033564162654292) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884832141374) (lf 120955809021966) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 783713206245908614) (lf 918836583665713180) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482805) (lf 837768491972378676) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 1022408384944848918) (lf 5973401685) (lf 5973401685)) (node (lf 3391797) (lf 14765162516) (lf 3391797) (lf 3391797))) (node (node (lf 1677910037) (lf 7527055295275178770462) (lf 1677910037) (lf 1677910037)) (node (lf 11658900734476825231388) (lf 123151745400886) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1108016365720846502) (lf 14496522328) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539307) (lf 6936768493214165762080) (lf 3539307) (lf 3539307))) (node (node (lf 15100813457) (lf 15436333086) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 138550948364346) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111830139851395718072385586) (lf 7969840193544191967244) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1134993976442454046) (lf 118758396592166) (lf 1134993976442454046) (lf 1134993976442454046)))) (node (node (node (lf 1187973) (lf 17046757502) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 837765193437495342) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1744981) (lf 9371954915616207143002) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 990874391325884436) (lf 3211529) (lf 3211529))) (node (node (lf 14026940559) (lf 1144026463994478620) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 981883680853704756) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1022431475360464928) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244349) (lf 6936723451720333836310) (lf 3244349) (lf 3244349))) (node (node (lf 14563877013) (lf 837756396002263070) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705567) (lf 1144031961552699446) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941731) (lf 6493920523659648335884) (lf 1941731) (lf 1941731)) (node (lf 3187075) (lf 990895282852429856) (lf 3187075) (lf 3187075))) (node (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698504331) (lf 9371909871923351961676) (lf 14698504331) (lf 14698504331)) (node (lf 2007157) (lf 5903624714399380570126) (lf 2007157) (lf 2007157)) (node (lf 95666571952174) (lf 990910677089189936) (lf 95666571952174) (lf 95666571952174))))) (node (node (node (node (lf 548871) (lf 102263507501114) (lf 936852081955291196) (lf 548871)) (node (lf 11879653543) (lf 112161729380396) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 1135024762163740750) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 7231844330904412749838) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 1008900880973791260) (lf 1400971) (lf 1400971)) (node (lf 131403384938639) (lf 8043744282121173909550) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 1022413881831981068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 990882087907393556) (lf 3293463) (lf 3293463))) (node (node (lf 29139004497941) (lf 14630469660) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 1035951071677906996) (lf 3825655861) (lf 3825655861)) (node (lf 1135030266232520916) (lf 138003474677808) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3490127) (lf 103364159832086) (lf 3490127) (lf 3490127))) (node (node (lf 33537050976269) (lf 7896125284738862252062) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 112162668904506) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 6936696424625011425292) (lf 7315497005) (lf 7315497005)) (node (lf 95666571690012) (lf 7674674287159932289060) (lf 95666571690012) (lf 95666571690012)))) (node (node (node (lf 1335443) (lf 139646433083399) (lf 14496235582) (lf 1335443)) (node (lf 11745452195) (lf 9298140892434703007788) (lf 11745452195) (lf 11745452195)) (node (lf 6510223437) (lf 9298122900026426048596) (lf 6510223437) (lf 6510223437)) (node (lf 1711436586065756220) (lf 7674638246268285353998) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1171471) (lf 1144013269854748700) (lf 1171471) (lf 1171471)) (node (lf 797232803100295312) (lf 1144040760867274798) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 1022405086275698708) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162407) (lf 846758097967349780) (lf 3162407) (lf 3162407))) (node (node (lf 84022336846697872777953286) (lf 774706000950558750) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 1135009369000722486) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 1022435875957178438) (lf 15101272273) (lf 15101272273)) (node (lf 3490139) (lf 6936714450018637217824) (lf 3490139) (lf 3490139))) (node (node (lf 1318945) (lf 1035944473131647006) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 117660227125306) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 663601) (lf 7231916387398939181068) (lf 663601) (lf 663601)) (node (lf 783713199668314117) (lf 6936804525309719674918) (lf 783713199668314117) (lf 783713199668314117)))) (node (node (node (lf 1171591) (lf 15033491552) (lf 1171591) (lf 1171591)) (node (lf 95119232770189) (lf 9371756733043346669614) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 9298140915524447191126) (lf 5839151123) (lf 5839151123)) (node (lf 140204511772910) (lf 990900779202691086) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 2214731791) (lf 981886979388424220) (lf 2214731791) (lf 2214731791)) (node (lf 31339638464533) (lf 8264979113515059462196) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288921) (lf 1022435872735952918) (lf 6510288921) (lf 6510288921)) (node (lf 3424567) (lf 6789122477532624715798) (lf 3424567) (lf 3424567))) (node (node (lf 2214797333) (lf 8043564129339985739806) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 139646433083446) (lf 139100906021045) (lf 139100906021045)) (node (lf 909421) (lf 6124958620587021942796) (lf 909421) (lf 909421)) (node (lf 3457393) (lf 990888685782564896) (lf 3457393) (lf 3457393))) (node (node (lf 11208532131) (lf 1144040759793532958) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 963882476215320652) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 120955674804236) (lf 2007251) (lf 2007251)) (node (lf 783720902088310828) (lf 101166881374256) (lf 783720902088310828) (lf 783720902088310828)))) (node (node (node (lf 1253521) (lf 918821190502694940) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 9297996778346138517550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623812) (lf 1135033564565307482) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326217) (lf 6493974571253223391252) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 639004) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 1135006070466002996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 190223699632210) (lf 124809335013408) (lf 190223699632210) (lf 190223699632210)) (node (lf 3277119) (lf 990883187553255446) (lf 3277119) (lf 3277119))) (node (node (lf 12550660243) (lf 963857187447685150) (lf 12550660243) (lf 12550660243)) (node (lf 69823216607263) (lf 1135026961187029046) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958115) (lf 7231790286609372577804) (lf 1958115) (lf 1958115)) (node (lf 3416479) (lf 972865486348337184) (lf 3416479) (lf 3416479))) (node (node (lf 810740302977712260) (lf 837764092583657516) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 9298167931624653324364) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389566549) (lf 666610814337318926) (lf 8389566549) (lf 8389566549)) (node (lf 98964972617780) (lf 7674692312553558081592) (lf 98964972617780) (lf 98964972617780))))) (node (node (node (node (lf 286739) (lf 12483338298) (lf 7969930291925018607676) (lf 286739)) (node (lf 12416589993) (lf 981879282807193644) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 1144034160575987790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1693418338862694456) (lf 990879888481452046) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 42333143965709) (lf 95661135872028) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071953480082866318) (lf 119858445107246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9003002017000365523092) (lf 1022431474018287628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490079) (lf 6936768486617095995412) (lf 3490079) (lf 3490079))) (node (node (lf 83418980840614172431630340) (lf 15033171996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622761) (lf 138550545711156) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 1022425979412856888) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 7674728322658879438870) (lf 3424597) (lf 3424597))) (node (node (lf 1279055281468375052) (lf 9298077834343338311710) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1613893) (lf 963872580610670650) (lf 1613893) (lf 1613893)) (node (lf 138554371571884) (lf 990879888347234316) (lf 138554371571884) (lf 138554371571884)) (node (lf 116557158711324) (lf 990895283120865316) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 106501) (lf 1135023663256404052) (lf 114362363281476) (lf 106501)) (node (lf 12550758539) (lf 9298167914032467279916) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556937) (lf 1035947775290458196) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549821) (lf 7674674275065304383502) (lf 16980549821) (lf 16980549821))) (node (node (lf 81604190059559036492267526) (lf 116553870131228) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959873587) (lf 954862082686631988) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270019068102) (lf 846758100450377748) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3457325) (lf 103364025614356) (lf 3457325) (lf 3457325))) (node (node (lf 118207768879251) (lf 8043555122140730982430) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064438813) (lf 981896874993221686) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013430876934635680) (lf 1022435876628267088) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408225) (lf 90170691190816) (lf 3408225) (lf 3408225))) (node (node (lf 53328528777233) (lf 117658348077086) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468220762288046086) (lf 119859250413626) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 958547) (lf 6936804511016068513804) (lf 958547) (lf 958547)) (node (lf 86870478929950) (lf 7674692302657953431590) (lf 86870478929950) (lf 86870478929950)))) (node (node (node (lf 139271) (lf 1884293) (lf 139271) (lf 139271)) (node (lf 130304007577765) (lf 954858784151748654) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 9298167937122211463254) (lf 14698586323) (lf 14698586323)) (node (lf 17047716064) (lf 118756785979406) (lf 17047716064) (lf 17047716064))) (node (node (lf 3288473613) (lf 1144016568389681180) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 8043699249423435006004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441764505) (lf 1022407286104293408) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277113) (lf 7674566193072293806102) (lf 3277113) (lf 3277113))) (node (node (lf 5972959257) (lf 6862999530218191224862) (lf 5972959257) (lf 5972959257)) (node (lf 16980091053) (lf 14227767350) (lf 16980091053) (lf 16980091053)) (node (lf 909411) (lf 7674485122781442850828) (lf 909411) (lf 909411)) (node (lf 3391859) (lf 7305739403486046912544) (lf 3391859) (lf 3391859))) (node (node (lf 12013854883) (lf 1035923583349932076) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1135019264605536332) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 107761535320076) (lf 2023635) (lf 2023635)) (node (lf 94567060324396) (lf 103365904662576) (lf 94567060324396) (lf 94567060324396)))) (node (node (node (lf 1646745) (lf 981871586225405980) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 8265060175009817395246) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530437) (lf 138553498501216) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 7231844334202947633172) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 963886874261880860) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853195) (lf 1022420480512458788) (lf 14832853195) (lf 14832853195)) (node (lf 3227973) (lf 7674638250666331865110) (lf 3227973) (lf 3227973))) (node (node (lf 14698373279) (lf 126454440837150) (lf 14698373279) (lf 14698373279)) (node (lf 1548473) (lf 1135030259721961526) (lf 1548473) (lf 1548473)) (node (lf 1859787) (lf 81373255860236) (lf 1859787) (lf 1859787)) (node (lf 3539325) (lf 7969876233336327274528) (lf 3539325) (lf 3539325))) (node (node (lf 10846928735012479320070) (lf 1008900880973873196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 139651667968076) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980549813) (lf 81373390077966) (lf 16980549813) (lf 16980549813)) (node (lf 12080685108) (lf 936849882932035640) (lf 12080685108) (lf 12080685108))))) (node (node (node (node (lf 1204357) (lf 13691297868) (lf 118759872987196) (lf 1204357)) (node (lf 3959791659) (lf 1144008871808450604) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1884238) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007675) (lf 6494001589552452780046) (lf 1007675) (lf 1007675))) (node (node (lf 81000834017446539126980612) (lf 1135002771930857500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 123156980039726) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 1022408384407977998) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 990888684977258516) (lf 3244321) (lf 3244321))) (node (node (lf 810731505810817156) (lf 1884188) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665770) (lf 9372080995515052818484) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556703776) (lf 15235219512) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408215) (lf 108861718052886) (lf 3408215) (lf 3408215))) (node (node (lf 34636831121423) (lf 10603839518) (lf 34636831121423) (lf 34636831121423)) (node (lf 1459212463387459588) (lf 1135009369000886330) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 909359) (lf 7674584201973245181964) (lf 909359) (lf 909359)) (node (lf 1105948) (lf 7969930278730879074340) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1155205) (lf 14362402902) (lf 14765572166) (lf 1155205)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912656949392) (lf 9371954912317672259668) (lf 114912656949392) (lf 114912656949392)) (node (lf 9335178535360133824700) (lf 7969840194643703595022) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 96217938911371) (lf 442396) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 126455917232180) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 1022435872601735188) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244337) (lf 990906277163565076) (lf 3244337) (lf 3244337))) (node (node (lf 963853893275631750) (lf 9371720695450234617886) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 1144026463994478646) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859747) (lf 120960775381080) (lf 1859747) (lf 1859747)) (node (lf 3514795) (lf 747685503234785312) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164750401552) (lf 9298140884738121613342) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 963880284776317062) (lf 1035951072080560186) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 974899) (lf 990893082486964236) (lf 974899) (lf 974899)) (node (lf 981871586225405959) (lf 120957419634726) (lf 981871586225405959) (lf 981871586225405959)))) (node (node (node (lf 1187975) (lf 16912539772) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 11677384750) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 139652339056726) (lf 14430134467) (lf 14430134467)) (node (lf 3416479) (lf 6789077440436839301140) (lf 3416479) (lf 3416479))) (node (node (lf 5436219409) (lf 1008918473160097820) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 9298077846437966217268) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622493337) (lf 1022420480244023328) (lf 123709622493337) (lf 123709622493337)) (node (lf 3440955) (lf 6125057705276382412822) (lf 3440955) (lf 3440955))) (node (node (lf 12416393367) (lf 8043591150937750011934) (lf 12416393367) (lf 12416393367)) (node (lf 34638576148511) (lf 981902372551442486) (lf 34638576148511) (lf 34638576148511)) (node (lf 811051) (lf 5534689831825006821388) (lf 811051) (lf 811051)) (node (lf 3375481) (lf 101165807632416) (lf 3375481) (lf 3375481))) (node (node (lf 10773132750418740527108) (lf 6862999537914772619308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 9371900864724097204300) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 114358605185036) (lf 1859795) (lf 1859795)) (node (lf 11543085063) (lf 990899681972748336) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1006739467) (lf 1134993975837704220) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1008901980485697582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007239381) (lf 9372081019704308629600) (lf 134705007239381) (lf 134705007239381)) (node (lf 3195157) (lf 990879888884105236) (lf 3195157) (lf 3195157))) (node (node (lf 12013707411) (lf 1135023662652096540) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1035945574119686196) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218715) (lf 1022425978204897318) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162439) (lf 7674674279463350894614) (lf 3162439) (lf 3162439))) (node (node (lf 119857371824266) (lf 837756397344473118) (lf 119857371824266) (lf 119857371824266)) (node (lf 1515697) (lf 17046683702) (lf 1515697) (lf 1515697)) (node (lf 1663147) (lf 7674521151578461880332) (lf 1663147) (lf 1663147)) (node (lf 3441023) (lf 114359947362336) (lf 3441023) (lf 3441023))) (node (node (lf 127005338443943) (lf 7527109346167288709164) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 963886874261880910) (lf 121510062301381) (lf 121510062301381)) (node (lf 1040503) (lf 7969669057857863204878) (lf 1040503) (lf 1040503)) (node (lf 1144013270459334708) (lf 107764488110136) (lf 1144013270459334708) (lf 1144013270459334708)))))) (node (node (node (node (node (lf 90119) (lf 119855693643830) (lf 118759604551736) (lf 90119)) (node (lf 1035923583082487942) (lf 102266124582956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323533) (lf 1144030862041055310) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 6789122473134578204686) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171595) (lf 94563234840604) (lf 1171595) (lf 1171595)) (node (lf 97318524477583) (lf 1035944474205388846) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007206597) (lf 1022398488668962828) (lf 134705007206597) (lf 134705007206597)) (node (lf 3211543) (lf 738671706910261268) (lf 3211543) (lf 3211543))) (node (node (lf 1466515) (lf 1135024762163740700) (lf 1466515) (lf 1466515)) (node (lf 93696104703966975552176150) (lf 9298140896832749518900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 139103322218701) (lf 1022431476434206768) (lf 139103322218701) (lf 139103322218701)) (node (lf 3457357) (lf 7674692293861860409366) (lf 3457357) (lf 3457357))) (node (node (lf 18143888187405) (lf 9297996769550045495326) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 7896125300132025040954) (lf 4765294659) (lf 4765294659)) (node (lf 892973) (lf 6125039685380314759180) (lf 892973) (lf 892973)) (node (lf 86870478536732) (lf 6936768495413189017636) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 1204363) (lf 1105998) (lf 120960238354494) (lf 1204363)) (node (lf 11611234467) (lf 9298122878036193493036) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 8043744303011894837332) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072701) (lf 990883187016384526) (lf 2072701) (lf 2072701))) (node (node (lf 918813498284261508) (lf 12080021532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 138550143057966) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 124809334865934) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 7969822183543728963604) (lf 3227941) (lf 3227941))) (node (node (lf 1237015) (lf 1144052852273938460) (lf 1237015) (lf 1237015)) (node (lf 12685107379) (lf 981886979388424246) (lf 12685107379) (lf 12685107379)) (node (lf 15101305041) (lf 124809065988158) (lf 15101305041) (lf 15101305041)) (node (lf 3391835) (lf 14765178902) (lf 3391835) (lf 3391835))) (node (node (lf 10805829775) (lf 8043735266125826129950) (lf 10805829775) (lf 10805829775)) (node (lf 7822338331541218279556) (lf 9371900854828492554298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911023) (lf 6789194529629104635916) (lf 16040911023) (lf 16040911023)) (node (lf 139646903238684) (lf 7674638259462424887334) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 188423) (lf 14630821978) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 7822230230848925761582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107603027) (lf 1144040763417411668) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884832075838) (lf 9529966606) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 783713206178758790) (lf 102259816349724) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579221) (lf 7822257255745224917044) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 1022418280549646358) (lf 6510288983) (lf 6510288983)) (node (lf 3424565) (lf 6051252714582900473878) (lf 3424565) (lf 3424565))) (node (node (lf 2214797335) (lf 783713201815928862) (lf 2214797335) (lf 2214797335)) (node (lf 12685107381) (lf 639030) (lf 12685107381) (lf 12685107381)) (node (lf 1071983720075411622) (lf 1859804) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3285391) (lf 792721499508572192) (lf 3285391) (lf 3285391))) (node (node (lf 1008894837821472912) (lf 138549069316126) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 139650460008506) (lf 13490512069) (lf 13490512069)) (node (lf 2023669) (lf 990895281510252556) (lf 2023669) (lf 2023669)) (node (lf 1134993976576671774) (lf 14765309990) (lf 1134993976576671774) (lf 1134993976576671774)))) (node (node (node (lf 1253509) (lf 1144052852743716988) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 8043618181331607306286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972369429) (lf 15436824666) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227913) (lf 82473304375316) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 116553870327836) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 1008905279020580916) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627771322520) (lf 972865487086747680) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3309885) (lf 7231871356900223533078) (lf 3309885) (lf 3309885))) (node (node (lf 14563942553) (lf 918821190502891550) (lf 14563942553) (lf 14563942553)) (node (lf 34638307647519) (lf 1008926169741606966) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056429) (lf 6789068428839538032652) (lf 2056429) (lf 2056429)) (node (lf 3219847) (lf 103364830920736) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 8264952087519248678956) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 9298140910026889052236) (lf 1679437) (lf 1679437)) (node (lf 1024117) (lf 6124985643284297842702) (lf 1024117) (lf 1024117)) (node (lf 954858787440328750) (lf 118759067680816) (lf 954858787440328750) (lf 954858787440328750))))) (node (node (node (node (lf 155659) (lf 102263641718842) (lf 972880879511126076) (lf 155659)) (node (lf 12416524455) (lf 9298077842039919706156) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 1144031961552699470) (lf 130306960629901) (lf 130306960629901)) (node (lf 139654554501334) (lf 7305631307199385174030) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1663115) (lf 11543085084) (lf 1663115) (lf 1663115)) (node (lf 792729753094504590) (lf 1035945573717033006) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8117540287063797563540) (lf 828739303894351884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326231) (lf 747678906165018644) (lf 3326231) (lf 3326231))) (node (node (lf 46732801187861) (lf 126458467663900) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825655833) (lf 9298167918430513791028) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520908) (lf 15235153968) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3342673) (lf 936831191234363414) (lf 3342673) (lf 3342673))) (node (node (lf 1279039888305586188) (lf 8043699237328807100446) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 9298077849736501100602) (lf 13624729795) (lf 13624729795)) (node (lf 16980484301) (lf 720652910354235404) (lf 16980484301) (lf 16980484301)) (node (lf 98964972404764) (lf 990893084097576996) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1802302) (lf 1597587)) (node (lf 12550791339) (lf 9371927868729675431980) (lf 12550791339) (lf 12550791339)) (node (lf 5436448785) (lf 9371909876321398472788) (lf 5436448785) (lf 5436448785)) (node (lf 1711436586065690684) (lf 990888684574605326) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 43432789811215) (lf 102258474139676) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 9372080992216517935150) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 1022407285298987028) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227943) (lf 7674692292762348781588) (lf 3227943) (lf 3227943))) (node (node (lf 84023517438318590189256710) (lf 6862963501421172195358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 1144016568389681206) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709622460577) (lf 124809335324742) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539291) (lf 738678303980027936) (lf 3539291) (lf 3539291))) (node (node (lf 53328528793629) (lf 9298113863140357341214) (lf 53328528793629) (lf 53328528793629)) (node (lf 954875284611965060) (lf 9298122885732774887482) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1657385143260282928) (lf 7674638245168773726220) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 783713205506916382) (lf 7674674288259443916838) (lf 783713205506916382) (lf 783713205506916382)))) (node (node (node (lf 1237127) (lf 1144037459580928096) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 837765192095285294) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586627) (lf 9371927891819419615318) (lf 6107586627) (lf 6107586627)) (node (lf 2089213) (lf 108861181181966) (lf 2089213) (lf 2089213))) (node (node (lf 3288473615) (lf 1008908577555300380) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 9297996781644673400884) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565912) (lf 124809334931478) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178809) (lf 720658407912374294) (lf 3178809) (lf 3178809))) (node (node (lf 3825410069) (lf 1035923582410407966) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021037) (lf 963886874261880886) (lf 139100906021037) (lf 139100906021037)) (node (lf 893027) (lf 6493893502061884063756) (lf 893027) (lf 893027)) (node (lf 3482023) (lf 96767761055776) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 9372080983420424912926) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 981896874993238092) (lf 14564270277) (lf 14564270277)) (node (lf 2007219) (lf 9395748876) (lf 2007219) (lf 2007219)) (node (lf 810742499852582956) (lf 846773491130138672) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 1384593) (lf 86866653331484) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 9371783754641110941742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544308436063486623764) (lf 1144040763820064858) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195149) (lf 6789122476433113088020) (lf 3195149) (lf 3195149))) (node (node (lf 14027071633) (lf 15435677724) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 1144013269854961716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 190223699632202) (lf 15235022880) (lf 190223699632202) (lf 190223699632202)) (node (lf 3350935) (lf 91269531746326) (lf 3350935) (lf 3350935))) (node (node (lf 14698143891) (lf 981871586225602590) (lf 14698143891) (lf 14698143891)) (node (lf 11732412989545260630046) (lf 1144034160575987766) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 2056431) (lf 7305577262904345001996) (lf 2056431) (lf 2056431)) (node (lf 3441021) (lf 120957016981536) (lf 3441021) (lf 3441021))) (node (node (lf 810742502000967812) (lf 918828887084285996) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386380) (lf 9371954907919625748556) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389566517) (lf 7674512145478718750734) (lf 8389566517) (lf 8389566517)) (node (lf 98965106835508) (lf 7969840217733447778360) (lf 98965106835508) (lf 98965106835508))))) (node (node (node (node (lf 548883) (lf 1135009369605242938) (lf 990906279847919676) (lf 548883)) (node (lf 828759099802173604) (lf 1008900880974069804) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8707854109071898132620) (lf 15033172046) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1024123) (lf 87970459942926) (lf 1024123) (lf 1024123))) (node (node (lf 42334217805837) (lf 1008901980485435420) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071953480082833550) (lf 1035947772740321326) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9003002018649834291348) (lf 1022435872064864268) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3522847) (lf 792714902438805524) (lf 3522847) (lf 3522847))) (node (node (lf 83418980840616371656237060) (lf 126458870366236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 1022431476971077688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473749) (lf 7674737329858134196246) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 9371864810638310735902) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 981886979388588090) (lf 46734412128323) (lf 46734412128323)) (node (lf 1957999) (lf 87970325725196) (lf 1957999) (lf 1957999)) (node (lf 229381) (lf 103365099356196) (lf 229381) (lf 229381)))) (node (node (node (lf 172037) (lf 981902375571374166) (lf 14765555780) (lf 172037)) (node (lf 6862972516324592599178) (lf 9371954890327439704108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 9298140914424935563348) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484317) (lf 101164599672846) (lf 16980484317) (lf 16980484317))) (node (node (lf 81605370723237347941498886) (lf 117653515976732) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 963869282075590708) (lf 3959840787) (lf 3959840787)) (node (lf 972895731106496662) (lf 1022420479438716948) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522861) (lf 936830091722735636) (lf 3522861) (lf 3522861))) (node (node (lf 118208171548823) (lf 94568603549726) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860077) (lf 1008918473160097846) (lf 68723570860077) (lf 68723570860077)) (node (lf 811075) (lf 120960238510160) (lf 811075) (lf 811075)) (node (lf 3440993) (lf 6494001599448057430048) (lf 3440993) (lf 3440993))) (node (node (lf 10625473221738958618640) (lf 9298122870339612098590) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 118210990497987) (lf 9298140900131284402234) (lf 118210990497987) (lf 118210990497987)) (node (lf 958515) (lf 7231952416195958210572) (lf 958515) (lf 958515)) (node (lf 954849991481524254) (lf 990895283255083046) (lf 954849991481524254) (lf 954849991481524254)))) (node (node (node (lf 204807) (lf 16912449541) (lf 204807) (lf 204807)) (node (lf 103915728511117) (lf 963865983540707374) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 9371954913417183887446) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 14765113358) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 112155421147164) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 8265060178308352278580) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 1022408385615937568) (lf 123709622509769) (lf 123709622509769)) (node (lf 3309881) (lf 7969714098252183502870) (lf 3309881) (lf 3309881))) (node (node (lf 5973155865) (lf 7527082316872943042590) (lf 5973155865) (lf 5973155865)) (node (lf 139100905971885) (lf 126458064961590) (lf 139100905971885) (lf 139100905971885)) (node (lf 909387) (lf 7969633027961332547596) (lf 909387) (lf 909387)) (node (lf 3424627) (lf 7674674284960909033504) (lf 3424627) (lf 3424627))) (node (node (lf 12013887651) (lf 9297942734051098345516) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1144026463994495052) (lf 5302231115) (lf 5302231115)) (node (lf 2023603) (lf 108861046964236) (lf 2023603) (lf 2023603)) (node (lf 954857687928700972) (lf 936845484885524528) (lf 954857687928700972) (lf 954857687928700972)))) (node (node (node (lf 1646761) (lf 1008893184392282140) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 9298077843139431333934) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307530389) (lf 139653010145376) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 7305631310497920057364) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 1008922871206674460) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9298113875234985246772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820241098) (lf 1022424878559035428) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260741) (lf 7969786155846221561878) (lf 3260741) (lf 3260741))) (node (node (lf 14698373267) (lf 1134993975837900830) (lf 14698373267) (lf 14698373267)) (node (lf 1548465) (lf 1144037459110920246) (lf 1548465) (lf 1548465)) (node (lf 1859755) (lf 6124994649384040972300) (lf 1859755) (lf 1859755)) (node (lf 3359103) (lf 108862389141536) (lf 3359103) (lf 3359103))) (node (node (lf 1324083581831888902) (lf 11543167020) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121509793849541) (lf 1135033563625783372) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443416757) (lf 6124994650483552600078) (lf 16443416757) (lf 16443416757)) (node (lf 12080021511) (lf 120958627594296) (lf 12080021511) (lf 12080021511))))) (node (node (node (node (lf 1335429) (lf 1144026463994478599) (lf 14765490236) (lf 1335429)) (node (lf 3959808043) (lf 116559775957036) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 16912449614) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2072827) (lf 6789149494732342476814) (lf 2072827) (lf 2072827))) (node (node (lf 81000834017453136398098436) (lf 98959670804508) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288702993) (lf 1035951071275253806) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 1022413881966198798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3277089) (lf 96766955749396) (lf 3277089) (lf 3277089))) (node (node (lf 954846693886673028) (lf 16912449564) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751533025091634) (lf 918836583665713206) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1585320401054597152) (lf 1022431477239513148) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424599) (lf 7969930271034297679894) (lf 3424599) (lf 3424599))) (node (node (lf 34636696838159) (lf 126454441033758) (lf 34636696838159) (lf 34636696838159)) (node (lf 112713432342723) (lf 1144016568389845050) (lf 112713432342723) (lf 112713432342723)) (node (lf 8523735119) (lf 90169349013516) (lf 8523735119) (lf 8523735119)) (node (lf 138546786828293) (lf 990906278237306916) (lf 138546786828293) (lf 138546786828293)))) (node (node (node (lf 1220741) (lf 126458199195655) (lf 990910679236673616) (lf 1220741)) (node (lf 33538393350157) (lf 1144040760733057068) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329734800) (lf 15436775508) (lf 123159329734800) (lf 123159329734800)) (node (lf 2089087) (lf 990895281644470286) (lf 2089087) (lf 2089087))) (node (node (lf 6420178585566483398790) (lf 15435481116) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 1135006070465806388) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 9932922900) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260721) (lf 114359142055956) (lf 3260721) (lf 3260721))) (node (node (lf 963857191877664902) (lf 6641611579735509680158) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810909) (lf 116553870327862) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407143297191) (lf 124809335472216) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359083) (lf 7674593220167616217120) (lf 3359083) (lf 3359083))) (node (node (lf 10805829785) (lf 9371927861033094037534) (lf 10805829785) (lf 10805829785)) (node (lf 1035937878814244998) (lf 9298167921729048674362) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 101164465455116) (lf 811091) (lf 811091)) (node (lf 981871589245796382) (lf 11140579366) (lf 981871589245796382) (lf 981871589245796382)))) (node (node (node (lf 1253511) (lf 17046683653) (lf 1253511) (lf 1253511)) (node (lf 130304812884133) (lf 126455514578990) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 9372081014206750490710) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 6936651393026784149524) (lf 3514795) (lf 3514795))) (node (node (lf 9731956877) (lf 13690830876) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905638600) (lf 124805307678752) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3473723) (lf 90170020102166) (lf 3473723) (lf 3473723))) (node (node (lf 14563877015) (lf 1035926880945340446) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705591) (lf 14362001462) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443)) (node (lf 3408249) (lf 846764695037116448) (lf 3408249) (lf 3408249))) (node (node (lf 1315075282931302404) (lf 7527082324569524437036) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14698520779) (lf 117661435084876) (lf 14698520779) (lf 14698520779)) (node (lf 1859763) (lf 990910674673270796) (lf 1859763) (lf 1859763)) (node (lf 810743599364210734) (lf 990900781484392496) (lf 810743599364210734) (lf 810743599364210734)))) (node (node (node (lf 9597722763) (lf 1144001175226662940) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 11677581358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237781) (lf 16913318012) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227925) (lf 87970862596116) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 1144030862041055260) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 9298122882434240004148) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733455565) (lf 1022435873809694758) (lf 121510733455565) (lf 121510733455565)) (node (lf 3293511) (lf 7969822184643240591382) (lf 3293511) (lf 3293511))) (node (node (lf 119859250970770) (lf 7822257243650597011486) (lf 119859250970770) (lf 119859250970770)) (node (lf 1515681) (lf 138553901154358) (lf 1515681) (lf 1515681)) (node (lf 9224444023323630321834) (lf 7969669056758351577100) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473791) (lf 990910676015448096) (lf 3473791) (lf 3473791))) (node (node (lf 127005338427555) (lf 837764093925867564) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 981901273039798350) (lf 130306155323589) (lf 130306155323589)) (node (lf 974935) (lf 82472901722126) (lf 974935) (lf 974935)) (node (lf 102263507337270) (lf 108863999754296) (lf 102263507337270) (lf 102263507337270)))))) (node (node (node (node (node (lf 155655) (lf 1089590) (lf 14765457464) (lf 155655)) (node (lf 1035923583015338118) (lf 9297996777246626889772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629957) (lf 981902372551442510) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114783975) (lf 6936696425724523053070) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476787339) (lf 963864884028997660) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221903) (lf 9298113871936450363438) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330671253) (lf 1022405085738827788) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 7231862348601457147924) (lf 3227927) (lf 3227927))) (node (node (lf 1728659) (lf 1144031961552699420) (lf 1728659) (lf 1728659)) (node (lf 93696104730988573316399126) (lf 9371927873127721943092) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053717709) (lf 1022435874480783408) (lf 139103053717709) (lf 139103053717709)) (node (lf 3359055) (lf 7969840199041750106134) (lf 3359055) (lf 3359055))) (node (node (lf 33537319477269) (lf 9371783745845017919518) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 8043699252721969889338) (lf 13356277955) (lf 13356277955)) (node (lf 8389501005) (lf 6493974566855176880140) (lf 8389501005) (lf 8389501005)) (node (lf 94566925828124) (lf 7674638258362913259556) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1335435) (lf 15436144718) (lf 13959299134) (lf 1335435)) (node (lf 12550774955) (lf 9371909854331165917228) (lf 12550774955) (lf 12550774955)) (node (lf 5436465229) (lf 117661971955796) (lf 5436465229) (lf 5436465229)) (node (lf 1711436586065756268) (lf 91268994875406) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 918828891447050372) (lf 126455917215772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686313) (lf 139649654702126) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748119) (lf 9530269710) (lf 119311441748119) (lf 119311441748119)) (node (lf 3309861) (lf 990893083023835156) (lf 3309861) (lf 3309861))) (node (node (lf 30238650327059) (lf 6420241643651337650206) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685107371) (lf 1008908577555300406) (lf 12685107371) (lf 12685107371)) (node (lf 123709890896033) (lf 14764761150) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440987) (lf 6493992592248802672672) (lf 3440987) (lf 3440987))) (node (node (lf 10671546511) (lf 8265096195010743402526) (lf 10671546511) (lf 10671546511)) (node (lf 918844288368394372) (lf 8043744288718243676218) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114718383) (lf 6936768482219049484300) (lf 17114718383) (lf 17114718383)) (node (lf 139646432673799) (lf 990888686185218086) (lf 139646432673799) (lf 139646432673799)))) (node (node (node (lf 319495) (lf 14630838362) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1035926882019082286) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 9372081013107238862932) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529086) (lf 107761669537806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187857) (lf 954865381221548060) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 7896044232040197341236) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510288981) (lf 1022420479572934678) (lf 6510288981) (lf 6510288981)) (node (lf 3506485) (lf 6125039690877872898070) (lf 3506485) (lf 3506485))) (node (node (lf 3825410071) (lf 7822203200455068467230) (lf 3825410071) (lf 3825410071)) (node (lf 12685107373) (lf 15435677750) (lf 12685107373) (lf 12685107373)) (node (lf 1108012517094375590) (lf 5460875833932270125068) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375473) (lf 7674638256163890004000) (lf 3375473) (lf 3375473))) (node (node (lf 1335331) (lf 139648580960286) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 2056437) (lf 103363488743436) (lf 2056437) (lf 2056437)) (node (lf 1144001175697211422) (lf 6936804530807277813808) (lf 1144001175697211422) (lf 1144001175697211422)))) (node (node (node (lf 1384581) (lf 1144052852877934716) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 8264979110216524578862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 46734814781461) (lf 138553095848026) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 6051252713483388846100) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 117653516173340) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 12080234548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1022435873407041568) (lf 1794139) (lf 1794139)) (node (lf 3162431) (lf 7674593214670058078230) (lf 3162431) (lf 3162431))) (node (node (lf 14564139161) (lf 86866653528094) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 14630469686) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941707) (lf 6936642381429482881036) (lf 1941707) (lf 1941707)) (node (lf 3375485) (lf 891800691847708704) (lf 3375485) (lf 3375485))) (node (node (lf 6641602578041397330052) (lf 9297969755648862617644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388921869) (lf 9371927886321861476428) (lf 44535388921869) (lf 44535388921869)) (node (lf 958549) (lf 6493920524759159963662) (lf 958549) (lf 958549)) (node (lf 11678031918) (lf 14765391920) (lf 11678031918) (lf 11678031918))))) (node (node (node (node (lf 286731) (lf 954865384510095418) (lf 120958896029756) (lf 286731)) (node (lf 11879653541) (lf 9371864818334892130348) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 14630469710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986683961) (lf 7674566188674247294990) (lf 7986683961) (lf 7986683961))) (node (node (lf 1155085) (lf 1135001672419213340) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 9298122879135705120814) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834406036) (lf 1022418279878557708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 1135026961187029020) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639449) (lf 9371954894725486215220) (lf 3825639449) (lf 3825639449)) (node (lf 1135028616763703500) (lf 846777891659677752) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3375445) (lf 120956345892886) (lf 3375445) (lf 3375445))) (node (node (lf 1279055281669775380) (lf 112160789856286) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 14161600707) (lf 9371864826031473524794) (lf 14161600707) (lf 14161600707)) (node (lf 16980484269) (lf 7305631306099873546252) (lf 16980484269) (lf 16980484269)) (node (lf 98965106622492) (lf 846766894060372004) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1597603) (lf 14228168788) (lf 108864805060676) (lf 1597603)) (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 6510223377) (lf 8265123246295321624660) (lf 6510223377) (lf 6510223377)) (node (lf 14020088513050675347516) (lf 96766553096206) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 43432789794827) (lf 112155286749212) (lf 43432789794827) (lf 43432789794827)) (node (lf 3691421747) (lf 837768490630168628) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1022413882368851988) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260711) (lf 7969840197942238478356) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546404981246148614) (lf 774706002561171486) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 112155421147190) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272225) (lf 15235334214) (lf 15101272225) (lf 15101272225)) (node (lf 3318163) (lf 7674584212968361459744) (lf 3318163) (lf 3318163))) (node (node (lf 53328528793625) (lf 9371900839435329765406) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 974965) (lf 990888684440387596) (lf 974965) (lf 974965)) (node (lf 783713199668314119) (lf 990893084231794726) (lf 783713199668314119) (lf 783713199668314119)))) (node (node (node (lf 1368199) (lf 1144037459715145824) (lf 1368199) (lf 1368199)) (node (lf 103915728511141) (lf 918829986595913774) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586579) (lf 123159664394326) (lf 6107586579) (lf 6107586579)) (node (lf 2089185) (lf 990906276760911886) (lf 2089185) (lf 2089185))) (node (node (lf 5435957263) (lf 12482723868) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 9371783757939645825076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509781) (lf 15234940950) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211577) (lf 7231844335302459260950) (lf 3211577) (lf 3211577))) (node (node (lf 5972893717) (lf 9297942726354516951070) (lf 5972893717) (lf 5972893717)) (node (lf 12685058221) (lf 981901273039798326) (lf 12685058221) (lf 12685058221)) (node (lf 893003) (lf 6789041407241773760524) (lf 893003) (lf 893003)) (node (lf 3539313) (lf 6936804522011184791584) (lf 3539313) (lf 3539313))) (node (node (lf 12013838499) (lf 783720896786710572) (lf 12013838499) (lf 12013838499)) (node (lf 14564335817) (lf 13690847308) (lf 14564335817) (lf 14564335817)) (node (lf 2056439) (lf 7674728317161321299980) (lf 2056439) (lf 2056439)) (node (lf 94566925910060) (lf 7674692308155511570480) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1646737) (lf 954849988058529820) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 918829986730311726) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 9372081016405773746266) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 6936696429023057936404) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 138546787237916) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 7896161325630509187124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558312547387064394) (lf 1022413883442593828) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3547567) (lf 6789194535126662774806) (lf 3547567) (lf 3547567))) (node (node (lf 12550660235) (lf 1008893184392478750) (lf 12550660235) (lf 12550660235)) (node (lf 11732696719070832476190) (lf 15033172022) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1958091) (lf 7674512144379207122956) (lf 1958091) (lf 1958091)) (node (lf 3473789) (lf 10737926176) (lf 3473789) (lf 3473789))) (node (node (lf 810742502202318980) (lf 94563234922540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12249124496039062568972) (lf 15436709964) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852433461) (lf 7969660050658608447502) (lf 7852433461) (lf 7852433461)) (node (lf 954862085975212084) (lf 990895284463042616) (lf 954862085975212084) (lf 954862085975212084))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246368844) (lf 114361826410556) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 11543363628) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1135030259721961550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040507) (lf 6125057700878335901710) (lf 1040507) (lf 1040507))) (node (node (lf 80999653353768227677749252) (lf 11677319196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 9298140893534214635566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 15234859020) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 7674638249566820237332) (lf 3178785) (lf 3178785))) (node (node (lf 117110136283283) (lf 1135030259721961500) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716906541208) (lf 1135033562015170612) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556769360) (lf 1022435875017654328) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490133) (lf 7969885235038023893014) (lf 3490133) (lf 3490133))) (node (node (lf 18144022421519) (lf 954849988058923038) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953868503918561476612) (lf 1008908577555464250) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1040495) (lf 6936714439023520940044) (lf 1040495) (lf 1040495)) (node (lf 1089564) (lf 936838887815757860) (lf 1089564) (lf 1089564)))) (node (node (node (lf 303109) (lf 1008923973335646294) (lf 114362497499206) (lf 303109)) (node (lf 1417261) (lf 15436447788) (lf 1417261) (lf 1417261)) (node (lf 123159329734856) (lf 9371927890719907987540) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980484285) (lf 846754799432466446) (lf 16980484285) (lf 16980484285))) (node (node (lf 81605370723245044590043142) (lf 119852807667740) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550840499) (lf 1008905279020384308) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 1022424877485293588) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3457327) (lf 120956211675156) (lf 3457327) (lf 3457327))) (node (node (lf 118208171532435) (lf 1035922482898763806) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860061) (lf 13690830902) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892579) (lf 138003474939984) (lf 1892579) (lf 1892579)) (node (lf 3473761) (lf 6789149504627947126816) (lf 3473761) (lf 3473761))) (node (node (lf 87046200935750735069642768) (lf 9371909846634584522782) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023060679) (lf 9371927876426256826426) (lf 127008023060679) (lf 127008023060679)) (node (lf 974947) (lf 7674674273965792755724) (lf 974947) (lf 974947)) (node (lf 963857190736281630) (lf 103365233573926) (lf 963857190736281630) (lf 963857190736281630)))) (node (node (node (lf 204817) (lf 16912523388) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 981880382318624814) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 15436791894) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 5903633724897170210836) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 963882476215304220) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509721) (lf 1022413883174158368) (lf 123709622509721) (lf 123709622509721)) (node (lf 3359035) (lf 990879889018322966) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 810734799580200990) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429913260) (lf 1135023662652096566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909355) (lf 990869992742436876) (lf 909355) (lf 909355)) (node (lf 3506547) (lf 7969822190140798730272) (lf 3506547) (lf 3506547))) (node (node (lf 8338730055520019054755) (lf 9371729710346070769708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 116561923440716) (lf 6107537483) (lf 6107537483)) (node (lf 2056403) (lf 7969930265536739541004) (lf 2056403) (lf 2056403)) (node (lf 1008900883591462956) (lf 120958090723376) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 7379454317793767374980) (lf 10603446300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 9371864819434403758126) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785989) (lf 1135033564967960672) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293455) (lf 7674566191972782178324) (lf 3293455) (lf 3293455))) (node (node (lf 10134659219) (lf 14227767324) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 9371900851529957670964) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709890978005) (lf 1022435873675477028) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293509) (lf 96767089967126) (lf 3293509) (lf 3293509))) (node (node (lf 14698373259) (lf 1144001175226859550) (lf 14698373259) (lf 14698373259)) (node (lf 1548449) (lf 1884214) (lf 1548449) (lf 1548449)) (node (lf 2056395) (lf 6493929530858903093260) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 7969930276531855818784) (lf 3383707) (lf 3383707))) (node (node (lf 1324087979878400006) (lf 1135001672419295276) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 112713566560397) (lf 1144040762880540748) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554908508340) (lf 7305586271203111387150) (lf 138554908508340) (lf 138554908508340)) (node (lf 1135006071070359604) (lf 12348538936) (lf 1135006071070359604) (lf 1135006071070359604))))) (node (node (node (node (lf 1138823) (lf 117656804573262) (lf 936857579513495614) (lf 1138823)) (node (lf 3959775267) (lf 9371900847131911159852) (lf 3959775267) (lf 3959775267)) (node (lf 100949364581849158054887438) (lf 17046683726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2089211) (lf 6936723447322287325198) (lf 2089211) (lf 2089211))) (node (node (lf 112711552835723) (lf 837768490630152220) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369121227842879504) (lf 9298167915131978907694) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12618104419557713788950) (lf 1022418280012775438) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293473) (lf 6936804515414115024916) (lf 3293473) (lf 3293473))) (node (node (lf 7822230218758660702340) (lf 17046683676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104751533025091626) (lf 102259816349750) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 123709890961617) (lf 1022435875286089788) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227993) (lf 990906277297782806) (lf 3227993) (lf 3227993))) (node (node (lf 1288063580436160534) (lf 1134993975838097438) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 117111478853827) (lf 7896161328929044070458) (lf 117111478853827) (lf 117111478853827)) (node (lf 8523735087) (lf 747674508118507532) (lf 8523735087) (lf 8523735087)) (node (lf 138547391594524) (lf 114360215797796) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 1351813) (lf 126458199597142) (lf 118761215164496) (lf 1351813)) (node (lf 33538124849165) (lf 9372080991117006307372) (lf 33538124849165) (lf 33538124849165)) (node (lf 123159329702032) (lf 138552693194836) (lf 123159329702032) (lf 123159329702032)) (node (lf 1720444884832141422) (lf 103363622961166) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 711647915559436422) (lf 138546787041308) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824083) (lf 1144013269854765108) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 15234924564) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 990910675210141716) (lf 3309873) (lf 3309873))) (node (node (lf 963857191810515078) (lf 783713200205316126) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570745373) (lf 117653516173366) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805189808295) (lf 14496325720) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391851) (lf 7969741125347505913888) (lf 3391851) (lf 3391851))) (node (node (lf 10805829777) (lf 123155906297886) (lf 10805829777) (lf 10805829777)) (node (lf 8486466154191170060422) (lf 9371954898024021098554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811059) (lf 846753699920838668) (lf 811059) (lf 811059)) (node (lf 10604306462) (lf 7969930279830390702118) (lf 10604306462) (lf 10604306462)))) (node (node (node (lf 1384583) (lf 17046741118) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 1135002771930923054) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 123159932829786) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7674521155976508391444) (lf 3383707) (lf 3383707))) (node (node (lf 10805715087) (lf 126457528025116) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 954862082686828596) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008925627905638552) (lf 1022424878290599968) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3506491) (lf 6494001593950499291158) (lf 3506491) (lf 3506491))) (node (node (lf 10805780629) (lf 9297969747952281223198) (lf 10805780629) (lf 10805780629)) (node (lf 34638576082975) (lf 126458199195702) (lf 34638576082975) (lf 34638576082975)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424633) (lf 7674692299359418548256) (lf 3424633) (lf 3424633))) (node (node (lf 1315079681447600132) (lf 810742496161595436) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13758980235) (lf 1035945575730298956) (lf 13758980235) (lf 13758980235)) (node (lf 1728691) (lf 118756651761676) (lf 1728691) (lf 1728691)) (node (lf 95666437537838) (lf 990906279042613296) (lf 95666437537838) (lf 95666437537838)))) (node (node (node (lf 1155211) (lf 810742494416699420) (lf 1155211) (lf 1155211)) (node (lf 91277957943850287122137102) (lf 126455514775598) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704738771141) (lf 17047535742) (lf 134704738771141) (lf 134704738771141)) (node (lf 3277077) (lf 6125057704176870785044) (lf 3277077) (lf 3277077))) (node (node (lf 1237139) (lf 1008923970718318620) (lf 1237139) (lf 1237139)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053766869) (lf 15235072038) (lf 139103053766869) (lf 139103053766869)) (node (lf 3342663) (lf 990893083158052886) (lf 3342663) (lf 3342663))) (node (node (lf 119859250970762) (lf 7896044219945569435678) (lf 119859250970762) (lf 119859250970762)) (node (lf 1450145) (lf 139653412798518) (lf 1450145) (lf 1450145)) (node (lf 1941613) (lf 990874390789013516) (lf 1941613) (lf 1941613)) (node (lf 3506559) (lf 118757993938976) (lf 3506559) (lf 3506559))) (node (node (lf 783718705347707014) (lf 7822257251347178405932) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 14227767374) (lf 114912724033677) (lf 114912724033677)) (node (lf 974903) (lf 6051252710184853962766) (lf 974903) (lf 974903)) (node (lf 8926117942) (lf 990906279579484216) (lf 8926117942) (lf 8926117942)))))))
set_option maxRecDepth 524288 in
private def p31471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9a1d2c04107490eae02083aa875301041d443ad80820eb2194c6230651417e30a905e8c77187431d515b8c2a456a877c04f21dd427e020909e8cab195400b5047811215f2778c575046608c42f0870b88b6117401846479f463f1c17d8ef08843185c2ce84210c8e411c385515f871a0ef28aec089017d456e30c861718dd456602884b4a2af0f542128420a2ab11442484eb79b963adc0c28f6ca2a70f241e68390a2a33b0c0c28de09ceb39dc6f1841b1ce93d9e72290270836408a704cf671c12106c7b4514f803e00840bd462f8c2a18ba88ec51d0ed344743b446418c2a1902314c6150c511ace3a686b2a16b0f64826462b8c2a18aa82bc21d20ad1c2622384ea8c8318a485a86408daf1d34384462f8c5e1b5a8a6c2c10bc1450e30d821d06b20c6a83ad0750b85027602c914301391e7e086879ea29715c413347238e461ddc39885168ccb1d643328058a293056c03b5147895606a2341c7630d051d4e3b587530b85451624d881ea26f44dc343467b8eca19ea8a1c66d0cc5450634d81baa27f1afc3978676a27b03d4096513b82ba04e289cc36714d544c6595913117011b2e3b086ca8eab1d843aa85c28d871dac361471f8eb21c7a338c7630ce144de3ac869aa26b0d645c0466d8eca19b2075c16501d601da899c35d22630d8452f4847908e211403b512f8e1e11b2333c0590cce1c82352c7590d49189e42f886300ed05fe0b3807682fb05fc012817c892b41342f5854f0c4d123624685cb092944b60d6851a871f0e3c1c3848aa2570afc15e83dea253186c1ae8642a24f146c838d0710e450c1e3028306894704a439384a30e3b1d8438e504588a6411283fc61b20fd449637786e0a2470a8414750c385420a4a3bac61b06ba430a320c7750dae185c32085bb0635448683c8766a23f186c276511d8ed61cca383c7670eee1c1a86ec0e1017d0c1e09483068e731ce486e511b8b9a0af424583a1006141be2c5809520dd446675b81871ed913a622384e8a22f1a7488ac66700b11b463ac86d08dab1cbc36a5113888e127a884c4cf221144462cb865ea21f165c31f47418e82157a886c45f0061196e32d8768a217109c2d650d18c320f5c2c390d08cbf186439c865f21b943ce879871ca213114425b51078b9a177c24750bb8c4608b42d383290baa192a32fc7230c7e197c2d790baa20b1ddc39150dd8c3213b4275855521b9191630b8644a20701bc03981c4a2031c0c32d87330a3543fe0588e448c87180c32147398c2a1dd43bc865f0cb61d9c39290fe8cbb197439c50ff89da13ac2a785b30c4d43f607f813ea1f7165c301863ea1f318f432950f78be2123a878c4c1093d137e2c490f10c7d137626e807309bd115e22a8457006112ee311864a896b12ec2e984b4a1eb167c30b860306ce1902879c7610ef543c6863862ca1df14dc29d82008e7b197c39e855e8e57197439550ed8b0e43ae30b90e70c4e43a63b3865f0e461dd483250e787b2167430b85af0b6618fc21e84e8a1cb1dac39250e3811a05d41f0803087bf0f7c1ed8030887b10f439250e1805a05ea86fc34d0b1e099286ec5b90c7d436e29c853b00614366300863ea1af1dbc382c74d0e0943562c2842707aa02541f650b9a1720fba3a3d04b0e8d434e2c89096a1a31de432d87250eea197c3b386270b6613a2867c597219b185c32050cb83a6081a864c22d0525431e85a87748e7f1cfc2af50c58abe1ca43a68740a1870acc18d42718aa215742d682710841430610e82b3064542fe2c090bd8c2a189a31fc6170c7d42ee3b38626a1731c8c3bb8700a16f1c8c85ac7770ecd1ade3a686b6a16707fc2d28202a163013c0ff85a50df5199e3a28666a15f0e1c1de42f5807e08240e581ea85d70bac2e682f481fb03440da40fb81fa03ec2f050ad856e0ca2855c3c7087542a62ea90a78bbe12ca852c03d02c201da851c5370a7a15f2850c1cb03d1427e29c83a6a13b082c1048264a137074411a5099878a0f1c20750978c46089c2be5095809e083403b509381f2046a848c0f902c2046a847c06f00da016c101802f077d42361e3843ea117096c051508981f20b8c08d5087814602942c88264a10b0dec7a240a38076028a351c7650d451bee104804f0396080a1d8c04f04160812000c011000a000402c83b10cc21d8c37d5083886601da317c65f0ece18ba840c6150dae1b7c32f865d0ece1cac27584ed0b66153c317507f86421704277507d8c2e180c1b48646a0eb1d543b086da863f185c1b19075063d41ee0b68171006141e63bb86d6a0ef185c1598603064641d682e8640a0e7418c28b50718eee1cc221ec65b0ef110de21b806f087941be21283d507d940268048dbf07d2402a836c4250a351b6630b86d90dbe196c32e87790e5618fc2aa84ec848b162c122506b8b1e0d4c1345069856e0bca833c4c10a2d419630b859d07b218fc2dc84e8863f185c1b1833304360c7a831d04b0e614186094819ea0bf17b42c4833b0c51416630b90590cbe1d9c31585af0b6a190c18e905d8ef2416e3b586d8a0b3185c36b8775063a16ec3214245812a091282bc2b1063541562128516a0a7185c39187250cbe196c3b387790c4e152c31f473f8ed61cfa828c5e50b0e18a2827c2b30641413630c844509d1412e3bb8774a09317c431d50478cba1dfa822c4ff09e9) (ReplayFast.packedGroup 6 0x1624316525fa18e480292ec1630245496e863862ca4b3431c31552578982043492ac44308d9494e07280a8a4a3056409e524f81be030a926c10f249719ec342524980fe05ea923c08502f5491636282d0a47304341684d8985963622878c4c1247243c2921c5e50c55490619f923ea41f110c907523f8bd646021f7c3d707dd48f62fd90cea47702c472052398a321bd43985237855e0c0a90fc5fb243d48d62fa85e0a4670da4321523186d6433a322c36b0c8946f622291bc8e970cc43a546458b3e1912917c34723a548b62f5862aa457088c134522984460a4a913c2230af9489622284ea9de30adc77890aca4470c942f050f3a1e6444a910c43d09d9487e85e90c7219d48763888778a437182c2f052198ab213ba90bc07d006148562d3864aa427162485e52118bca42f2907c129093f130c24f520d898611aa905c571236548262f69053a0a61ce2903c15702714816305854284fb0a6413e5203845a46ca900c33d0bda18aa8ffc70d0c2509f605885a104f947f6371867d021d47ee88284eca3f316f43975117a22e06d28fbc07500e21392878c44321e147d62f29168a3e715ec13451f186b647be159831ca3db057409e51eb841a08128f4c06d00e207128f3c06f074d47961d0848aa3c701ac22051e1856e0bba8efcf23032e394a8eec25d0af9476e0ac8138a3b301ac27251d78bd645a485b8760a37b17ec8de51d5a0c6146226fc33f09bd1d461b18750a3a7089c19451d1856e17828e7c21b064147363b48518858b1be4386875508da0b14309454f8bf617942a751cb844e46ca8e4c2310466115a8e3c081014547160f18264a38711148de508787ba421a8d9c3452159153e82984ef0a9e15548d951c18bde1d528dec5eb22fe414c2778779237946fe82584ef237b155431f51bb875e12728dcc027058146de1d78540a36b1cac27551b38c7e46c63bc865b217946be229848aa35b431c31451ab8b4a15028d4c7170ee1469e2c9857ca34b0e1c1dd511ba2d2109488d8770a34718a48d0d1210639467e2d18607079215028cec5a30c0e15028cdc451091502e611780b9052546662f59168a32f0e5c8cac6ed00b1464e07f919182b604e28c7c293052a08ac101518d8e3a1c9a8c5c6bf0cc546260b0811aa30f08b41945185810a03128c1c0fb023546062c48628a2db06b48b6517fa1ca196c24a517d8d06195a8bdc08521b945e604280bea2ef03fc0bc5175854a0a8c03b517389fa45c622984f4a2df0ac4191516d89d645ae8388518a2d3161c85e51678b0e43048b2d0b72179458e07180c2a27b131c28b511b8cba145a860c44721130f5c277508789f213d2842c507075141fe1ec84eea0ef0aa41538076a0b31be4393505781fe04e2827c3d709d91dde22c84f48ed70874191476581c2030a3b1c6550cad1d861eb904c8ebf0afc88d409d80660272138c5a104e1137e30a84de8eb30f5c83f44958c2a12523abc03b210d1d4619b90588e9b0d7483b474b8c36415a3a2c04522791c2630b870889d31864274474386b24302321c6170c851d061be90848e770584844410f806a043a0eec03703b9076e01b81da873300e41cc439780720e5a1cdc0390735026e019809a812f00cc04b409980660262097c045025d04b6022812c82630114098412b808a04aa089c035022502ce02180b2816b010c05a40b7808602da0fac04703e907de02381f683e7011c0f94115806a04520efc03703bd044601a81108e33186c82743b380920eca381c76b0e051c463b587108cd31ddc33446f58eee1c62364c7770d911a463bb8690802f1d1400b46f38e8a1bd2357c7450d5d1af63a286bc8ceb1d1433a46ef8eb21bca356c7590d591a1e3ac86868cfb1d6433e46b58dde1ad234ac6ef0d291c5e39d87168d271cec349468f8e761a3a397c74d0e811c4e3a6874a8e1b1d843af46c58ec21b1237cc7610e251bb637686f88dff1bb438646f18dda1bfa372c72f0dc91afe39786be8d631cbc35846a78e5e1a9a373c7650de119563b186548d571d8c373466b8ec61aaa2e1c7570b8519a63a885c28abf1d0c2af40598cd60162331c66900b1198633180588caf198402c40178cae005a32cc659002d1b8637086ef0f024332392c7790ed61c94277431b8c360c6a191c61b06450c7630d831c8643186c190462d8c2a18b2828c61520a113b630c84ec89d7186427544ef8c3213ba8afc05122bd4576025915ca2a714e48a9513b809a44ea86ec04b21b9432e02790caa163082485850b3809e42ca824c61d209142be02890aea1bf089c86f50fd809a43f28b0c59d21b142b631190aca14308248505091807a4242849c03d212507fe02781fe8403013c1004203809e080a103c04f040d0efe02883be878701441e143bd80a20ef21ddc05107750f0602883c08c97187c3254205809e08120f4c03f03d113d631084f4a08b188482240a78076029a052c03b0149075e29d81d6872314e41c84121807a048208ec03d0239046e01e811a8183012c06040c5809603122a4c5370a9104ee026813a827f013409f413d809a04f2061c04b018502f602580bc817f012c05f40a9807602a208fc03d023d04e60268138824700f409145478a6e151a2a2c5370a89150e29b85428a8314dc2a041e7807e079a0f7c03f03dd07ae01f81ea83db00fc0f643a78082)) (q (ReplayFast.packedGroup 6 0xbbc0f5826506fe337c670937919a60e1411b81df25ba0e629e4c5390b1e17241a9863b19fa4f542b983cf082601cc03793c8a7af036c0668ca0a7ab0f34842d085074d427e17781ea99fb0d4c2c785c90c760b8c67e909f27a70dfc9e9509f8aea177429d85390b9209a41328409277e427c17793cd80ea07aa67ed3d506fe33f2692d329253933f62ee857506a6163c132826905c6172431d853b27ae0bbc0f582f500ea4f3467e93d91a2e347c1648cba99fb32dc9ec8d171a6632ec67e8d071a4a036c0a6804727b70bdc9b653d98c2234042d58d14a7af163c2ba835304d203942e4863b02be4f229eac2e327a733643088ce6a7a3055c07b811ca79f4f3c65a82c719594f3e16482cb19e54f3629292cca797100c0525273a4e6077a67ac039006e33d29e4c0f9253a141c08e42e386fa0b8a9e2d3c50cc14f1e06880d919254a9633d92a4a78b19ec08a53c38a6e336c6438cab19c6337c0c583e911bd0b8e2c783530aea0b8c9e0c37b04c94efe243840907550b8e2c785c906a618ec1718525277e100c21b4cb7806a00e465b53bf8aea0dec13442e386f60b8a9dacc851922061465a4c85830e3212171d39f05c60d4c9dc8cafa76a32bc9d481870b56340a9dec01f00b602929ddc2e3273d326e023804319354ee667185ab19ad4ede03e80c0a13b42741014c8583123212657c5ab195d4ed668e8cb9030e4ea29d9cced276334e428a8d40a75f0f2427253ad8e5e1b7419053ab8a6e315a9d4c53712354e9e0af8122a74b1a3c36f53a381f20482390c1570e414e8633880b2a73f14ec9bd539d8a6e245268ccd190c2234f29cdc14502593326024804519914e6629b8c28a72f17442ed85370a720ef425c53958a6e14ec1015059a0b211b23c7c44709d51e3629c847907511e2e3c6878f00ed1e263c4878b00ed4e4e1fd939187960e9a9bac03d26e94a361e7928ca71f0584091538d8a6e229a9c5c3cb01d20ffc22053898ef2416c18e538784060a3a966c0e925994e163329368a707462c14f538185ea0a3a9bfc0e908714df60b8816d21b54dee10881eaa5af052c96b537999b2334c1658caaa6ef34bc6a0849b199d4dd607c807f21b54dce23e925ca6e30f64276536f81de10fa333c66709994db633186d506214dae2b0856905254a8e0ae92a28e4303dc08d405582ba12ac1e484e08017002c02a84cd07361bce3798720895f12bc25885e0a6d31a6c0dc5367841a080a9b2c0f702ae04ea9b1c1cb03cd4d8607380a29f4709e47d1535f8416151a9aec2f50a854d6e15e8231065129be215842914dd4d662c8826aa6af058c84953559b8e3e5411d8fd2a6a7131c97dc5fb25f614629a8ce151db206747b7510d8af608c488684f4a3ff47fc3bd534f8c0643329a6c60b1de14d2e01581eaa69314dc3059234a68f1244204848ea46b114491a53458eb6184a9a1c4ef0e561dfc8b05341a35a18fa99fc447267b42f485b907ea0e341c489e533ba3fe1cd299cd0b709dd4cde1ec8581217a47ec3b35335805607fa999c65b0e9d4cc60948ed8a5a3181c968415b82b604f2997c06b02714cb622c84b2a28319948a0532ba3624582994c50720914c9e27f9048a64b04a47815323a0964c3a361c6c30eb94c86866855706351196362870d0eaa0b442328612a63f182c2a05269a4d2433298ec2af0cd14c6e3be93198dae107298bc4b70d9604941815315a0fe1cac3b8862ca627086c18d53118e561dfc987c597261b17ec31f530b84ca09ac15480a4a6130f741f083a6a60f0e841c8506186d24182982c5d505d94c0e15b906905da058408e474f8b02484235ac6b50e9d4c06136826903c608a401852ff866e18b297ec5ed066218a297dd0630c7d4be61d783908e8f1d1c31f52f78b0217b485e52f58856145a778c6231de14bce2f590bc826700ac012813324d54bc616581daa5df04ec081c10302021782976c22b25d707f4974c5a5051d4b9e0bc920301794b963358656a5c711a4970c0f5022510662b0856f0825104620c856708214b7e20683f90af9005600a83988d03043c18886d50d014b7635386f685170a2c96152db82b6083418b52d985fe07da335c6830cd604ac0f9819504de02f296bc0d10066011407a86610cf61bc296ac5690af61052378c18502211a36378868ca5a701240228f1aa5a3168c32552cf80e2138a966c40308814b2e074843ea59304ac00981f2a2e70f748b952c78b8a174c24752c58ac215bc20a52c38b22489a960c16509c54afe3418744a57b01d4036843ea57703fc89d52b98ace15ec13252b786260e0295ac58f256717cc31d440587e610142be447388e611fc2f052b1820a01fc1928180a55f0ae418b52ad8a56138a955c1050bc14aa60e781eaa54f08240ff52a5821e003404b52a3895604ea950c0f902394a7e071843aa53b01fc052529b811605ea94cc1f70cd61a8294bc2fb039207da94ac52b08714a4e1c383a8a52301ec05a528f88fa0472946c43f251701ac271528980fa037405f52878b6e16fc942d0cd2507417418d5281841e07aa93fc21103d149f622c84b6a4f717d422b8490a4f303340658f46a4ef03640678e02a4eb00d401c80371d0d49ce3538662a4e33d2c937cfe30a2a3f7a936c5e70bd22bda935c70b096d49a6386877aa4cf07240ed526584a207a2931c33f24c3) (ReplayFast.packedGroup 6 0x29a8d6d1ad21991d2e97e91210e9550661589418a6270ac419693128ebf177c3af51b18b0246c2a28c58128a151662e6922ea85f1494a17510d84664432340c14d0d0151563019454a6f305149bc54138bf6504a099c0650265481e07b9206a50f154c943520f8c0a483aa29c2b328a550ee0a6943aa84b1404a1253cf81a64f3a84fc0e1213d1bc60a586f0a5c70524971544982ba5122a11c34b28454fc60b293f08d1b045c34653dd84224f729f1c52d27c534762b18d1ca52303249485265841e499293cc0cf24f149de06d92768e8b050c3a247438c361d0a39dc03d0e754ad603e92b4a8af057c950527381c249ca949c3c525254ede06e93b68f1b0f343c653298b1a4ca28afc3c722bd42c60e590b0a15f0f1485750a1807e4282a2ac35d0dc21dd2a29c21b06ba0c6a9a7c1971c6946c68d8934ea8630aeca185451a35a4d3a74fc1851d3d513e276944d887a43322a5c54b0aa24a120bfc21302fd512e10781e6a89312b409d42e782c2048c17382e4a88f03a405454458c16151aa21c02b027551060e481dca08f03840609273208d50fe0aa8664a87b039ca0a543b85960452a1cc0e908064a72a1bc5610ae20992011c023074d1af635e869ca86b038c0605433811a022c2be5431857200c2953c1cb254d50be21b85070ca550b60ba80308de7161c1eb83ea872f1bcc1cb51d18c464742a15c3d507d550a629c85370bb61744259928b878e0ef214ac06f25150a3614a85710519509e2d385a314fd50961ee858d09ea172c31d5423a15a17cc2b4863aa0fb088c150936b04d14186729849b1c991e0683086950f0241f2a07d40f081d508629c83a8a83f037c8bc4693a4664184349877ea83b17142ea82eea83700a40168178a8330cbc18e541781ca505603f80a2a82717949a05411843a1d3281cce53207e106c81c540f8b22028c20843bb805a0eeaa06c23703d94aae08392aaa817092c2be5409880a0292a03c3c900ed501629781c4a79701248a0452381d24f2a05fc0e3017d09b6291816509c9098e131856904d90eee25583baa4f701ac18b468d804a008400d802b24f504be097868d0765500e0d29288a8034a2491446f38de613329ffc167062d4ff620480a4a7f7039405253f9870e0f141d2468b8daa1a2a9fbc1a302794fd607f813aa7e701f406e80a48f9303dc09d47c78f921f1c03b53f1879e14b427153ef80fe1d5a9f6c0f9251d4fae0248664a7d3006c0108076a7cf073c16053e58032007c03b42e581f6047216ac2e505aa1782952c66d25494f8e1e7843981da10e29f0c389074d4f7e0248385232d4f7616a81eaa7b3041c2298180a7ab0b8484840838102020c2be536384124d8a088c03502214ad606e80a2a52b114425e4355879e4a52143c35525690a0e14182870af94f3e11d809aa793011c9b641f78d6207da9c6c06f00da0ea401781eaa6f30be4188528f82c64a3a95fc0d7270949ce0438283018146961e291a4a13f0a141008027018142162f981ea9a4b021486d4d1d8aea3472678d3cf19e234441668cb09943032c6504d1d84d64b741344cfd88fa4f4267accab029e339a65ac273053d32be0a180f5025532b617b8310990b004c0ed47f5859a499a1a1c153029632ea088d1150cfe0442171c0dd00fa02f20efc3530aea163c17181df04d6083c13441df8b1e0d4c171806d00be172431d8c8503be4a749ba84030686083c657434380e2017c2ba8cb720ee0992171c58f0b920d4c31d82e30aea17741a1801f0042016c3fa929d0a0214123fac05d0042007c2c785c906a618ec2ba85dd0a7609ac0f582ef023a13fc282c32903010d0e2c785c906a618ec0ef82e30aea177429d909f068601ac073826b03d60bbc07c811d08fa4ea48fe8cad1a490d0e2c7835305c6427c29c85c90c76321484281df035615d465b862500ee050467e807f253a4dd486d85050a0e03fc0b484dd092e0d0c94e840304a233d42ee85c905da4dd43fa8d11279e32d23fac1870fe932d665a8cc71a3a2c2402280d90cae06b495f4cfd8b1e0d4c17185c903be15d42ee853b04d607ac1778163275247f467e8cad831232b28fecd110312323a65bc03f007609aa642c1df05c6163c2e483530c760184034806f00e601d464293a8868717742e4823704a201fc9ba82ed21b603cc65b87f5068633c4166938c8687052c9e791fd068532de2ee85c905da34449e7938c990b427c11b8c851a220544692825100fe4a749ba8cf321b610242018cb7279e03fc68e8cc701b201149394d25a76a03e46924c85a13e06240c387f5190a323c07c811d08fa32b63088c948feb17742e4823704a24a749ba82ed195a10242018cb7196232e4163815101b21fd4939509f8aea177429d85c904d209949ba909e9a4b047423e8cfd8c22347a0efc2e30b1e17241a98cfd0c76148469285dd03be337c17792dd06fe4de49e1c53716214b7629d92809a4b163c2e483530c7633f429081df19be177417182ef0aea14ec134826503d601b40388d2509c9337e0b1847d09c9077e29c858f0b920d4c31d8cfd27aa0b8c2ba85dd0a7601bc039807503be337c1348265014a07ac012928f05dd337e1e7807500e601bc29d837f19be49949e1847d2541337e2ba929d04d5077e67e83c900ea14e42c785c906a618ec9ea82e30aea177429d83e52792))) (q (q (ReplayFast.packedGroup 6 0x46dc1ae82b3247a1de454d905b0ed546de1509474a0bb0d74159905d219d41365dc821b12260ccc2cb945498c304d40de94fa98a700ac0bc46c1821a19a43604b97884e2e5a628d505261d305e221930f2a961dea5ddc3d5084e108254fc3d5236e1072426c5e717762ee44268a9f16e62d942c090bd0ece533c5a14a9f97762ee41ac8c51153e31dc82694e318a6169c4268c61088a181c24e8c170e4e41fa628cbbb1772413442692d12a8e538c23184dd056617fc30d85e72a9a1db4628844309861d542858d3aa09b21348268b7316ca46f45ba504d909a179c2ff835d18f6318caa484450566186c3b687670eaa44142ac904c909b194caa08653109a553c9688c76aa9f4b442f3861b056617fcaa6876d0ece41e448a833718a2110c3aa855b0e3155362f395191229552e38e870d093f520c17c849eaa93546448c484d909a2dcc1ae835918f6538c54f484d909a538ca8485a316e2551e1ac8a9c909b179c4268b7518f317ec427c581217a1d9c825910e909b0d6c1ae835913822a8463c884f109a182c2d2931f0772519c83d46e18dc20c8a5ddcbbb2a8e2dc448a8c770566179c8d0c337234254625ddcbbb2a8f4b44329531da63a4d12aa2c5972361348e2f38d22aa871bec1475541a5a22dc2a9fd1292a021dec2a98754a43342f48c6c76d0ece1d5488292188d831b0416851138252444c8c684eaaa7b0f7428087769a47110c2618d230ea9417682e8322a0eb13bc2ae855920ea0c8aa9dc59f2a731c2421e90d8aa6f165c86c5535a8660602a80c6190c7e1deca808778a9430ccc10d858529414fee03f93fa85a70ac416955038b1a540aa99c32f06662792989c363262554be2fe952ea50b0d842cf821d250954c61b19389219954be2f38443098619a4897552d8eaa1c9c277552baa1215bc3bb45a187b21682307c445021a179c158832f0c1e13bc2ae855920ea0c82a94d1370261549e2f384c90c2605440a3819e802f005c34e55258ae209a2a91c76d0df211b2187c5e709920c3c3095465a8c6519427a55218ece412c83c9320aa3f167431f540185425004134551d8562546e10e83208c1f0ac42f387270e5a1cac37c86c5224a11b416883210c1e156c2e15519866e18aaa8bc3dd0eed12762fe84c308861c748db849caa2b07ac13150b7a16e489284fc20b213d2fae10582aa95cb2fac2138c1695ab2b9456a5513839e1782321c77b0c852b962138ae4aa2318242f054c58c4218243bb857307c65312a87c041007a3fe2a86c6f90eda45a216cc2d90bc1542e01f803d05e55426304864aaa0f17543255505887a42d2a81c5010c7554063aa90e5243153fe3b3904b24791b6e36d877b26414a1e2ad9286a9fb10f491254fb835253e604280c0a9ef0f3427254f58b9612f2a79c4b7096a116c1de54f1a2ca42d225dc609097553be21485992919493607a8143249953b6a1994b8a9d752042a054e9a2d64892838c42920e242d298ec5ff2639539e2d18540a44f163c0ef9226a9cb404c31c903ca9c7182490a54e18c1212caa57c443295d537e221849ea9bb0f7420a54db954e307c05889c6a9b3020c05354a1a9420c82a6bc4f9296d5356a1885e0a8cf07f4a3354d3a16a2e72a68d481215109fe023804304fd16862d0872ea99f441485a54cd809e01442a446af8af6099a0f9c1f30d5e1a22100c075040111962ff8464a9970f5c1f64465855e11920e5c1cb0401532680e8525202d531ea6385290a4a3deaa63d0410a623e02926d24d025511be01a803908dd19663588658a29b00b4017914ca857109ca1554c5a55605e2a61c10908d9371604a8dc48e2f1c5c2e154c188b217828afc60b22bd52fe2cc8c1ea907179ca41520d88864832a5ec07f030152ee012811c8d6b1ad42d654b9a5560602a5bd46320f552d627785590ea952ce9d18ea6a8eb088ca3b9475216209928bed17d2735518615c9460a963168c3038542a95f130c23654ad8c361c9c3968755224a156c19144658bce1192a55c3cd074951861129460a953159c2bd826aa94f08ac0fe81d6a94b00fc01d826287cf0f9c2d6449f8bfa127aa51c02d030552862df872e8d8f1b1ca4fc68f0325527604a858b0485526e1759499841e07a2a4bceb11b8a06147b1549589863172a49c18b1ec55246785948f832e38fa9a7cf5b269e3c02885c1612541102e2cc910a87ef0fdc205857ca91b1c4c2d646c981060292181c3030d921d6aa45d30b00fe09aaa44c0e70151521e2b0856f081d43861e683a88dff00a4870438987120e92218c0590dfe10c2a42c907290717f42618612823f058c08f548180a20ee4018547f841a0802862d0c509dd51f60749414a8f745e4146547980de0ef2801c08d00fe10527fcd0031d4e11a47fc547784d24fcc146547584d24fcc9145473809a012c0d450dd851e437414b5471a15244ec25e546f8822105402083dea8db18642228752a8d701c4106811d05e1157e1eb855f0e5e449439487588e4b43642238724a8d30adca3480f920d249fc1775469856e4c0c0f480710422047417753058b8a4c128e2c2252389519e2d2854282af08b4856413d82b604f40ab82eea8cb0f8c018546388be0f8427a546183c6075a841c4352105517e1138264a75b186c9d6545d88b2421a940c59126b24a04134545b804e00ac0bd52fd80fe) (ReplayFast.packedGroup 6 0x48f43bc905b1062540c2f98af323de0cbc47b483186ba48f43bc905b15ae19443d285ff056623dc82694ad0be62f3c25f8c39098a20c2691c42908562f22418c831105e309c90d8c3c979f48f43bf865d0ef2416c3be870518722f5c50e9475179e348aa56c35d247a1de482d88f7209a1e942ff82b3143a51d4579832f1a474a145414bcf8b06348c2ae832295af1e9456b85f32a0619445e784649a4710ac28e818907d92f3e1ae923d0efe1974263851715f310a42158bce95a310ac5684ad78ca2119426385e706ba17fc159861b247a1dec3868613061652b456b953d09ba348c57c54ad86ba131c91e94858efe197497a544f8efe19743d65411866622929e0c59d26a541d630d85e7088a41d29d0c3cd0925155e19185570aba513a9c4c11900ed4be61c984928f5348843d4527b8446099260bc4c50a2d255e2aa84ee924f0f5c3d748658c1642ba3fdc451099e12d425b85c50c161fe685784908eeb17fc2f287748f874e2491e47af8b7a13ba3d6c4290a2d1eae2ff87748f531674866413f8bce0acc09f47a586560d7491e877920b647ba3bac2b306ba152c314877529591e0e1978a488e9b01b493d46b98c160edc25943038c7a0c0c3a686b918cd1d36232863d06061e0c1ae82b30c2e17fc2f386b90b2e48f43bd8c5908861d323c2d08729ae16442e585df03c608949e082ec8e9b1d343aa4301854246dc11183810ac20a3c18483008f071ae460e835d247a1df4382945d123a53245f846b986ba4e82321c59f282113261b4864286070c0c26486b9176a31445cd46b98bfe470c5d944e1845e02ec14944c9976e2f1c2f38581217a1d9c88294d28607118c35c830326b605dc0ba84c902e643f43c1878510ce219449289cd18ba00c41b281290986117c1f08aad24062c6c090830b021a396c730816722a613823c2c17302ea05dc9ad85ff0bce1604ab290bd0eda1be4362871d0e1a1e149228aff12c21fe43fd8443098604a4018846b0942117c1f0839325f11e162f388ab061652123c1c17306d2556c60b89b489930c0c0ba817726b6119422c817309921e0c4338865139a00c4a3283650a422ab48c390a90772320a3c1c17308ca11640ba817726b6536c3d287a910fa51941b28521112e461ca688922899305cc232845902ea05dc9ad836906ce13243e187c5129e00c4a3291870a4242a41dc89c88993165c1b3836902e61194a2e85e70b0213243c190bd0ede1db438286d70e261b14922895d12aa24f404889568f070d9c1b4845902ea05dc9ad88970f0a1e0c8c3803128ca175429084b3077221e2264c17308ca51740ba81770bce480c8e590ad12861ec444b87af0f5a1eac0538927042e44348b4833f012a14a4290876f1b16370c35984c9257e5272181c4652ac2558c1818c80a41f17fc18582af2aa10c0e0b985e70b0242f43b686c50e3a55949078302aacb16042f390bd0eda1c3438e86f902e617fc15b920318b6110c26194af2906042418482eb05de4a9c2e289c718fe04a42a383af0941483e9228aff241e2582181c5ff0bce21f448388ab02520c2c15783032909558e23295612ac65584640556382e6247ca6dc5810bce1194a2e90bd0eda1b149228b150b0242f43b792030dae11645538bf30b3631fc3058c1f29b60f54213841f075e12f495d84b2aac355840b993a118b2190c4e25561aac24e84a2e923d0efa1c145f894c9183955869d0891caabf182c25b53a18bce551235ccbc52ab62f0a048c3d5084e435420583ed01260244317829f075e1ae49d0841eaabb182c22c946307721484259555b8bce31e2aacd3230ecd486e22c86210c164c7c90d84b298c301ac63054c98b060f5421383ed29920624a635237861648daa56c54b23591dd63b3855720f21dd283ad4ad20e94a1e3109287263d49162f39244aaaf087418d55558eda42faaa9c2190536090298fc537168518be2d2931e85a3109c474413f8616043419782d08203040409f431b8c5e0c6aaa8c30329050c060f883008c87483c38e8642a8a3165ca284549a9021522aa7d4fd0c7d11962328b6ea95f179ca57554d854e4aa2aa5c5612a95430e2d390c2aa974b1420b83cb087d552637d826288cb1194aa3d2d118e1550608683391d6154fea8485a318e112ee2b884baaa0b0c4c0f4446588ca31d2a67c06b05551d8615b82f301f24c0a232d4cf0ca61d842c784650692516431d922f055a089c9ad84632a821424a45817327ba07ac10791e907011d8632994cf0ec151b6872844509de1564a36476188ca118c1a493a30ec22a6c1b395048ec311941a491870b9a0ab4a9f954106d226fc0b98c5f145e179c5f487610e4e244c58486c5021a0c2c19c82d0aa83165c2ff85e72a06317c2229500aa7f118c9d1950592262c24517810d06723aaaa67c4650ca60d249ad84630be6472ca3443e78b060a6c1f38240a9370deca4d524586160abc19e9238909b49143b6446588ca21343268c74a8eb163c8db446596de2ee4159835d247a1de42cb84650bf6179c62f9455a8da1d362ad874ca8a71114159861b2a7d11962328b6ea50f4c7c90dc2b9077241ea5a1c45924351dae2138b428db7172c27a44658ed62ee4232832f12251196185835d056617ec30d86db250e11923b5c76b1611413619994528ed72ee442685f306a2540c8268a2f0b1e)) (q (ReplayFast.packedGroup 6 0x2f0a97acb7b015a2f12972c5990b362a02964c8cb015a22da943c64f190149eea42930ea2ef02148bb5227810a05e28b2c5870b7216bc8b29088a443139c0be5219886e41028ecc4290b02145c3b490bca39f114c27b84f4a3770f642ce8724a0b342d4086844520b141fe2fd83d920fd455e1a99326a0ff488431f5075a18e466269dc45d030134d623c84188503009c015818083a3082c0e8828103fd1a1e34386ad259101ee03d80b284ab0954a1e4d238bc24aac278818082ff0f34020804b01c205fa674c4f70a662f3e0af909296871ca438283ee9627039c2084899888e41fa431c6bf053d218683c8718822303d4088472f87ae1cba42ec5eb2a311d8e0c294928267017409947538c424c7a38ec61d244d1c6e0e793dc8d87011c97242c58bd20b12348c03727911566150927a8a9b08ec16744e98b1e4122237d4fb01c206a21cac32f066627a2191d1511f010c36393872d0eaa44942ad8320833f01cc5e740ad833e110c19180ad25a2315a0d9c1d1040d067e2f385ff05661a443128323015a118c2ac846509ba131c361855b0a9a14d469d90bd0a221db43b3877107ca1be438e870d20f21974237846b0c260c341cc86e7072a067c2748661123606cc217851c872b0e5448046c38bce186c5894691a2860c8a2acc64f064513a630391bb29cd0e5619b832086470e5422183228943140424fc58d25650e562f385ff0566186c1ca87552aaa12821cac39508c6119426380ad09ba127c0558bf3085610dc698449f872a119426380ad08c613743298d3b0a02156419180ab093e31a487284e8894302ac640839508ca131c2f385ff0c360acc3aa87350156128497a8bf289430acc2f3861b0bfe1d4c191839508ca127e26385e70bfe1d74309830b0e3602ac1598b150be60d44a818c69093e41d21cac0ad01560e542218c5a872b179c05585ff0566186c69190bf0eda1d9c37c870d0eaa41e423783230986520c18684a10ab6144c29285210a5234c41ca8ce48943156c23785131a7614ac2978d3519d20e5606c83950f4e45021cac3370e310c8e05580ad18b5067e0248045094102b605692d10646067c19b85e72a321d9c83c8785015a182490a8aa2864702b4968819f015a182490a858125e61d9c83c87431131067e05692d1033d0c6e0588e14833f31f432680ac824f193c23240ad815a049c329413fa0b6473a093c1270b0602b436185e7015604fc1598c81138e0cdc1ad91a281231664048413f832a049c2c180ad0d86179c0558c81066e54643b787670e0a1b5c38990790f0a2a9c60f8599012231fa093c31b28ba02ac5f940ad8d861944232813f015a4cea057c06f23b102b62ff842b0b06131c05582b3138e2174430835b035a147460f87370e6a1ccc398859907aa1c1436b870d20b61a448ab83eb2a4e0c8c0cf80af015a0e5410f81270ec504fe36180ab0ca21194263813f162a179c18d80ab0ca21194263921908c617cc22c862110c6217c63f85371686486c94382bb057215bc0b8907b2902454c1d68390a677179c18d80ab0ca211942638bf3243302ac280858d24324ace1a892b2a43317fc60f8b1508520c2c8f7d33b0a2d2f3e035843a8d8702ac48f431ba43247bc5e786c329c64b4418d835915290c6e2f382b3152a087418d8c6aa433193436151ef979e242a18dc3370b020c6a5e7cbcf0d86450e326885aa09b435460946c381564134634413f8bce17fc185813f0d86184a826cbcf209941761ac8a4aa09b348c23285ff01560acc2f3946d0e66307c214913ca08b42d44784d23815619446404c2f8c3e18242f084bd215205740818138979f179c2ff84450c360acc5e7854d24312f3e2228b138eaa555242dd2d118f91e9685a8c1c8f0b0acc8a1440b8b06102a36cd0450ace4122349cc2f098a3092321c387074d108621485ac863b160c50643078a26194a055c0ab0a261b6487c43038846145a180c35d2a8902ae36c863d0ca6155c05541e38bea122c24783a3271102ae1ae94d10db224745e7830316261b6463382b306ba48f43bc905b06460c74321877b0d961b643d285ff09ee518c55282a1294a216c05581c10f0a0c02055c4f710b6529410b89c5015651742c88c5921fa078c0948693022e0a460c38e62815717fc91e877d0ef617d427b8453183a216ca52855d042e1b2c36b859717e247bc2138117084210740f180ab075e158463e82910c5e07c41838c58979f1b642ff8bcf111e086c82e4bcf86ba48f43bc905b0db2413451c4b138db22c4c1ae923d179e2472589c6d916250c0e1ae830329a21b64a2a85e71a45515636c8c3f06ba48f43bc85970bfe0acca2a430386ba1b643d2831906065324a68c5e52a89532636c8c3e83c7099413481e328a701fc01851ef891e124c26c83a69b970e9c2494d23987e23dc418c3370ee91eb62b784168db3155c418890b06ba48f43bc905b209a1e9436c9329106228a4a3a874315251b6636c855786ba17fc2ab46d98f5a20c4618455785661b642ab47ad8ca220c423284c70bce17fc1ae923d0efe1974a2987ad181d20c63d2883115e7114c27f90490ace13d256bcf6d0312372a418c6510f4a2b5c4188d232a0617cc47b91ef15e552b6215912c9a470d7447b8c391a4648f43bf865d225a26a28f7c35d247a2f3e3bc905b283120c656b87a506ba) (q (ReplayFast.packedGroup 6 0x31c2a5dd4bb014556a62019446ab37012cacd54c98a6e14e4a6455a7879e337a9cac56b0aea14dc29d939523d206941498206a8a714ec29c803b28a5569610590ef850a43ba003c69b0d3219ec0a680350596043c0038664ab47011c330424f8bba172412782ef25b9568606580d71939567e025804f052d567629b853b0416080aacdc03d0a7614e404280f900615666acb8b1b159e0cdc4555597ab2e0cf41978bc6ab2f249419888d2a3fb15ac2ba828e9a23344466c818723fa4dd46585595ab162242916d22d188d4e4e29c9392ab2714dc29d9366ab2314dc29c83bca1b705ac0b790daa0bb4174567558f96762f6c0568b8eab1b562c51f8891066e2822ac5d58b178e0cfc469558b866a0ccc49255898a765262ac3cc8719ae08ec669558587261242abec4812af9560e1658cf698431664610558181ba01daabfc42b146955f61e69420aaf714dc63f424f8a76093ca4c4d2581fe34927c9c2c905963e4aabcc33d282555de0579575879e10faa85cb1b124a04346234ef1802a542c778557388ca30ea99dd33b0ef155c62c090eaaadf0704a7d478b86760cfc3c553458bf6179c5f89067268955b65f88612aad7114487b484d909a18a22a7c4470a9d55a60be817908a6009ca3255678a4255968208e55083640eaab1c60908b24f82ab0c06100ba138aa27d44f299b167498654718b46181ca6643bb87920eec95153e1809a014425e50ab8baa51c2674c4f7239e133c67493e1091933a6267945d0e42424c67484b500d642aa9f0c4cf28ba11649f08073078a424c42c848e85af0b5c9a4540780a2501aaadc0df2aab1d341c055518a02194aa93c3492a06173419455199b9a062c75c54fd8b1e18ea67fc53b040e33faa73c59f0c81524ea4994db8e56413a360c619088a17bc36054d78b120cfc31454d5830a36fa8abc58f22ad534e0868ebea93b160c2cd829b0d6a5272a64c3c7077d530600a86210ae60f8ca6a51c1888a4702941c7670c5945fe8bf87668c831904a6085b52505530686685af0c814c863019320a9270cd42c4821b0dbe1dc431485b506415216359876f0c59448e1119122a907005495381ff041a0bb2a36c1e905d9255e8259105088e255c86c546b87c20e42891c5a72245515631094c0a2434484314544d810a06a29a6c015056e542c9a6541f92fe02b44b542e7802a0bb417382f2a7bb42842a15121a2420c829e4c20928d543c609490f0a7832604056896ca5332d840568baca4cf072494c9266a7130c842e084eaa64b4c94277533ba1ca4dc2992c72d0d2a068298fc1cd04694bd60568b6ca50f02b45a552558af6103a920c5cb0b8a135c09a84b68a332fc428c522d978e02b45c05213834a507a527c369149d475e85b8bc0a39b0d844a751bfa40625328d1cb4101562e524a4c96b21ea25228bfd04b21e92e861b391ac96a32e840558b50a2db14ac2978f7aa27b2ed40558b6aa16f02ac5be5067a20a46fa21ed0b5087a547a61fc0ab16992ffe5c880ab16792fc6263846497770f5c3924aa581562ce2541d4fd261d21a61b5836710d121662e585c50965215619989f68f4b02ac45f4711815625d2377d02d03363952372c945240625ea371c4c124a919f6073929c8b771c44399442d866e46b42dd91a287e310b41f880d30b5917d630091c28be710a4979876920cd11ae077843a802b17d400a867d188217cc2f185f5002a11ac5418b530d3f0d9caa2467d802a17d49688c3c88d717d400a8b5308d6171490a446b88d6310224ec4ed07b22ffa235c0ab24062e8a00ac5f32ab60052093c9f521aa2d1200ac46b002a049a24ac58125e5005626385f3002a11ac2d185e30b8a42fc3b68771093a197428b84292a123022235c495002a17cc2e2869f178a46cc2b891cb147619f42358c688d3f0c6497a4495a5ea17cc2f191cb1476484c3b3910502e61254634467d923e49043b39105092b42d460f446ba39628ec8d98233068a4d6c4e39203154e217c0ba8b7b123e53ac1b2833f18b643f49924015802a1e942f9846b092a319433e87a50be6178c0b989c316ee0dacaa2467d802a31fa24ac01518fe46f42f9446b98fe2f042fd859f06c243343bc865b10ba246a1a0c367165100560938015015a2dda00ac4c70be600542f191cd217d005600a8bc118ca05cc4e181ad123506be8d985710c95005622284c70be60b0c2f1917f0e6644f406c869f22da06bc85b91d7088a48b4909849506821c9c37186f90cfa1bbc236846b002a043a34fd0b7088a48b490984950e4e1be42368187029606d41a086e50d3d1e965518b77015a480c5e046d3879e4dba2f9c5f30da6216c64046d38be62fc4552859f0bf617d461f8bbb08ca131c42a88590586178c94389c5263e18fc3bd87790efe1c34872865d0c26145c0a880d9222a1b4c18880ad178605cc3d2531fa7823072943c5f30bea30fc5dd846517e22a942cf9353035a24725f8c5f30bea30fc5bc80ad24062f0a5ddc5f30bea30fc98f85f3250e32042fd85f5187e172c99d938918ce421c5f8920316f22a941b48c1d01622eea9c4c5fb244a1cac3bf923124062a9299dc5f3138a4a1c64085fb10ae17342e28345230e46cc0b9935b16f22a942b8823318ce05ac2cf836726763164a758c7ca677513438447a58f4a319a943c5f30c7a4a1a98fcb79015a) (ReplayFast.packedGroup 6 0x8dc002805300121a94337809703120dfc76c4009808e3bb4969800919a2333c335823704ae094c7858edd058e076a335c285213e14f482343b384ea0a7a1d5d0b3245207fa1bcd25d002a0b9216fd137036907ce23a84830bc106de23288f4825f091c8e34057a066106c817401380ae04bc2988013025e06dca238403256a07cc16f41b780ae06dc09793f1022a17442ed84bc836f0de409780990726176c2e4848b036e532469e8d2d2b7a2fc49cc437983be04bc02b8013018e02641c985db0b92100c0528511004a4f8c248837902be0d3c08d437983be004c09784030a22031c05280250bba17242ed93f306f2015c04c83930a7612440af811b05da49941bc83ab019a05fa1d5cd070c2234021bcc37d00ad0b7e68480cd194907de0558ac4825f04bc0f9c37f00ad04be02b8013280604ba0e4c64b0ca504be9eb8c9d019e341202bc01301be015c29d81c919c6033c06d8c9919ae04bcacd92650cd5072600980df287233aa097c03b0a7614e490b4013992e004c06980c9193a037c66b80c7034a45e2009c0df03e6004cace8379198219e466a401383e6325c06480df002656941bc8c98802707cc16f81c9036e532406f805701320eac1bc8ce719aa33841c2849b076604bc37e801303ed0eae0f980df06f233020f9c1c901be4f4a0dbc5d10bb606dc25c41c9992e07cc1e781c9018e10fa0e4cc9701be07241d5852d0a3e33aa1d5c0d501be14bc67141c98ba2176c25b80df03920b7c37883ab1982149c66646f199ce149c69e43ab81be14dc2988ce10936315a16fcc9703e7035469c41c98a6e14e41e141b7878e4e5a06fc0d101be325a0bfc1c91945037e0658ca901be01f406380c1054250f208ac5370a724a2a087c1f30255037e06b80d92b42334c682807d0a46342204ccd2901321e346a2409d9926061465c4099813234a46a28c9f021e33ec695809d01be34a46a293931a66036429c8343197600d49f5869b022a118c1d58409191e325208ac10f1a52351408a810f01be34a46a29393068632ec69980d9013233ec46480350cc219ec69593eb0d3602740c292d70de206dc66580f3032a4642087c0df021e145416f8d44821f34a46a280df0a72043c1f283ab090e05fc65f93a9030a325a0bfcd4523ce34a2087cd291a8a4e4c06f810f1a8a34a404c817f197e327e243910a82ff3514694809919f6232406f8153006a199434d8c8f193e10240bf4c9f9a524e4c64985ab06f6322a647c0df030a06ea464d593193d0b7e69493931a71043e06382df278e01f49fe40999a52351404c80df11924e4c29c810f08c6121c66e8d171a2a323c658851501b2102401a83a7078a344c02486670936514c6624cdd813235146948611022b479c64a410f9a52351404c85390756102466e8c948133351406f8d290132043c0c28d191961043e6948d450132027406f80d10066232408793cb1a2502666948d450132184468c8cba8133027406f88c91a5235140c2810f0c220264695410f8a720f1494983a70a064e7204ec0df1a5235149c993b08133037c0c280d1006634a429d804927d61984337867b0132118c3788115287600341618cf7281a025a04cc0330cc219ec29d853928420eac03a83e5013202740068237021e07a4ac14d19890e508403992a099f756446944cdd8c22323a35ec6bd053d334e06b80d1191532860a981451995327e024804719f523260a986a182a2345a16fc0d9194105fe29b8bee81bf34a40bf82df0d42037c464852f034a56e2464c37d1a311b0e45a80ab11911a860bf82df1a520ddc294837d06fe17242ba85dd0ac614ec29c86a1090e4efca1093a704d201d4a3646a18bba172417786a10d6333c49e146a18a7607ac0d291e885bf05fcadb8d29194a1e34651837d0393184464f417fab6e34a464c95b5277205fc67185390392035464393bf19d5072616f8cd32b4a33540e480e102fe55f467380370096010429d85390d62321c03e803101e603dc66081490d411ac666a804719a600dc29c8cdd0cc61ac41bd8cd90d86023c66a85730ac6105424393d1252e330266ed57d19ce05540a48cd91982084c8528cdd07464f4266ec5390d870eac2438cea82ff338c65590ef190e03549dc86c3029a053c66c817f19cd1b0e16f8cd32b4a33540e480370082569466a80e1009614ec29c80851a4a00c466080f30d431b0c33cc2ff19b919ae66e8cd32b4a33540e480f300fa037465585750bba172466082ff04aa19ac66d82f3065219e435082cd0fea043c1998aaea1df56fc9f942df85be56d49dc959b049d0b7eada8ce30a7608449cf93bb03d20b0c16f8cab2b02339c0a78ceb21de10249f950ef806a336c11b85750ac6321c13480d503164a94ad190ef19a9560602580410ae6158c29c83cd0f1a059c1d395810829570e29895c181da10faadfc40919d504460a18110ab7356e40e255bd9a7a126c66655bb866a18a2adcc0410bb614e4039807100ba01ac0b29421074e078c2ed85c90746123c0af93e9023556de6768d451a5214dc9c990af2b6e34be69c841b1a5d56de694878d0a6e42bc2ed85d109664fdc9bb8c08a7ef05649fb51e78a7201fc20491e727f9514e02680ff28a556d69c98ceaab230f14ac855b381ca0712ad8c1a30389485e0259216ab5f18e428855ad82c60f3c27155ab8a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x30a178c01505e107d688184e283e7058c0f9837881fb011c32c81f4800f05340688185000e03f2401c58116f10e161c2839a8fff0fa49e747fd8066032432b47f78c460adc9a447f3a042390c20d90248fdf00d40198d5c8fd3058c23a83788fcf166436b8427153d1f961ea859908391f8634581308fbf09dc13a8fba8fbb38b471282731c851f6621590c1220a1cc460b47d5854248a414690b1286d1f3e014802d03011f362c88229013e099a3e5c08522e606023cfc9c112de0d744c14797802a0aec179479388562e5a3c8c34b20d11e2e2c7826304d207340f547899c0a3cdc13a8f408f0f3d54702841b1ea51d2e00c804d2291019e17c8cae80cb15842b8826a807735340c28de6803b380c13c8f34803300ec00c801d00ce019442946a58af6104a2afc58106b21d2a034c2cb1e4d01960ff94b080c704342638ebe807700ec42f405780ae391a01fc6190abd00f674a8da9030a3d1201dc03d00d21a9400c806500c600ec01f8067100e0c5c3c482ab0f0e0d243ec87f305360c2c7e38f83047e36923c4c807015601a42c78353196e089c409403d807a201c3c3c0ab102519e62c8841280d301a442b466b859a0b2c6d94625802a41a22f1c2b125090e66279818086030cc4313406980d2179400c83990fc20c043ef43998cf201a63358787003200f42f183990fba0cec03443998cd61e1c01e85e30f1219ac3c3803d0732178e31285810b2e00643e587cf0faa1f3430183670bd6178c8d647898c4a20bc3c5923e80d3189400c80690fca1fbc2f6879080d30064032806300ce01a42f5862b0eda1b143c887df0fba49143c447918c561e2e3b3904b21ea201a3c3c03b007e089c1a393588d4b00643f346798c4a19e440787fd0bd61a7a33cc58106c2189c19b86250f26165c2f591b10f21190e08694ae8c4f0d8431346258c86189487c466b8c82206a321cc8f0c8355648fa4627843a539a30bc3350c8100f601e803f002a0d1483444678b2e0da48d841119cfa3af428a8ec0808301140884019803255643134019808200642c4921087330194031806700d21e2a00cc0190c4e119c3ea8399101e02ac40144678082119c90183990f9a1e1c900876d0d8a49143e745e3867a1e1a233c8130c4e02ac403409b8b024d02020c04110ad025e82594cc8083010400c881b105e025c3f9862700ca018c0338069100e19e4185822d2a4e211c32884452689025e90186788083010404d806500ce201c33c9203012e0c5c3f987d906161e5c01e803b012a04346b2409b803220ba020c0191066179c31385fb07ca185c032803d0076010403388090d4a480c3fb83170c86178c04d8db51aca323423384692639178e00c806500d21394288950e8137006441986a52406190c0338065062e1fdc01e80410bc6026c01e80411ff20fa42958ffe8bc7006441986a52406190c0338065062e1fdc2f183e9007a1e7c2928ea28bc700f4020809b8f3e3a8200ccc9d0032204c424809b09ee201464994931089026e4028c930b1620442f1801500321fa43b3904b1092026c33547e9a0be18a419a87e88cd7189c3359161107119ae3ff8626803300643138811002a178c2e68c93100a162c2fd8849007a01048c3832b0c521db43b3870d2096211427b848d097e184ca8f866a803308b440885cd0b961714424801d00ce139c64f84cf230e006425b81a706ea208e14990b3051920464248823102232744228c9f8c4e153c41c4c9d993a215a411c03d008211442678490902300f4020845309ee124a402c84910461f6401d803f04460e6415082670ace473c313881101562012411c627193a324c42b90ed1045327632888489933165c5dd4c939092323e647881a91eb533486391f49017415483194cc8fff202c05587fe909323d4313863d00ca018c01e803f00ce01a440d8849088210ac40380ab1026480c3f9831706163e2c75182cd0ca60d247f548f58c4e18f447a8652991f00f401d80410a061234295841091eb019401e803b008201a42f88507091a124c20884512559189e47a806500c6019c034862697d708f47c448f58c9e212432688570bca538c4118839119313148ec48158b8a12423f5c44726291f6e10190dc87330d1c1cc478da23e15749c446fd9e520b347a746f18bbe124a00dc5c50ba6124a00cc01b003205ea2f9c5810be51af60a88ea48d53182493e46a5901202b440a4679900e02b44094097869a025a335c7ff06161faa321c80906161fda1ccc2a12949026e01e8041099e123204bc2230b1e32da044c04f009615ec2b782968023034c11d94410d521a94376866f0732004404d4009808e010c7768dfd012e190c6c0800921423b740298ef704761f6a029c0e117d500269698009078e0222004c0530b22010c6fe8009253e3c82321c09700864edc6fe425784c6037403e875684031af40dc41db878a190a04bd2d3008e3bb40218dfd050a3bdc02985ab1e42038c1e3843b08023c92029c0431bfa014c071808980123c82029c0431bfa011c77692d319a2014c0444009801216ac77b4089818200a401380870112428c10083bc80a7010c6fe80471dda0a1477b92d30b563c841e3843f0a4a3c92004c0471dda010c6fe8ccf19a24b4c33580471dda010c6fe828504160384155800906f63c02004c2591b02095c78580431bfa) (ReplayFast.packedGroup 6 0x17948294a3793ea285c51d80ab02e62812511ccd30e4d07560ea857c942f285c3278a2e942f285c5118a370b46542250bc64d1472179426291d9142d2aae2d58c169523116467d4a3d87c23d4a3b4c51b0ed218b2381c429142d0f9e85794e085cf0b9c00a807104220b94177424186722822062c65107ce193458a906f07ca031432692032846472c284824115322a843ec8a910fee2aaa120c241146a28b43ec8a270fee28f2120c59b0b060a6c1208c63122210ac2d687490e064132120c3d71ac20902837d06f07ce193458a506f86924d6c32691cb17e64ca46464f9581f205ea6e2c5e72ad935a66b08bed08522f526b0c42b084e3062687c22720d532ce6db81891ea930ee75982cb1f292a26abf8a0e943f3fac80582f71f65214e73881891ad11cfe73481891ac11ad618585ff0c250f9e16180c50c9a55ec1a4861d07ce089c2c78c6916f60c2c39f8bf30d6a310432885f10d8231d48db82f5154e10ac3ec8c5b18fe114430585e1086e4aa438d8fad041e3f24835827527e638ca35ac6510e7e031423183e70b1e0d2428486b48e7f19342f480c518d20d24994865118822fc448f9059183d1b062c7822706924ca4a4543e7818a1934634873f07ce0abc18585ff0c9a0d2448f833910a6247c1618c41021a1b04659938f1a1d214e2c2864d069219449948c7517e610ac1eb8095299647ec380473f8c9a28ea27dc619218909062c286190432166c14d85ad0e9243943d7873e818b09043268349018a13ec8ab932925fa247c51d83391b8a2fca27dc349018a13ec2c786b5a8b218ea27dc64d188219341a480c5048228ec16193a32a82247a062c4fb09fe193435a850104820d2431a885302e626bc5ac91b715120d9454489af18762f6c2158177180a031421b923a90a730ec5ed842b11fa287c04a833925fa10dc6e047378432527235ac5010c9a2fcc27d846517e209041f385ff061617bc21591ee87cf19345bd4241a1da438c32686512ae610ac2c183e715ee480c544885311fa166c87781d9143e025410c829b0d6a09021f3c64d123e43bc871865121da1934ab9842b17e20f9c4f485170e6e1c148378aec87cf438c32890ed0c9a55cc2158bf102e6480c42981d9147602541f387370a3a06b44e343e78b061c14359871307da15541f38aa6a1df089c3268349215a2c52876c64d09fe508c58a50e38c9a0d24871864d21da2b745ed801502e60adc4718995167619445f681ad0bfe2fdc3a990f117c543b632684a11629214e1a4817510a5438e99484ff28462b7286ed48d0ef9436e03991e2a18f4e8424750c385c21c8282ec38b0751334682e835d06ce290a125c2130422098a041c0e90496020ca0446878066034c88a45538aaa154ca96410fa36a4292007c34519a10036343867301660034007810e8263066417c8130a157083c17650a58efe48f284acdcd047e3e62841c3d7267245a20e5c209039541ee2f88490848b161c19f9485048941de0df81bd00ed1cbe30c872e9ba30f6c1c84db5806600e46da86111ba13a1e0198037007200d47458d5f08123a1a38bc7bf0bde1c5a169c5ed05a51c5e2218716a0d34e9419050218b0a4082817c587205d415603f8178a08f067c29950338efa1b5c3f2411f81ce0aaa07dc0fb023d40be019803907dd0b4e01b803506620b4a810c033006e554a7fcc2fb24993496102820700ea00bc1de4019803234927edc01921b53d4e00c94c09e530064a034f1b803255a2778c019296d078e00c81e29d430064a7545498032152274ac0192435390e00c907a9c5b0064a324e25803252026f3c019210536a600c94309b4b0064a164d3d8032443269cc01926f934ce00c93009a5b00648e44d2b803249aa385c0190e1534a600c91749a33006483b40eb803203aa68bc01922551d7e00c875e9a2b006487143df80320f7a22bc01908ad344e00c9094806300640184077803201da684c6230c4205f2683cdaf1fbe0fa47ed4d05847a08e46cd4d0193fa286419b888499ff176c97c809899f7187ca884cf7852a0d52675c51326893386070955a99bb0dd4a4d4cd58c1206ba422c0491089334e30c91c083eb05940fa437982c60de2668c2b71de133362ef90aa96a311945a84ccb8bd653c254fc605153d331600a93c8900b022c40247e98bae1fa23f2c4270fc932ee0ac95b099731624add4cb78a6e33fa658c5e724191e4600a879080a70a140294caf8b2e4b9203dc0c900f5329600a91e0994700548e842ed802a0bb2179c01505e50bbe00a82ee8bef00542fb4009808a002264fc1a5249d0f9e2ae83e6993b088ca004c938c365282647c22328ed323600a9468972f15bcaa54a9f888e444a4e0c619231904f600a813c8d272fc43494761802a1d824b7c36b21fd217e2f792388c1f186430745a18c32168242bc03927bd214e00a93029097160ca1548498446430a423c2512879211606c911490730cfc19d88aa906745fc8b447bf8bde495a20dc41b0f7d20be028804f2889106e425841b10491fce0cd819d1da50ece8c583b28837012c2148e4f00a2012c026882f08361fcc78c482f80a2012c0268f1f0fe706743f9481b82a605443094813893640e2408cf1b08363c82407c19b033237f2404ce551e4a0674816480780a2012c7bd8e1508363dd2402c019046250b232cc0ff265e)) (q (ReplayFast.packedGroup 6 0x35aa6a4c1eb25524c0267bc52b19ed00460088d4881ab495c06a4e418332065c7204df7809237da50ad2851cae051c7364a0d95aa1e4c53782b10536087450a8a0d0bd24482777c049008a3c5256acad515a310a45684e4f9c9e066c8134dcfa6fa05140a885ab1ddd36ae6e78daaa77f011c0228ec6a4af035c92b40d5a4ae036c0698d908083035497285ab1b223b4c0698040a76300d401b80331abd4e9601494a2a7430a842374d038b563dea663d48f198d33beac387029917098c6458d03154233ba9cecfd70b5640929ccc5ab1ed103569728f4701aa361a93ed27d1e994e5e10883169f733b4c3458f5499ff172467f4fad96ee3c342148c1a9e1b3bec7f98f0d05f63ee277dcfad1df60bdc7734fad85f20bfc7d64faf85f20bfc7d74f3785f20bfc79b5303a49a4c0a378c5cd0de14e4e7bd8e4f032e3c829c4c47108f64b440b3861f062e01d42718609252a45341de52558ad249529bec14502a23bea8a6c53922994de653390c509c5486e06e807d24354d562d58ec89bf337e43f98f0ca68b03648a0527781ae49da99cd2d1262b169c8c752e5a5ca39da94bd315252d4cbe17b8ec6a52f4a5c735524da49a49da98ec60925a24c7272dc14b1cb54c860a2952903694c7685784bca4fb49f477b53158b564c0e76980411ced493606d924c817f021405f4dcf8b56373a06ac0d5252d4c0629d85e0a5f3263c21589bea5cb16ac73552dd8b563a4296bc5ab1e814a4677d8ea325ae36da6c4c6d10dd11ff63fe86712521360e96e820f2a2607aa37ecd891b05033e37e82c905963caa064c0c9019d4b4e28a8fe4a55b019432552a580824a940218df8a54b00d49e246bda1de1af294fcaf918e14a160a6814b02863b2a7fcce9700823bca715ce2b1d2d3e960f2831305d5008e24990c7004601da715cfc91de63fe47d240c9819203547154d4d841e084c17540cf9ac635346d68d77019e010292bd25701a203646d652579b0e03547a34e03a4ae380c0648d868197032c952929e9c1f4a1470752a581aa033c6a4529f9b22032470740cb81a203640658d52a52f010476452858fe63da293ec1971c5d396e0a881451cb549e602580dd00ed49de93c92771c55478e67d91e2a4d716042d687498e92196c921525781a2032c6a6520d85720aec6d48e25072129ee73b8e5f032e37b2539c14b241929be5378a7b14e549360668e0ea47f41bc37d82f2a47733ec2b5864a9bef010c6fb523984761c0a90ec0cd01a6352290dd2150181485e0cb8e64a423065c6c0520d829e050c76a4e61828a054c73051fb8a7617740f482f0a3df09cc13b8de4a3cf4b349c583cf092112ae1e484ab02ba138a8f1c61d0ca547861ae836114ad47462b185730825472600a82dd0bc1470602380431c0146e63d288d09f973ca48d54c85841607fa095c2f926f21b3436786830d463214095468b82860be4033868b062133ae7e585ab200133362228cea949f0afc6664943949e25941b38942949f0dac52751b58b5215f28d8c445021d46b630584b89c1710a42158bcc9bff02541f7400d84ea0032008ce031bfe38040088e0a87670ecc7474723898a1c8c44c518d815a23922a9c4450aa654028c5c3a1006145fe15b88ce919317944645175a5a22f02427c5e5109d44ae15b912b119d452609a8168a2571754895921522911c1e214859907b2107438390bea29322ec1ac8896a26f0f2c22042578446095c3ea512b91760d7448f511f869e46da63cc5e518f1444e0c0946b006127d64fa94cca21b0f7c86946178436185a87fd07920960acc1ae932085b3005416c471d8b4a1c7287cc45109a21242878c035029a4faa877c14f02a6055473650ed810a022c14950e388124a72862c071299d1b8ea9b921d0dc5425630288c093af165ca9c49d193ae2742837c1d3040541b645788e306ba230a82ccf9f05964002829c2b105662afa826c0730236431a50ac42b142927464e88a0882d306f40b44d05a55634127a9d44d03013676872904e9b334aac2f08d05a372060252ccd0514b136360c581891cf924d675c90111b9a062c49a4beba6aa2fac11c823f1b612fae5f58d9c926b3ae48088f99212a3662429c8531b1a3d740c58e7090a724d40c3885294f7109c53d42d185a2236a50ac427142929066e38eb3030a3d923cfc79f06c62902465c91111960d7445b4d99859a21fa669c703065a5042550c23f0e0529b66688aae94cf01bc03a82aa8f271e4c5c48429170529667c8823b1b8100fe199803e94832dd41ad8bbe941715a42b0959e927b24f4520836b12a124f61b38369127927464e8836713d5275e50589d6949b00e401b80331b3128e651c8bbf16ea0d645504a399472299c1b38b2694730d841ae8a58946f29b44a08369149928be52089cf065a2932514cf511e5a0b2c738458ba7ca4fa40c0403f8436162c01f4a1d965a0abc5674a1794860dac4a949d793f20d644eb4a0b86c20d744e74a05a0b643943c649f58efe197483645ef8bde416249ad4d51d5522360d693528e0722346698a3913ea285c51d80ab140a0d242cb870314524c343bc90e5209e282c994922514391c0e6698a390ca228bc4fa8a17147628dc49a81ad24661dfc32e87030a35334e4fa8a17147602ac2f28a0519a628a40b984671269358615c81e899a727d450b8a3b0c06) (ReplayFast.packedGroup 6 0x21ae43d887510da21ac54dc5e52235001e54d84751d76001c6ec4d579aae37c26d7cdaf030a3a6a6b0cd6105dd462e1ef918b260135866b082eaa5873de480a81891bb13e9e13c8fa6a3cf36a417750978c9e13727c1cef9059a0b247c14faba6b600c2006c2fb0019095e32782569e7b058c9504df7808a37da768c3cd0711399e2d394fa9b570ae41784d91809201147684679807200cc6d5425784ae137223acea3030a36da238cdad030a3a5a12fc2d91a91095e12b85210cf20a5494e84fd0a0e097c29b92dc84bf095c29082950cf24a7427e83f90b2201fc79e847b08e20df40b3825f0c92399a12fc07f08fa148430f909704be06043cb80ff271111c612b8521052a19e494e84fd07f2164403f8f3d08f211c423d861f08ea15c432485a31f5617848ee818102f60e449ad93d9260250dc1bf947288eb095c29082950cf24a7428384fd07f2164403f8f3d223a11ec23e847123ce187c84b92c304be36440c082eb0c0e03fc99a8474a7b344741288d49070236a403092c09e7b095c290829508f619e41268261068e01fc94e83f909fa060479e8fab8c3e4aac324857c9ccf187c9558d9102f6169c9fa94fa9b23425ca764d838b021faa33cd2d10cf134760c58d908cf3095c23c847d0a423eac14a867906f6399c68e82ef0baa192caba84189a3b19e412b8521223a3eac68e8e6722e6164423c93df08e211ec6c194a90da6104a6c1c5910c3e360c0f58649005654d2733cfab04ae1484733847d19ee4f629f2cf8b16214f8e0678b10a7bf089c91790ad0baa4aa495646799cce095c29084791f5611f46c9838102ce138c1e7867909c60f3c9ecd29f202e3dec48d934b830e06246b74e6784ae148488e864d1f5611f41bf93f106fa098c6b8864b0df6175491782ef03d6399c0e682690b224a7c7869017157222ec967c32f067a2caa948d5750825447603a92ce9f570dd41a782570a420a54aba8faa9ff331f46388581223a18b27d5c2571f5611e42909173068e0a541bb8591082615ec357914b1ff1463e95e84189f570d3c7d550598ac215c42b582d904cd3eae7d58f3d8ad617443254f2f8b563a726d8c91b0b561a460c28db08cff2854972867f1e1a3cbc92b8f550d223cf233fca1525ae4d5402280f5222a19fc344811300ce28a27d5c25708f6148423886390a1a0dcc23c837719ee035414a847d1e2a118c11b861f23ba463c271806100ea3eac32493f509e628548a99058a31f095c290847b08e218e42868cf708f247741b9837701aa0a5423e8f1508c608dc30f807100ba05040ae84f307223eac324905984924d2c9489179231e4a7c1028fe11dde3c341d9905915714a4611b8e4329f6071c13780d51e2a246c94f8eef15364a4433286610d761a8c14f92f11d2d4d2e94f8f7a9f57187c3258d491f55398e9a589c29aff35fc0c28e62a797228c48b833111993f1e7a585ab1ef11f7e3ef87dc9f5b42b40f54e898cca1aec14f8dcb84e609dc7004c738a5e07d260ac5630aea09aa584c45328c645cc6e54a9b9d123cbc0c28d9a8abf31c448d89c3253e06b47bc447596ee3eb454d8c731772157c58443f7802a4bba12bcfc707ee11d40b184812796193c14a84e3233e095c0b184e300ea467c03095ad1092081484980f928c2472c716818100fe10449ec4af995f2305457c842717d14f6694f904084af021406091230df6095a9e5c3f702c61f241bf864f052a138c03082a108de030c84980f927954f5e00f8178a79706a48e58f1a88ff0b4478688ba87ef0fdc7e3847f02ce05941c0447f8c9e138c1e6801b07ee0a54aba8fc727ae35c432543f7a5a20dfc32782952aea33fc7e393d9079a11fc271815d2796187c03f8247253a45cc1fb86490b4e4aaca7d817aa7b3006c9e593d780fe4f249e9c56f0c954f2e3b1891aa793503c05251f38b56405a72dc5ab1ebd364e2b391f29ae31584a9247639ae21d8c73d4d71a92e06240c38d708ec71d8c6c94a159cb628529e3c15d25dd0b46168842b085223528eec3c90781092612491dca69706b4638530982c6460a8a5d2d10b4e550a7e3c64f052a0ddc1a38fc7049a187c03f929d22e605f40c080f901fe33fca7d85a7242a0fdc00d4fc7869e4d5c327834706ea0ddc1a7829522964c248638fc709c61754082805d02ba4854a7d8f1aa6130a542e9845327b24854325817d01161584a7d8e6704cd3f1e327834f06ee0dd41a3914b19fe0a5430f90c709261784271843f0c9201c47e385670d5e4c249a595349f8f13d47e387cf074d452e14a85c50b96485432585610ae215bc13384f51ff3399ca7d817c881f11cc2074fc78b2210526abc1851aad3eae2b0914a9f0b4fd40d44c218b2e308277ccf851f8e0b2c7494b7396e610a45a44ded9df23fa417f8faa84bf097ca0546af8ace1aba064c0c91ff10ece1d98deca78b24b41988938a78700d40a59116a60300c422b83909f23052c7c852dd98fa16042f28c5718ca4cfc60d4f9182a24b72736c14b02a23a8a733c15d09c601d4a2181ea819f033c7338e6d058e39ba7c5d3011f163ab41658f90a6fb05749fa5257a4ae39da034ce6b00d23d02980cf8b05920b1c7444f879d2e3f241658f86863b16042c2831ca50b0a6c38152579eaa0b2c7974f8b9f163a8c1668fea9c43012402380431c413c5601a80390066))) (q (q (ReplayFast.packedGroup 6 0x6c07f891b08ea01fc97e8473868e060216cc1b519fe34dc228849305b24ac48f1847285b306d467f8daf01e2114469b9097035203fc80f86530c3e4854968864b19f6432c3ef8d351a0a0b643248a6f13a63f7c5178dd8a03f425c30e83511b313fce25e8eb587920ef20dac1b51a6f12b40d441b5836a18cc2fb41b5a28e36bc3ee81950352013409a80ff094e41642728181079a01fc208847505a234dc7bc8e6d036a1a6c75a93a90bc244ac6824eb5a03e3ad48788ff2a11738843ee8f7b1cda445a6d7c437079e4b2cabb81a9095a422c2e385cd1b5e192c749508b835212b4abb8437079e4b2c2288cff2116425e3119222a117422c32992d10646246a845c61d093e366282cc623064a3f6c2f04fd780064e6a775c2f905ee3baa6cfc2751b3d3e46028803108ae0e1c24943e9a08237841f490349cdb3e4473642898512426a7a2cec91e8239ac7a28fd580d21a2a033cceb1e86019c7a54fc984b6422c03681e8860331f45888aa317820c0463f4fb981562d9a7d3d0270b563f627c3c5610ad20a3a7c1cd031e993a3e74780d901ae3f82747cf4d01b63dea65ace971d6a32d47474f69a5ae3d527a5cef70b563c827a1ce9d0b563af2797d1f31fa53c6e953820705720bb278cc0f926ae0adc0c04ef9a87a1d8a745ceb11d4e0b1c7454e9b82963a9a749c6330ca53a463298351212535b657c847e88eb229c2d584751f8d35ae6b588571ad91d1e3a385ac9d0316143814e2b9ac207ba701c0f9030137c69eb8f1a8a5b03b429695749b9f45cc23d94b8977b2ef41978b0c9b6309e45244daf8ad611cc23d87ac9b4f16042c188e0941b28347014d878a3e10da6b1cca302f9314e6298ef89a6b15c42b0826720b24f9a68ec16f19ef0af40184cb380fe0c940bc440f881e3da2639c95f12520cd44a94c539f063a441638e80941b035c90e486b8b2209a23efcd35172d1eb62b087ac8fbb49dc92647c99d2e3e1c7e4868b1fa91cde470842711dd1ba69de8d1929111a967c38e2a8c931f7c3ee8fa71fad157e651930888ff3de423acebb030a3762238c4711b623cba1fbc3f7273216ac207cdc9030a3ad21fbc3f70b563c3423a83110d9a1aac1b882731dce1a2c74743f7a5ca3ee49aa868b25ad095e1fb82571ac6062474943f79e86361c0c58e6a85d3518c37f400d828e003212bc185030e369a029c5690d490106149936b0d49001e84b864f000d006e30f85610ade19242074007800e095c14a9414800f11fc003801b05d2010402984790832148488e847d22e6095c32585d507ee0bca23fc007003601048b9834502f90ba6295928c80a7193c020805305d217542e98007002a431c00d917304ae4474271816705e20fdea2d81e880a7120402942e98082193c14a8b970c95010602081630c9e138c8cf801b08fa33dc639855e80834b443278cf7003631cc00382c308c612fc14a804107ee0dec32691ed05d20b44435917901aa4c0c53d814b25490ba68bc82e9202e4d2c68e92e487ef010488e800704ae3582174d2f9039b16ac93e4041a23a0a5467b801b18e6001c12b837306ea0d148f681cd08fe0ba417885d5242a030c02042e983d20b860138c52839b1bec83782f08037006c1fb848108fa014e37484108037193c1fb816308fa33dc14a911d1e52467400d805306fa246c94f92c280a70fdc00d8163052a4474794919d08fa33dc12b81cd07021f240d48053253e3c3496188ba839b0fdc00d864d02c6138c0308295223a3ca48ce847d19ee001c12b837f039a0bb415c8ef125b907360b187c9052a4474794919d0df607a40e6914b253e3c3445d8c7d0e06296c59b833f0e6d006e1fb8163052a4474794919d000e11f42408cf705d20ddc1708a4d06ea03543e494fb04de28346e7929f00363f9c6ec86bb053e28be11d8f9c941b4a7c7bc43f78c9e0fda453cdaf1e950fde0038257052a44744538a0d1ac2059c1bd83f70baa28bc17943f78c3e485432594fb0ad60fda506c007114e447414a825706e60dd48fd8a0d0baa0bc4517c1e900560734a24914b29f5283600a861f0c964f1c73348a7a23a095c1be83771ac11ba629595ac800f4d5c00340c9a23a4ffa003c0c9000d1ab6968891a81934b448b9864d25b9006e33293eb008a3c62003c64f223a4ffc968801b000e0a5467b82570c7a12fc326838126f2485485d85d326fa032435682d110d645e480b934f14f60b2445346ada53e191e80b81f5a6963dea064d47326f209bc8ee81a9289a014c23f8a15032a1d8c42984790a1a05b488981c7253e3c341b886e90da21ab40648cb3259e0c42064cf0525b23eca00dc007052a33dc12b837d06fe193465d92c1233e0f3488e81f5003614340b992132672081423f80c9202e3c347f08a2f259e0a6c4ec40c9863a2b5453787930bd2087419782b1141a44843238b728037006c325856f22e24b72003d11d052a33dc231825706ee001c31c850d06ae05cc1b9837523da4b440b991792672081402082d1112e0324786887585362202020d2d1008249f42d58f0d1ef606b45b84041a5f23c347bd847112560a6c49f4007852a0ddc67b82570c9a0dcc1ba8357000e47b4968917906460b449c98878800f0c6414a8463064e4df40ca80d50c7a53ec50a939d04de452c1b786ab0d2e001c0da8040800f3f1c6d785ab000d) (ReplayFast.packedGroup 6 0xd8c5944da39bba08f49378f489afb36e46be82fb1b450bfe79282ff1f893caea0f89a29d3b051c76a487d90fa0d944604e97804e07a2749c3cb078e0e42746c36306d22caa742c0ad16f93a0e19f89da9cff0cd43ef489f866a0cec44f4aa5954a2e323d2c7a511a1398e81490250a2a3db2727ce4f1cc62612736c5e5243d398e1b58a6a9c9f0d8c8e64e1381562f0244dcaa714b602ac53440838c4213d46bf856f01064ae23c1c89b0f0629aa6f5d329086d3756263880a9ba708ec79545bb8b76145a6e7cbf1098a30b26d7d0191ec6145480a4d7f9afe3e026cfc225006135fe82085152085020e0418d929ad73ae47fb82cb1f31251e70a819d1db125064c38977015a26ba16cc01508b20b6249fc947127e02b44a047118e2226126abcaad226a2f1a6a8d4150645352e8ea94cc9a0b0acc8904cff85821064a7646918d223a7267dcd7f1dad33ae6ab8e1299672f9c656cb8701562cca5dccc75177202ac5b747a58f4a2492617cbed012a28d245cc919117202ac46649dd9fc23f041399026934f269c13982771a95269e6cf8d5090bf47bc74682751bd5215e165823b13b91b5647e88d3015a2302353c58904364482352cf210332409a33fd13d18dd19e673482731ce119be2fd85e924660c2c8ff46638bd2179c57a462da1ce43a43154577a0964192255d0670e611296157885e88f3457414144158ade158420a841908f2142a238c58122210fde7c08f25032e395200dc3750035031e31c83b28037006c31c80c70ad61a921d9c5d10ad6072216cd20d0ea50b062b285770825097e712929483a723c446280ab1161031e00d82c1079e337c9668423065612fc31c865306e60ddc30f860925a2361cabb843f257a074c1f283fb08c611ec22884fd018e097c67d82d90d4a538c8a38595040a269c84b8d051c4201e4161891b07660fdc7fc81b118e10fde78a8d6b0cca31f4337926b0cc64f3c36a8e831d0a32b473f43b387663fe40c28dd310ae37521d9c14b1ff10b6632986091b5d0b0661782c10956013400d862d08fa11e4228847b094a18e4329850d0d4a0dcc1bb94e325a205cc67d856f21960e440d381711c42390c6d487dd038e073c1ab9275046e0b64972929f1d2e39b41d942d985b2052c0a68f6885b31f7471086630d4e33ac9788f890b563e7a160cc2f032a006c316847d08f21144268847b08c6129431c86530a1a1a941b983770c7a187c30494e325a205cc67d816d0ac215c450a81a9097a53ec9f983bd00da031c12f8679005e41bc13382c10cfe0b6416183f708e130be65984ab003618b4228847b0c7230bc3294cb3803618b422884d108f618e4329860925a212f41de9097283518b625295af0035129600d86390ca6187c30492d1094a129c0ae864b10da106403f862d134f11ec84b8dce8c5b023c19580af282a0d3c63e8c3d1236160431687710d1e064c0868b1090db11e4a7b44a5803618e432992d10c12187c1bb89a7243606a443683c9094a0ef467f847b196521b694a886d097933fe01480af01460d1ca0d49a7803618e432986090c96106423c931d10db116428542df81fe492200dc2df08b2006c1bb952b0ca63a4c31b835306a20d24a0d886d09a24d5c4d3849319fe53741d349a7aa2e4bf2436c0af2aee49744369179282a5374abb847505a2393c7bc486da4ba55dc057952b097e269ca0a94dd25f211fc43642df9cc60b7a4d3c465134d21b643e944f10d9398e00d8423065612fc80f8f4b0c9a4b447318ff8a03f1ab400d8f4b9e96194a7e3d2d113853e96839910e9e970d240be4f1ba9223d9268ed1eb1e3528760b58d1c8d7b052c35e4399a0a62872144c08d073104c60a28130810f021c1444ea182864b8274ac34f1f4939860a58e608cb3069c32c47e98ba61fa200cc04b003102462c18090885b0d8c21643f18b060fc2426c5ed10993a463058ea08a93182c2a44e4b802a3a523e1c3630f8528de1b58363146d1bbe3778f80996717849558cb29b5f425c0be401b86e6006a6b6c74d282934d60d4947301fe00c267fd517086d28be7a0814d1cd5274e02480431c95224e06b80d91fbd21d631685eb2a451f7e44180ab11011a96a84865289530f3cae042dfa08216ac7f341b58b8a53d2033c27700cd02de5a8957280cf033405b913f053d006e0ca801b034a069c04281b508a21344033861f0c124854968864b2a56486c94a81d3018215842b8856b258a0ef4036802f0f9e08141928ca303d607cc133847505b1019e0da801b0ca60d4c1a8806685b30b4478686a510ea224a033c4d32126118c0d381a5256a065450a81d301aa11d49ce929705be019a0e9c0e32ae906d600d8085036a182490a80af018106d6749801b034e069479e8a1500960654057865306a64ad40da816d08b21ddca8b8d391c5a55dca7d857b0ade3b4406a828f1e2a074ca2a84a91ada3f1c1688eef222d06d60d381a52aee4ad406a8195097e125c23a81b51e9633ac7d382f92641006e1bb801a836b3d2c6758fa705f222e445994e9116d006e00d816321263cf400a82db08a2058c69b923b1d21006e00d81b509a254ac7498b08836b006ca8b817102da02bc94e951728c652ac78a84370eee15cc0ca952b228e34dca398e9328aa00c40e9847505a2422a00dc1b519fe34dc6d782d90b9a3a4c968864b0352)) (q (ReplayFast.packedGroup 6 0x1db477883670d8a298c167946703fa07642ea8fa887c31814122c2b3066e43fc1ae854b2505026e5bc809b048a2dec5d18b1f22c21de432d8495164109165bd8245163e45843bc90e50cb62264592917323ea2c72122c3370b02165c3139539048a3e5c8b04245968207048e784f722e651cc2b383e307c23bc45288b2f223e36a44f78245294d026e46d809b10ea2b3c5d2833d14c121d646d809b10e92d2e8d494ae90eb0cdc2c08abf10ea2d6204dc5e501362d2c4848c198b024caa5a5c5e50b3a49648b0459d958629845c8409b866e18042f28b4b0b3a026a5a5cb3d156229862c0887588860434261887491e70434a9748db91b62cb446d81c1066e29844798b6c94c30cdc8e784f722e651cc2bd8ef116762d2c1cc8587084e17942cc912124d6087414c92eb14c1236e46d8af097470cdc578c58115c7165ca0949178bd62e8a484c33d066e2b0a47fcae318262e5419e8d8291e7160492187eb0ece2d2c825953691b70cdc7c44755888e179499e4535a36634b465144eb8c521d9c88284ed09d615742e09120889314d422487548d83551c360489588ca2bc2360c6c1112a246460c8173069206dc99488da912b1b0448b890911e6306448c88ff240654ec44a491782e63062479c6c111fe23cc0b98909088e24646d188e8861b0c3427748f38d82245c2c088f298331b0445c48f38d82246447f8917114623cc2f6860120e51b065dc86c1018a2ee43608c55189e05cc60c8c62989f1b045dc8c4f23962c3a627cbb90d8231ec62a85ed02e6318c2238b750c0a0abc4e09200983331ec51a833f18312fa622a91e49743378431c8dc68d83313c5868ba10ca62ee42cb83492652317c22390d90ef243948448be8869b0d3499486c100da0a9c94e8d0e974305cc5dc408987c60f840448030966b17b45d0476b8ed62cd230dc2b10bd20c3630d830ca1170d4c27450738b2e4d026c1c5ed0f55306663d8d831831091610d81d9048941be837835328291b0691786c123964aa22afc6230abd40d62ea92ee83f707ec9744773a24a1dcc9215009824a43ca12ac25501ce4ca494e4c3b98763fc27f4cddb1d7a06147bd4fd38646365631c8a419b2a29027d4cef122e215ec0eb4d959b1a36540c38d729a1b3fdc7d48f10934f217c0c289a6999f45cc94e4cb79a3632a46868ccf001a32da7dbce3f1fe23c2c7e9800d1f6d3ea617d8fbc801b03340064fa184ee09e47d440b9a16602e27cbc58124b53e3e31085670ade0f743644f81898e2fea798ce6114e639e22e4c5c90bb6561404c4edd81320e4c8e84eab9eb239ec1658f3090af215c7e64d97898a2fea42bcdbf1fd2402475588571f1d359e10881e68cd7359c3358d969c1b13145cf4dfb9d763ffc16490149bd7131c2628aee9b1f0b249ed4c7384464e021c4c3cb07111ff602280431bf50cb61968c72816b3e5c8058aa11b9100063fe80b50002363a61cd0f70ca527961399382930b01240218e0c865b4f14196833b13091b6690b8df281073514041865308ca37ac36c8c39018a4ca4987877921ca279236cc4650db230e26f5c0b70db237aa46dc8ff11b632644844deb917237ac80e49e5989e317c8608be88753115c8f28030847f08fc4f283a89c0736549088d58832f391478881971edd37c6150918707021c6c1314deb9f020d040c480f9297a37825dec07f1c052e2607c8df0961b119461c49e5847e0cf419f89e49467081c3244983a7962ef4479d3cb066e0cf4565488797122fb40558b348f3f43141c0449f8f3e2efc4c18369164d092e1c0824b062d0ea6451833b111508fe519891706722c32041c65301063b746f0823f1afe407481a8f81208606241d4907311e50ea66f58d7e847f37846bf901d079637ac1d683a920e6127c2c6802f0f9e1d8c31d85cd2086474c44381ed047e3e8276ecd7f203a194c041938b1bd63b741a09035208623ce761846911e541be99484e9015140a60a4902891e71314479440581d21014a234887898a221a814c1551d953bf60a881451df910168e38404a03f10dc6bf4edd81f201fca3e8f63030248bc8e5875f274538661bd90069b470f649a148d19c323b740cb8f32911f174c24546dba00e1844821455191a222a4196888e84f701cc80f408384f6194c2a880831afe51f43b18deb2215154684580830ca609ec2a88daf06f61b6c24f92fd123e1f7c6d184c50d85334e1b4836311591b6e6d78cd3119d1546041865304f6154424f84368aa351f47fc84370b1a105c1e5874d087d020e329827b29fa163c2e5837b01050d067c081871d8509ee6bf86531ff20e0413d947d086e4dbc2c683cb082d09ee36d816d02e205cc329838101de0a647fc84230c4253f42c791570542172c2e6908d086e4dbc1e584172226091c12881d70afa07c42ca827b1b9e40a444d8bc506b22dea13dc27b11360d841a0427ba47a1df435b87130b5a154413d889a8db7194c1c086db20de422e0bb817526b6518c018506f8532108ca0d906f20e63be474086d50b2e437498746db8ca63fe436d94fca0e74a849d1849f21b541be99485f110fb4e448d74869912e21a443e46038c02180c45a505395ae403a812c5810b0a223a80fc06b087d3fe61ee84369f3f0cbc5cd4f99ab2e2b3c19b8b1a9f134b3c5574f6381d24a72504c93b13f20d6c5044f4b86d2) (q (ReplayFast.packedGroup 6 0x54dc80c877f06ea19745558fe290b713ec42d82d2942313046cb485b90b62f545e485e9021a1b8a42dc513086e137442d842b142254dc3bf865d182d28465ce84c511930cbc809485b8a2610dc31c842b0a2613742dd8d97207920f60b98c0e85a72844169883d25a22bea41ec2d3142220f49688b16907b0494464883c90a3405c28a8f64907b0b4c50892d115d10b4e42d82d318b11e1651190b485a7284442d8c09024a0b4c90086b58ece44149b842d398924b445af833d02e62f0441e885124021d9c83c876d0e1a1dbc38987050bda1ad40568785099630a4169917317bd216e5088a1310b516ee26085ba8e4710a43914a13824a284c90087710cba28862148c16942730745088a13024928661d7919d1781284e96892010eda1c342f684c50d6a2d1a508c307024917be5d28bb7098217ba507c78f182516ee2dd87be940f17942c08abb148e2f0410e83371a09270622389c093e348043b3907917820ac4a8d8a8c93db0cbc5e049e9a54e0ec48f5826327f60e024f3c5e90d6923ce56380ad156921d6987877921ca489461348679f722eca431c3371d050e5631c8dd884830e5412048318bf6419c897480d9bbe3b0431c818b2035125624a8a6a8fd71794275c58109d51f665db87d9171d1ebe57b80ad157d1e0e3c1833d066e290a2adc7550ab62b323aac339065e0cf4503473d9b3a1de2392c277114d07f65db81fd16d916c67538f59030a36ea27dc6c10ca204921f0cdb31d3e3d3a092c6c10c9e049214bc5b109f5049604486c1024a05cc39291b32406085c1f082970e7a0cfc3d7858121d61d5451347af867e20342a78a1a852f46cc10b9203052e1cf639e83d90fd6289462e8a8f0b0a4c3c3be87790b4243943d747eb87b2111c277872b0efe54dc640473d90ce302a14bd20322b632bc2c092430ece441414b83d90f5e1cf214bd2430ece412c9018c1f2a6e0a5a1f0c87510c6319c19f8a2d07c22882392c6c1011205cc09288f30fd623fc4f183d90b32279c392883093cf2c6c19c8a3e93c72bac19c8a1891ff0cfc19e858113d243ac4ef47eb8d820224092817311e61fac62c88ff0c5a316a47fd2430ece412c9878c0c8fd71fac64095370ef2439444c8c1c8fd7160492187eb0ece412ca9b8c1e91e721d446d8a2b06722c1246dc33f067a278a43acc6915e2319a433c9d71845218e608833f142520c657e833914492036605833f14211eae2d282928eeb1c84849806b29f504960e0822723960d1c917830d024a37c415083810e364fba186c2a92aa904960b9812518b6312462c82978b020a5c2f290eb0d3e2cfa092c1c1068e4d6c0b991cb044e0c349d18775250232bc9db81a9024a1eaca9c926d1902160499f8c1e8f5731a46578b670f562a5c61a8b0506ce483a3d5c58128260cf458047758a1e1dd43b1430da45e0704a398a1d0bbe17742ea85cd02de0d1c9ad816b061a140c8f2918b0abe3e42186d22f0baa0d1c9ad817323961dd43d5880d195e0c34223883107ae4224392872b0ee22c649008c8290632f4456c8bf717ea0cf4316430d995e0c342c18c6d160655e4635480d868e4d7413182a703fe150a3d5cd712a9a01923bad3f3253a01ac7c2430d97ca2f9c5698a7116661604300833d1669090e5ad80ad184900fe1eb803f06660c3210cc5850536086412146f7815a2d02334c0ab13d9112e57b8c37180a0cbc22540898d821944044460581562ac2225c5fd08950c362d8830c8b7f17f45ea8be708962b722dbd299185516768998d568ab70cbc19989e68a970dd42928762861b16f42db85bf061912660558abc892b02ac52f444981562cba20fc2b111e50f4e9438c04848b46a465840898d82193c044409ba1ae212a044c09b011231fa04dc0891782022485b808918422f042c0833728250226360809b0112091462e8baf189a160419b85e509d50e662cc842710960e1420f4245848a16041cc8ba721d62e4a1ccc337073218b44188b5a87330cdc3ba8b3e852f160453c90eb1515022662d8089048b2eb40558b6081132eac19b8089187e17ac3d58b5c8113160419b86270b2e473c8b9816d07a615ec12290510ede1d9c83c90ff192629544f8808905424baa122c0ab1661026e04d86c083fb1e1454c41d98b0239b207ec2cf219d026e04d80fd03fa076464041fd83fa2f140fe80ad1882181415985e5066e18ac14b876720f21e1430a876d089202b41228c68852f1d9c882876d0c2a111ca5a4245866e1794315876f0e261c142c091cf22e6159c1e991210436091414b84271096102c1f6839b0126218c37b4297941e447c53b42459502447c50d41fd8c0a09142f28c19173103f604d860501fa07646118bc7163648b41cc95970616112c6378867184613dc8e791731de20f4c2bd856f17f2125455681fd052e0a3c0d3837b06ea37b224ac5830b3208741ac8d27275907660558bc281fb026c0ec8bc5013607641cc80fc8897111c30d889881fb02b40e08c1f01fa3102169c58107aa109c20590d507da024c9c140fd866e16043f58c69066e1794315876720f21e1430286150eda112438686cb0d8a160427b94731de2071c890855b044219a458a844b0bca181418582d30d6a03f424c830483b307641f0d161059f4ccc3bc41d987c2153c47f8909158620342ce85ed055e0c2c90084f728a2) (ReplayFast.packedGroup 6 0x193c03d87bf0c9a142c0d381370c1204cc32592d129c619d455183bb07ce4d6c103861b106119d62b0818100fe400c3b1957708f70dcc51186110b610f9e1ba83470c925054036820487771d8c75b8ceb06ea1c9203dc0630c9a4b4403d817313da538c551869306df1d9c83c951d178101ee031857729c6318432792d100f60dbc849801b07cd0dbe031947329c63184968860921260f9c3b1807f243606a48a3813703024d6c8c58219a5fa0c3494e407b80c615dc326864f25a2538c28683bb06560dd441e813710b60d1c03d808f06de1a4c3b786b304321c0a1b7c6930ece441454a937114f901ee03192d129c611442bb864f0c9a0eec1ba850d107a04dc42d94730c121c8482c847b29c2349424281a7068e0c641b9832b0c96165431e81950832108c95e83c703de0ef41c183e508c601ec1b789a724d631f21b7ca2900d209dc008407b941a01ec43a830b14b901ee514801106de1bac33a807b0dfa357243ac6bd1e2a18148cb8ffa8ff311443fc94e090b7143422886090c9615ac30f8357050206046cc807f0f9a12148c781ea907b1144304864b0ad651cc30f84b7035211ec95590590f950eee327864d0a1a018c22886090c9615c42bb947329c63184968883d26b605ac0b783292316424c2e690af09220eec8a38ce129f520f6327864d0a1a018c22886090c9615ac2b892d10aee538c30f883d070211bc09b87cf050206046cc807f08f653849408a67077920f6327864d0a1a018c22886090c9615ac2b894e318c2187c1bd83170e9a4af41088d9927de121420c48319f6a403c13c8e3c901b381c7ae82791e711f9e7ad81851b791f6631d87630b9a141603f850483ab14dca1992ab1a463a4414481d48f7f4b44a71860929f601bc05794f28e6b1c849b984b68e2f01240218e308db73d5c75281851b71181602380431c3916ee30484b70d5234ea099c12302424974099457780c6538c30485bb25a2193c3268c61037e0dfc1bb8577148e1b6c22c81a30c091b6e03194e30a160694324820726b60a022bbc64f25a216ec0d185768d0f2424575457780c6114430481ab0aee12dc0b984bf16162c0c573916b26e116ee0d1837706fe0df403194e30c9a193c96881950b764d6c10381a50d0d1a4e9008c7c8d0f3edc30dc33d18f916ee0df806329c63184968860913da15dc9d385bb0a161164302c6a90bdf12f42dfd1f71e5116ee7f7900f1e123ac417c810d16a915de304864b0ade4b4430f8451252a12dc1e483bd229a11ec3bb87ce87cf11441f3848c8983089c2c78d711b2615f2229c453091d112e7d18e28825f039c09792de81db03b4749843e872b35fc31c8f6486073de431c8f5e85a70f1c21c413f8852146c399873121ca15da098ca050ef1018e09882d30c9a0e54031813f06062b845fd8f81181a301c2f4810d088a20c2181c39500c6112c16980630a260e5413d8123027e0c0c26e85bb0806130440645bb8a26137482184c18d2621d46e7444b8852166428984dd207e1a4c83f8dce872b0b4c289806306064ca4283835306920ddc1b9885b0db50c0e169813f0c9a0c0c2898437208218e480b83950896146c9918730889706240c38ddb1d7a4a740359092872b031457f832f175d018e031813185a619443604063827e0b4c09880631bd62bbc570944f018a23ca031c2d30c9a144c09884dd027e0b4c1ca8bfb02e62e4c7c0832f089653942158bcb0a024e8c031444b8a2609ec21b81230a02018a1cac4290a2604c426e813f05a60e5428093a302e6018c5cf8c3f18590e560988513027e10dc1ca84c7184d0e5609f851309ba0b4c81e863920260cbc0b98b8510162eba098c513027e0b4c30d8131060710a42158bca8263144c169861b086e13fc8ab92fd0be204fc57984c106ee0dcc1ba844b0996398c23f9271235e1c848d28eef072a3de47ff8f1f0d0e1a24098413f85a6193427d8303027e10a460b87312096533458a44c189fe2bcc81e844b89fe1c5a181c2d30c9a0c0a212cc33015a2da2181c2d3027e13ec21283030a26137426285fd1a8616ec06285ef0562130422545bb898a53343bd87790df21c3487287bf13ce22645a7430385a613ec289842509ba04fc2628605018a16ec28093a300c610a481e83030e6a1c344f38b588b77144c21b84290b7640f45d286391191109627d85130fce0b4c09f84c5141e10dc41e80c50fb20cbc2df8425208218e480b4a0f89f6144c16993290a0e0d4c1a483772086216e2c682952aea354407c9003030120f6262944e8fcf05cc16984ff22ae13ec289861b25fa10dc09f84c50c0a09045f98425202a40f438bc37726ae11fa30dc4ff08a617c40b6904d0c3601ac14a811b21ed186e2c684ff087e41bca6e460589f61314a27813e8983130469f8716883f168c30387e6827f0b4c3268ae7027e0b4c20f89d70bfa111c2738b9d141e0cbc30d441f93ae031209fcae705a6107c41e86050a0e4ca4845832b183e54dc5cc87030ef20ac409f460585a6107c41e84fb098a144c42d915709fe4bf4302927b142311245c14605886e2f5450d8d690c09216e609927b1799181604a8dd8883f20f427d851309ba2844302885b17fa2e546a18d3f083d181657686051585216e27d82d310b614049d18a1294473afc7be81851bb9284e508851309ba534c6028b91065e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1036067823700f6194c29085130082018c24b8195096a01443aa87d1081a0dcc12d81a9289a03749f989e50302438c1fc85cf0ba203cc07c9275142a4edc137828b0fe2216c26080d70f923bca260d2570981216e06d80d91e891fc63f88047008a4efc1008ede8fe3195c9c186650d061a6c09681b91d911f4607387d08fdb12d4028860b1425103602083810eaa018c020807b0ca6148425a8051019e0dec3a6944d253a27943e78281081a182c3f68223077a4f3413247ed80c6010403d86530a421fb23aac063008201ec3298521096a0144067875506ea51344f287cf0502182c3f6822307a642bc1de850f083201d49c347eda89a12d402889e50c161f3ca3c956e8faf442409947558082033c18687550fa30a84a7d4755861a35c41318c7329f5033e03180cf026e52f40208357019e1c763908a408ab7156c3aa88628dfb182c1de46eb82a640a22f1c02f00560ef4039811a87a7442430587fb077a01cc84940cf80f6194c2908063096a01441ab80410352513495a89e50f9e0a040c0860b01f20ef4039807503d20c5c63e8b11019e0cf437541d58c220f82020c04100f614a4329837700c6075428483f907a64d6c0b581a5034601fca0b81df245e434c3ea85d50bbe16a471284bc87a7068c031807b0a52194c30e8041037e50540ef863106ee0754284809f03024aac305837d06fe11740d287d50dfa06540d58fb713da1cca1e7c71d01810d561e98b9c84bf097c78684c71641097e5f884291721075699493fa808301ec29486530c620ddc0df8063179e068c0ea807b0a52194c02081a30c6a0ddc0de806304be14244f0805308260ca468b85d50bbe4f8212fc07b0a52194c0d18377037a018c994825f10da076c25a425f80c6068c1bb804126b605ac0b7825f00f614a4329932908a20dfc68781ed018a06945e7863106fa06ac83d90f9097e3cbc1aa9077042a081c864859525f631c21aac3550fe2352c3f643559f160ce43eb842b0fa1097e305825e8083068c5e7807b0a52194c3188377037e018c02081d583aa0d54136c3cf04d90d5684684b483ab11449948355226e1242020c1a3034a2f3c03d85290ca618c431a861d06ee0dfc1be81bd0356018c020906b03be41f46b894ed0ba6182c0ea85091456014c43684b483ab098c37d807b0ca618c403181952652075425f824106de3c345dc851d8a3a1cc4825885b065e2c74596880b163d09062f18ad483ab276c25a404183460694294837f037a018c0ea82410a1201044f0c86d13b34a4c25a424180c601ec294837d0ca618c40d281d506fe0a349b19395179e18741bb84512652366430589e113b2090458849e1a02e30ec56a41d580f60dfc0ea8a271f4d0756140807b0a52194c31881bd03aa21b40f681a3034a0ddc1bf837d032a27848fb81ff1f6d27860d181a5179e01ec329861d00c60654228932910ae28e437e8a2506dd1bf61409395040e182c6cc42419f160ce4197842b13f5075614081a3034a01ec29486530c6218d430e837706fe0df40318195096a278405b81d51f6e289c12086fd06662b1456491b1159d0756103860b0a7a07524f0c063034612d45e7807b0a52194c318837708a24ca44edc1db0921276642f95330672280a37ec9db13c202b44ec42418dfa0c2c120404188320102521c1db21510d661ac8ad4944f289c4e84a2ba0d64a4c0294a2786660ce45364a258bc62b424fec9fd1e5d284e03f89e4941f3d5c0a681511cf123266aa88c91c212816502804900863922502d0390861280695390b1219127fe3a28d77030a3b224fecf43030e3e0a1ddc3bb1ec127961408d2b026e06022b2cd990966159408a48f38a2a061c76048c9830a37ba44cc3950a2a406a43ac8751cde053c7b04895808e010c70f487582a6052c757483187021d3423994148e67225441884290a361ccc39890e5209621d485a813f15ed21d69878b0690bf2c3c55b80ab1595216e55f94cd156120f69978eca906322545768adf0b2e2fc497d47bf80f6194a392c0e321191bf6197833913d50c0e0fa830286df3fac7828fcf06de38e22f1cd690f2617ec19785e314dd1bae1f08611077504be30e807f287a077c150812f0b52182c955818126b648bc71290a6858f033c0c381891aca0b1c6af447388e648ba349ce5d030a35e2120c339065e09044ff8ccd14011a1631c865286b30cbc19c83588ceb4ad415093b68c374e0c4f2857784ee387a1acca03085227f2181cead06b20c0a260ce771da63dc43a28f770d0a19ec97144738e36517a1f3c1df098104563e783bd078e42bc67f81151db90eee75781851b850dbe0068fb286b306146e043418682407203dc07b25a22c4203dc0630c12193432792d10aee538c03d81330f7e0eeca95817313da069c1f38359287211cc1ba801b265a34941b7447393da11cc5e08c43021a02b45b98eac86b319344f686090266192c2b885610c9e0d641ba83570036099c858836f86de4804621810d17e2217c74c435993da214c2398bc106b22df2239c36f24010f9e1f392010eda1b1452e924515090f9e5438a5f015a29aa1ddc0630aee193c03d87bf026e1824099864d25a2538c28581a707ce10dc1dd8a6f1ef23aec23f818700fe4bf423990148777186c1dd92fd253a0d1c186461b93da0a04103864906ea20c21f3c0630aee) (ReplayFast.packedGroup 6 0x1ec24b81950702015c95a80dd00fa4fcc11b932907f20f3c9c781a7050252f49b380b701e64dec743812d1d1e0042096c1b1019f29cc79881491cad004600880cf025a011c0228ee6825b199488a86bb0d1232d409681871e09033e479889880234efc1ca91150cc21a243518011025a395c3fa8ec480af06a409b94bc8003010403d80630ca61484067947300020b1c09b813500ae0dd4073935b282a01fc9178d1900620ed4854405783de015a163d4730352513495a8347245e4d6c129c5d51a5507be0f78347245e1c6c1c041efa82a01b40f740578ca614841258381068e4ad40d4872100ad092e1b9874d282a089c9f74057a8e63f6c3118513092e06541c086bd068e4ad43ee92b125fa0f9420485031d0e17dc25780050cca1a6c0dc805713c23d52002c04900861c5c3088e488003033c02094731fb6188c03d86530a42018c002800106ea083c9ad81e7245e089c1508253143a42a41c683b92369000600280cf063201ec32985210a2601040318497032a03541638381068e4d8c00087212746424c2318487028236d410593bf0cae199c3558f571e7e3dac1b68f488003033c00282c700f6194c29080410002092a163c37304224d6c0f5424b80c6144c06a8319092e06541c086bd068e4d8c00187ef277e195c34186ab002210c42078f4706da3d52001c6bd03721a5c3418003041706e434d820b0cc9000e01a8033000604b46ad420b808e011477086111dd1075e4ff8e6a83a3004433c82730e8a3b32008cec70e8a39a2000c005019e018c020813500020e049ad824b1acd00060678063000a010403d86530a2614840d38a0101aa51cc7ed8623092e06541b983250d7a004471081690fde19943398f7f0c2238143c48787000105a671086bd01aa06e434d8665006a00cc6b9401180c612bc00884131efe16ac3088f54802305a478a86bd002105a624285f6802303540ca81b90d36018c24b85f708c60e5a002c0cf00f6194c031800506ea05ac00887210fae046c2ea807100d601668c391d305550046067800506ea05ac9ad837b008251cc03d86530a42018c0b78031002212d40b483b51a5211ba008c06300f6194c29080cf000a0dd49ad816b02de004410581d104060ca471290a880230104002837500c6033ca39935b02de1c2c1bd807b0ca6148400890a90966474c3058c7d04d600ee0ea83ba802301040028375034e032c0318135019e05ac9ad947302de00c4429837b00f6194c2908513032a38941da8d291a324f8c35e93b103721a6c00882c7030e0624135873f1b62351a008c3bb07c22254a1f40058082018c03d86530a42144c24b819501aa004439093a321261f5c25a8463090e01c40a0860b149a0f4c2f18383040600149df80590cce1bb41cd8f72800b29340dc869b0e3e001433284cd008a3bd2002c1b90d3219b452680048023033c0b7804128e6018c03d86530a4200ec1b9874d26b600440d48d2b0baa461c0604011819e05ac0b7804100f6194c290803b06e64d6c031885304ae098c9d880d5034e4b6c00883290ae215240eb91c118fa09ac43a8d8b1ba6186a0ebc07b0082194c29080cf00760dcc00883290ae2069c031935b02de05ac96d8549051a095c13180d50a2606544d381d718f909ae47f88da802301ec02086530a42033c01d837300c6069c96d828d02d605bca39935b00620e0c385885304ae098c06a8513092e06542e690a91c4a0e1c248850f18fa0f941fa801104ee2a541e285ab04d50fd64d381d7952a075c1e2c8ff10e9075e2d58a5910b500ee0b7816b28e6018c311819507020c9c192803b096a13041c3803103ae0f143fd850e878b101c1fa83c48983144c24b856509824b947b485ab007a3f54764440d8e3e19940228ed51cae103476745658d7a4ec406a81b90d2e1a6c34180d50cca159402289ff1cb1173e22888152211159638f8665008a16ac78e8e5f081a3c4a218d2e50b5627fa002d2bf008e01140028edb1aea3b9c3ff8ee4807700ec7c1441391923d021e2c387078a428c1de403b8a2606540d386bd01aa06e434d93b108261994021803a88274ec42d586bd257e010c4318e3286db09cc17b836c881b11a426640cf80c6103409b94bd019d015e02b8035007239ca02bca050862199c73a846900ad0e5e38f8665099a011c0218e2284d73ddc7b88e7708d20e5a12ec223276d033e206872100c604dc067823700f6194c29085130082125c0ca826b06e60dd406a81a703020a2435e86db04ba171c95385650826143c23181db1e2a173c42d87f08b9f3c544f244138fa242bc20945c7a45242c41464565a54e51142d485650a1e11442e484b30b9e54d22b2cedd2a6a171c2e785d70ac91b6e35e80d500c6125c0ca93b10f9a143c23189db0db51fc68e087f093cb1fc402380431c35276e9d880d513b627840dc869b10c6010c33249e18c223dda4edc5ab0d2223263088f4890c7184446446db8d7a1b6c43180430ccd218e6a78de9030a381242dc9a704011af635e90ef141d1fc606a86650cce1a6c0dc8f7e8fa3182c2818543252610623e4c1e100ed1d561038205004e01b4060426b881a018c09a804d019e01040d3828120fa092c1538d1903fe09ac2bfc3b7288909ae20680cf00c604d4020824b054e04dc0c0808b034e41f4140807b03d609ac180c57f0601)) (q (ReplayFast.packedGroup 6 0x704031800128ba000c10c871c8007000403185210a4a19440b981c128ba33a422c837506e60d5c11b8005035212dc25a93a327e6182c9fc81c101aa144c0318497032a00ac13780030df6159478a86bd081a1aec14f803d1d9201a4735868b1e81000e1378f1501aa1af400193bf0cae4e0c34181d680573c540e080d50d7a144c24b81950eaa000c9df86570d06075c0e89382800b1c840318651000205cc1ab837306ea148429281c128ba33a4289802b044609bc35e8237032a069c3ee936b051a1eac91485c700aa4a74037806d216600bc1d283bd24ea00149c1866526d2104a015c7210002018c0e094731a7219440b98357046e0dcc1ba85210a4a517467485130c4201ec0ca84f3034e06c42d4824903de07e49d8822502d200ac7048a2915d105a6125820502d100ae3ee86bd046e00ac125c075075900ae102802a844b00040b88063026e51cc69c84590c4201ec8898225060215f20fcc72127f234940fc840f048f16ac01e41f9834e1f7439086bd032a07e442d869083f349d412341ef849a09842be41b186ea070429281a70fba000427983730a421c8435e8063026a51cc328817306ae08dca2e8ce90a261164310807b032a182caae84b31c864fe41db81c7044a07bc0788f1500ee07e40f081b12382091c3308e711e5a3d4435192f083633c540d881b8848f1f7435e820100d23cd47938cd124cd08068e08e8883df1f7435e8237032a096c1309275214606c40dc841300564e620d8c6990d361a8c33280470086181470b92f11bc900ae8e08e89082500060158bcf0001039e25a80511a5500060d88001005601ec07383770ca6018c10081ef08a2134499490490be215a424983a703b64a542ea83290f9d07be073807b0ca600ac1bb800100c608040d881bd09ca0f240da863b0b1a15a403084a906fe0df40d581a526d6091c9ad816f06521c2c2ea84bc8363018c00080e700f6194cab581b100c608044ec41b181ce01ec329802b06ee0004031848d040203cc31d8569096a01440df81ef06fe0df40d581a503624dac123935b02de094c19442478e6609046fd41b18b1a104492a863b0b8a06c2100c1a3005507be21b908d0b1a216431d41b18346080425b40f38b8a172c25b40e7838200aa06ed03d1d7611a481840a3896a014430592eb1a55015611185c704cd00ae0158055212609ec02a909300c64e8c9ab87210002490425a838f07a50156051802b000201ec031876328fa03a402a80dd211a4b2caba84b300c2116c22e94bd143a48ba06ec5c529fa194a02acf6307e651f4295942901ba3d8ca5e87cf026e015206ed47300fe4d6c0b582c7245e434c01881a721520ee43ea85a8814700ac06e80a304f6424a051c06300f600ac05180dd00f63f4c32940dd80560004031852b28e6037439087d7274603e4a2684b50b8a182c1c785e300610376031807b0056028c295800108f5028e7b1947d06a60d1ca5e87cf026e194c02ac52b086612d43f683bc805706c400081ef26ae1d8c05180e7253a3be415082a704a20964123837b00aa01ec031865304aa1f64a7e802d005603cc09b85c521c207fc93a94870a864edc8a38df727ca28540008063092e06549f180dd01b245f20f7c0a303620154000807b00c607bc3b187212746424c329807308a213a499485f1218a122c1d381db0f9e12e42ea91868403177c22e850483df028ca1e82a1054e096412380e7253a06c402a800100f6018c329863b04aa17142e585cd09660ca49498281016e521c0ff8daf0a8627b458841b186ea028e000805701461d8c84883808147028c9ab80a300ae0154000807b00c6194c319863706924e8c228848b212603e43e7828100e60174a3783a68147015c000832280fb163c2c692fc80af01fc02a800100f6194c02b81b101461f3c140807d09d253f405791f721c24f2484292b881470e040b380a28363000402a807b0ca6015c03f8063036213a42c794fd106217142e5828109664a4c1c0937b25720c349e441b180ae5554a0a405780aa01ec329806306a60d2495a805680ab015403180010a66133c92e832280ab018c00080550a66135426b943d025f51cc68c40558ca20152096c0450d2e1a6c3418fd70cc903761488f0880ab015403180010a66135c26a83811ada028c02b80dd24f2084412e93ee81474e5c125405580c6000429984d709aa133c92e837300aa52f43e7835700ae04dc11b824d04b603749f992790a66135428981952ade09bc0fd83bd142a028c74388930372080434e8fdf108a3f72051ced71d563d6473d868b1ed9015603194730a66133c7ed8347256a06a469b84a70bee425a020d27513a64e14008c151029652ca000c00100f650bc02080630002149403d86530c6200449d18fd28023100c9bf85232716142486d8025023643e2000c0010082004431c805514821c8407c8f5280ab0004020801100aa51cc31c806326b605bc3858d952746424c39a834d0baa461c86240558022000402080a321223f4a008c0010c6218e4020807b00c6004402a867500ad0156a3980e726b605ac03f8255287a4a7487180310e160a846e8846f00aa04ba008c0010ca218d431c804100c620c400880a302ce015c9f9932923ee0c5a051c041000218e41c0407d80fe028c97e9329015d00460318041000218e431a88310ca2) (ReplayFast.packedGroup 6 0x4c1a18513013200e42ee809d05de036c17a80450cca33b465f91410d3606e400081872512331a06dc5dd05de1ac204ec04300fe004c1a18513013200e42ee85370a76015c17980df245e4d9c02286650d3602740be819503724ee204ec3430026011404c80390cca1a6c28984f927e64ee48a081b9197e061c78d40578aea4e7c3a687568087144c02b809d01b64f4486184632b36032c9b2849702aa0734021817e839b026401c83f48017026401c800b0ccd036e2e885db0a6e14e425b83c326ee4eaa04ec0571dba174429b85390b92143c69c809d21fa4cb41de807320ad02761ba851306e60274042856b0aea14dc29d9179230a01b43ed409d8bb6174425b80130686026401c856b0aea14dc29d853905260f0c1038cc919da450410581cd0139015e9ba837528a60dcc06d84f90a7601fc7e485dd05e2102495a834702fa015c9d444098bb6174425b85370a720f0c9bb84071811036e1b9853b00fe3f242ee82f10bb6174425b80db068617241958513013200e42b585750a6e14e49f9850f08120f0c6648ced26ee45042db829313e2281a23dcd21192e2a8467c444b847208f4644414b82964502218cc91247233ca06fc53b24fd036e06f8ce301b6335a0a4cca1029105560aa86a119cd0d0e1a18cf488270cdc48b90be87e70fcc673440da262167489c411388d2044a0aac15502a63362204c53b0a7205dc6d244079a5e32a2201cc9b013200e406f83f58cce35020a4cce702923302022c047008a330a1f9cc950312347a03ec07d0c750f8e07f905487370e6c4b343e182fa4a6c85643d3867e06921e7cbf11c190f169258ea0809301240228eef1b22145478b435f86ca0d7c59343a78e2227321cdc97b015626821cbc27914a10e5600a9034846b4c7c6d58234871b11f426e43898fc20c421c1c457091d0db619c895e86b3006c14a43258b56383a18bc5ff0bf625da180d3b5190e336c0c58caa85a7278c19e833f13bd0b1e91792a904c50a4619e833f125109b60e6840f14f61fcc70781851aa5099e7a882fb1e7509860398075062d09767cc825d0f05097e97c835f14dd03762d580dc84bb0d84727833d142d09665528bf884ab1bac77e8e9d1ead094e07c9054849b006c003424b925a24ec055892a849325e40558964848324fc4a0836706c2258a112c00102f908060b7803080d301a422541f98bf649a430940cf84ee09cc06741ef8e7e062c6c241dd9d7206147b741d7a5ea2eda0eac4830abd074611391c681cf05bc9ad83290baa039a0d2c1a51bda3c0c17d8fb0836b3ab46e081851ebd03ce07985bf036901569b58054838f06146ef40b5816a1cd20d8cfab030106966f682f905ee3b8a0b6d119201d05a67d78eeb1dfd04ce1b9837d0ec504be09781511d3504be7ac814d1cf504b622884b501e612dc432848a819f269c70040b7892a2ab205ac451026501ee3f38ea880d309cc2bb40679f623f3413a8e3680c7214480d402b896a1bf425b40059cc2033a000c07b00c6000400180050eee00ac1bf837500ce4e8c579865280cf15cc77c876305523e3a015c00100c600143bb8567000601ec01581a3037a0ddc32990490c7603cc9d781b48057000403180050eee15cc2b3800300f6019c015935700d21d8c82480af1f1d01a60318001000a4d5ca8b835325fa0c8a015c77707c615eca8b843702e611646bf80b7187217c43908775235e12d405190ae800b00ac1bf802b034606945e781ab000205cc002800300c6116403d81bd037e0df41bb80672a7a13fc05b812d097e09b48fb886d1e5212f43c5860b1c5604bc0348359016904be80b885715aa35a43c98d4b0cd60d74597809513dd04b6000806709fe01ec0b9800300c600ac0d1837d016e18d4a9e8377034a06ac0028459032a12dc25a860b05a604b491589e91f6e0904786851d04be0cbc55c412d800600ac000806300ce54f40d184b505a6116425b860b06ee3cbc3818339162101a6513828d06b21bec9f2402b8002019c00284ff274600ac520406780061efa015c00300f61a12002c0050002000c03d955127f500464848f9f0d0d0016000800300f6194c031953d0c720862001c0630002517467484590c4207040b9865100061ddc2b3856f0ae64e8c03480050022135426b852b025e00ac23a40418b56229a015c1c100c60004a2e80050055004629984b722be12d2002c0010c42018ca2e81c102e6194400187770ace15bc2b98ce9274601a40b69463009a04d40d38ef1038e001426a852b254652ac68c80110d5e03c43e4401180c61ddc2b7862128ba07040b985670ae633a49d180690a263e3c10c874d04b608dc9d1819500820044517812d1cea378c0338e70825b05347ac4041a74649d43ee8237032a01043ee89850cc21a8c0ee8f3280d30d5ca6c8762800b00040318003034e33a49d187770ade15ec32881730382517428981950a660e247b187630a963adc78a837306ae229c50682930d7a08dc35792a710b60802001c00100c633a49d180630002144ca2e81c10a421494002802b0006194409693a10a26070432885210a4a000c00280630002517424b807b08b212dc305802b025a05cc1318d7100d2214c63989ed19a22ae2096c063000205cc24b855b077601a41bd81d480d3065412b80d510ea396c0dc812d0d2500ae9f981a8800b))) (q (q (ReplayFast.packedGroup 6 0x1be4a579161132d00ee0af803b0c9e06d412786d4836b00ec0af824f0369057e01d850f0c9e144c0af892511c623f4455874f0ede1db4382870d039a116446086d50616279c0b9892302ea182c25b88f12322109c42584691d450736492874f0eda1c3430a88fd0f461e9c48385fd0886130c18782c51a624d14672415f8a1e00ec0af8173036b31e48dc4191839222f20afc15f0bf6143c2788c7910f622a445f830b055e0da491e877b036a24820afc09902be015443d415f8e9e1d9c8259537116a119c438405591f6241426488be8077143c01d805502e6000c327922d02be2904ac7832b069e490c3b783550e0a435451d415f8b02563c047835507aa109c1f687050ede028a02ac03b0c9e057c127922d1282563c02a8247039a03fc0bc808514820cac1a7924314121dc404a868f0322066c6ac41cd94820cac1a7924314121dc404a868f032206646c0417f875e1f920afc16106ea3d0ca85874f0eda1b145bd8b15248a310207ec961135e25dc4e6817f067a043415785811099015633e93f307c649f419285ab0d4900ee287851301fa01540b980031c9600ec0aa92fd048e057c0e68b7c82bf057c0e6c35d1781057e578833703990556150834f1d2a48fc021403b8a1e18f4279817102aa4bf4123840d0c7a091c4e8833f0076392c3108373046a057a0e4d1291781057e00585a9234d05561a7820a8147104c92140558b2e0154051815502be0c7497e82471d1a0774a09415f85c20a840ef8f4b048d05560af8155048d057e31e8a3682ab4fcc1f1867d24fa16ac7a5902681470154127815f049e055497e80a303b21d3c1b4836b127a250c3b889cf14a60cf40868095293d05561a3820a8147091c1b4836b14bd015607e863d0b2e143c18b81c902aa1c4402a84f30146137c12540a3869e3a5415087d50086021416c923e80ab0154196835725fa00ea02ac2e104460a840ef8055010a05e407f80a31385077e9f9929d051a01b41d541558392480c063815512ea257c4d6899312720c2c0868339012a1b1c25241c98c7a0c5c120863d062e143c07e8459049e05544ba895f129e0c2c157836721ea27243bd81b58c164c5a0aac63d02a70c5c42740fd824a17ec0aa80fd03be06d40a9836906c62c8c5908b1d20ea54da0a9c59702a607242da9531122d077e901815f818e058405c831d06560dd4123836915c62af45ab810d1e8503f62fd863d02be06d451b80fc836b3a340da813c82bf093c105832b068e4bf40af824682ab18f4180826f02aa1c4479581df0432092c19f92610ece412c8b086e50156259a05cc0a9291201b405c4219801609bc2878621046e0d3c74a82a10faa0e04021928902b648fc78a80d504ae098c00284f10b564e0c16a853f1ddd05562fd85972406055431f40c7a4060d1c10c80c6860317ec31e830104831c4412080fc8603077c127c345056e18941778211245e4d6c0f441df83be05563bd87790df2196c3a78154836b0f8c123403b836a00ec2d5837b04ad091e429840f06ea091a105ca410cfa27f20efc9b322c2266a0eec36306d23a340e6c33f13d5072619b891702a506ee836923c82ff2584185897681734fcc05380a9051a009c05c41618432290209ec197251204f20afc31d0b2e0daca098a87149229d44ea810d012a35ca0aac95f136a190c4d64153a9fe42fa0a4c995084e26820a2d495188d04f60ee8dcc8257267c21389928203133c2e740f78632167206fc4c724f501160a2804481b7040409e40c7868e37c201cc0730071027628f95a6813317943314091a1a24594887405784de0242022c1990255010e7c38c8e807301d47e540198b12185a009c347236d002e6a2800b0032014402685d10bb64f84ab080128033002c02885db0ba24f84026852100274ddc41d400b80160dfc022800b0132077cac4809d2b5211ea005c09903be004c00c800b0a760df401c81e9214201b48f491fd032a566c65d8cb68073011400c809903be004c01c847a8033026431c81df013a56a402b801300324eec021409d80ae002c9d995aa80af004c00585d10bb60e3466f83c919fa12f2021cd1b0c223502009c04306fe010c02b809903be004c0ef94168133002c1d9405786ee010e04e80990602015c2ee804306f6015a04ec057287a002c0ef83b281330dd402bc5750ac6011402b82690027004c00c4057808a0e04022800b0ba215ac02b801303be072202bc0450bba0bcc03f8056808b002c063404385de093c06d403982be0394929932929750066645843108961c0a009c5dd0a76004c0f6400b8a4a1484005401381be0bba005c6510a52010c04e801302aa4f4427b80390032032c9d483f3039a0dec9e884630e4203dc28993bb07c2049424b8cef02a6002a01ccc15277607349d440138ba2176c29b8539096e0554acd83c326ee004c20388e6802714e429b85db0ba212dc0aa8043013a00e41e193770292004c28985dd07e60114ac4837b05da4e8c231800a808b14e429b85db0ba212dc1e1809907260f441f99377029205fcacd80f1277605848858cef1a26118c20140398292004c2898099007215d42b185370a7630549dd909d008a199434d8ced037607361f9817f8c2234420aac09d00860c049d4409da6ea514c04e40db99e2229204ec0430bba14ec04e926505e60dec358409d8086) (ReplayFast.packedGroup 6 0x2f8c3218bda83fb1d3c3b686c50df21dbc382884b03fa30b45b1924515fd07f66588c0483bf002c9fc8345056e480c651860d05e64a9c905854483774a840dcc0730759064e2878487032606e45f385e508ce2cca0dcd1f50ece412c3b787050726212c0dc9233168106e68fa876f0e0a0e4c0d0c84b1825064e0c984710445064e1c983d70b0e13b4394872b0e0a1dc41f78d8d20a1046644f8883066221fa07bd35b040102ee83a951e817313b438483d717c1015e1b48a56802f25b41b3894a8007193c00b891d002e02e400184f70a26000409280150d1a11448aa811900ae096433f8513024a03dc0c7860b09660edc69492ed1c4a08bc05d87aa81ef0f5c05b818f0c1612cc1d7819301ee06845c08b490bf61ea20d0c0ab1901064e5e38b2b173640cc87a418fa3ae320a02bc0010fee31f200bc64f002e000c27b805701a331e44884057802e1604001805701a20c040c78581245e23ac1ec90eb11c6179485f876d0d8a1dbc38987050b0223c445588c11122109c205830b055e20e42a683ec81a31604068818f83a643ac48f40d18342077a048c1bb11c5015e00b85e501a21604048805681a3238c2a788d680af459c48340178c9e005c00180b90002065427b8513024a0344659818f0bca42fc3b3907920961dbc38986d70e0a024c19b8c6500ae07f48f0923c831f468c60940938bca42fc3b787130dae1c145928bb701262e54419805714c903463fb8c648127179485f876720962c940e48bb6802f193c00180b9000200542c081950a2604948aa81090bca42fc3b8868f0126077c10b83370326063c01980d1002e43ac22440178bca42fc3b39079220a1db4386881d17aa2cec1ec85ff0e3213bc40d821f0442113c22680170371085e5c790eb1705077e2c087f717ee43ac5e840938bca42fc3b8868f0ece41e4882876d0e1a1dbc36b8705000200548aa8109032a118c28983d7034240bc0ef833721121d640c9818f0b72113c226821d043e0884049881b03721a5c34c86710caa1b9c0598399105602ac40041df8bca42fc3b3904b000200548aa811908a21a342c08bc10c1612cc1dc83b7178a43ac91e8b1f06ce298c2d28d2928ce138401841b1868a05bc0d841a187ae160490191b3042e32bc0d085b3052d06861eb85810c2a42fc84191f90edd02e600184f701720684327890f124a4c3c39e88e0834313dc0d081df0c9e24420efc5e510e6119c45b41a18c9e179485f8767220a11c49b888f0820304a487e8ed88173000c27b864f020202e4637867f13762f940d0845102ff2dac1b4923d0efa1b5c635860b096605fc60841a193764c3c3bd86cb189617ec5b5812906d248dc0ef8b048173068422880b9139a04ae4e4899307ae165c30584b3133e04ac1d7931b299902e616280b902f90b16987877921ca4dc427683d717a502e65fc8b8103e22ab49018b1b06020c2c8c3922f06e628fc05c80951b7907c65fc83651846109c81341a183e206840be41f193ae4c3c39e8be0834300ec62e878f0e5a1a5439386cb0bfa2e041628129075e320c0d08aad2406169458d82af06160c140f88544834331745c0812906ca06840588c228203193c00184f705b20c941c689bd065a13dc32789bd0bca42fc3b78705131a04040ef90d5060248bc499438d80060b6432785e5217e1d9c82584f718d217ec233951f16810d0e19b842d06c6490c2d785b52a410c9627b832513710cb64c080ab12d90c9627b85e5217e1d9c82583252a6e119c5ad43258c9e13dc634430f8bca42fc3b39105209641941cd410189ee077c180830f045a461c1ba810102f602143d5899c820303e407f8100861f17944a2883312cd0c062e685d5016a455216cc64f08e2179485f8767220a4dc48278bd4807727342cb803a858b31745c0844709461e3a11acc791379088e5ea820b8bca4cda0efc68d068a0f82048d0eb012223520dac00b0c46328c8c141918a260492070c6d91cf901563b2800b01c211e201dc9bb136a2eec4c940038076000c327891e8077000c01d850f00aa05cc0da93a31c9646e43a78767209606420dac173021246e43a7876d0df21b0ca578141916602ac463405580764f4400185970a1e015422c93a3096e17e43058879028243343bc865b0e9e24820a0c63d19a6480c4344055821205040ef8054828321ec438886f16961d3a001c03b27a2143c2898141036a05cc00180890d52392c5bf8bc1015a31120dac14100764f4428781b508b24e8c35484b70c16272c07c8223254106d60a0803b27a208d4120864f028a03e495093a3041601ac0da42418c9e273211ac14100764f44084864f046a07664ca89b7135e2d2c8cc41418a1e144c0a081730006049472591d701461d9c82581c916ed050601d93d10a1e076422c93a3096e0b0c305824101f24a84885806b02824a740da8db5269e032c63e85e50c22119c3fe936c848327242f290bf0ece412c4c88973039220cc8df41d980764f440ec823581f24a849d18223a21601ac0da8219a69e1844105d1df1efd077e9e880f925424e8c885806b02820b0c94e81b5269e032c00485e51b6a119c9b641d9821207644d689b5295e0776387904b22c2267a0ecc10902be4e8a0dac08525cd057e0da92030bca42fc3b3815f209625220e6c97d015625a20dac0a31e56057e3b3904b0eda)) (q (ReplayFast.packedGroup 6 0x19a44fd40038ca2000a10cc0852869085e458918d118907f622894e08007149400141f38e861b7436f872f0e56249a005c00b0729075600581d483e3002c8c141df8016157a0eec00b0a69076600591c88393002c20241bb80161b220dcc00b1ac50686005910c8327002c548418f801654d20b0c00b05cd03ee00580fa82bf002c3f44155801607ca0a9c00b06f105160059432827b002c651412b80160a0a085c00b2555040e00582e481fb002c16a40d1801612ba05ec00b246902e60058102816b002c1454091801615f201dc00b0bc1000e00184f900760244487864f09f20342048c64f0121028e0a088fc812300ec00185030122249447d85fb087a23ba048c03b0006140c04891bd012217ac85f8767220a4112048c8fd0b0243ac472403b8c9e000c27c803b0122319a01dc03b0122000c281931126e248946014093a7822692048cc79007702440018503007648b4281809301460002049c503188e13e46378b810bfe024c58d950b055e320c3058c23016a32f43c24093970217fc4e685e718de11148ad9203068a0adc556935b06ca520c611918507b242d40588ca71c4e1cac99282fd0b85024600185030bca00ec27c90bf0eda1b140498c37012230dc0eb8345269a31b2049c0930005028e15b834526b648bc64640938a06179485f8767220a48942f290bf0ece44149b88c0481232c1c9228b6c8077000c28984f90a0600ec63c8c670b2e275c2fd954f185500ee092809118d2179485f8767220a00ea048c14518de31744e68a9f170100ee912878f1859000e327803b00060e4c04980a30daa46e43a7876f0ece1c1482580911096074a051c00301264fe4287803b014602e499685f90c16213c49040b98126143c0b980a30076180c0498003072602e448288fb10f6130c6588f7f0e1e412c37a90cf0332537a05ccc790147000c04993f90a1e00ec1c988fd11c6028c483932d0c16248a051c5e7124a5434658409b815622ba049c00309ee00ec1c980930136243c6d388e107ae4c3c3be87050e6e0faa04dc39318f2024e49288e30bca42fc04d88f08077193c01d850f0126028c2898125000205cc725818e8147024c05c82410e2200ec00193f90172024c1c9850f048226b405189b510b2293c3a989c88147077465840938076143c0018513012602f409280a327f24cb42fc884e81470e4cac780a30ede1c144258354817b024c001803b27f2143c05c8393017a216485487531282028c3b787670e0a412c12481c91096259a05ec003007602e41c980fd0bca42fc3b687670df2412ca6680bc81fb26544d789b7048a4662049c03b0a1e05cc01d850f09e2024a05ec99719622662049c0030076143c05c809302a603f44e58015056e1d4c0ef4093a7f204249e880bd096a0764084815e807702e400184f70076042c04984f70a26049433f8259090e04ac09e80ab02aa44149b88b4882ab0e4c380884b169104f633f8393027a1c044258b9a827b44148259065173504ae12c800107262f1c5c08583025628fc09e90790e8602dc0aa81db0c5d04f61c98701027904aeac58dff0436218438040938a2604941c9812b02c2179485f80930ede02ac3828b3310962d020b0c5e502c20cdc27541618b0243ac5cc409381262e1a095c12b17ce179485f876f0e0a0682095c5e502c20cdc09590d7217d0586921876f0e0a1fac095cb8f10962e72085c3a702160cdc4c3830f1301042e1c992430ede1c140b0830f0659031e4bf80ab12d500ee001847709ee02e4085803b2396000201dd1cb0256031c01d833d12c2254449e94d08257064c01dc9cd137604ac01d4193862e0e4c921876f0ece1c14825910f02c326544de81490de5042e001847709ee118c05c839302c20004085817f82420db449c412180020a42085c513000204840bf810b025626ea085c49700021604921876f0eda1c14389870d0b2e064c4b687bb131a1ee44ad830b055e279c1f8884d0216199a0c9d2430ede1c14000862d125e37fc4c4417f8002048401d858124861dbc382817f1362262c6ff893082ff0004921876712ae08d20b0c003090e0582090c995139a26f4921893b0b0e04820b0c34525fa2902090c09521ae0fba05ec121024600b40dc40b9817a000c0c980b9032a06ec11040bd8006064c05c93f90a1e06540ba80bd02c24cb425a81390c1601ac94e8c83048e0da45be41618a1e13c41c9816103be165c1c985fb0c7e1df43bd87050df205fc4258be117b2132459c417f95d6300c3218c0a817b143c0bb819527a24e8c88592a1240601ac05e821882c32fe46238c5d19621c54382813d9096308a05cc4f7042e13dc23b8393017204f4162817f17c904f65c08bf90b0607c455680c717f231bc51f83d709da02545a140b9832a121c1c990fd02c20dcc1a2834725fa0c740fe80b9027907f65c08b1b061601ea0b0c19528b6058410091cb2a0a189205cc36916d62ce44fb83d70172025485c41938006064c0fe821f04430654a0d83a500de01cc94e917914820dd482b826c843f13dc10bc19502f907f60ca84870377506c95081b980e60e920c9c003032613dc0dd84f109ee4fe40ca81fd0372077c3a78767209654dc2f284670b022ad419e8ae283fb13c427b93f9032a07f40dcc4b50372415a100c345194907f61c981df0e9e1db437c81fd15ba) (q (ReplayFast.packedGroup 6 0x1e9c49288e30b0246643b789230e0a1c4c305815311e2109c20583d507da034c295852f08623de40a58eba817717ec328844b28ba02ec167875b2096547c47742cf9b4e1e743d085fb088e179c25f85130c261cdc20283a722d902ee04b844b02e621dca2e844709ae13542fd82cf11da02ec46f42cf8c160b3c44b82972356169497683b921da0de2167c5fb059e48c2225c44b0ca217ec22385e7012e188c26784bf089a184c184890d0c16054c10088a113ce22da226c90f26661d72225c44b088e17ec2f38651012e188c26784bf11de547c3bd870d0c260c24490860b02a6080445489e7117d112e8de8446812f194432784cf0daa025c327844701361e942fd945d042f470c9644097899e112c10b864f099e1b542239199012e1d9a225c64f0f49112607f8030888f133c47b44439ad6229221fd20305421f5421dd289064910c629285290a420a0a1e4c4dd1afd004e00983c88767004c1d9400f8026003a141c0130505091600982448007004c00140f7802603da0d8c01303610e0e0098382885b004c83b41dd802607721d4c0130751020e00980828843004c8f3441f80264c0220dc0132315068600981a08827004c889440f80262012204c01314790fd60098ef087e7004c9a641e38026078a1f7c0131c950fae0098e4287bf004c71643d98026379a1ebc0131b510de60098da4860f004c69e42fd802634ca173c0130e150a5e0098d2884cf004c68c40eb802603aa127c0131a2d0746009875e838b004c68a419380260f7a092c01308ad00c6009803080ef004c03b406180c23cdc1334061907a3b3202fd2d31fc10176173900080b740ac28a902680a3074496a404d802a187c3048193017a142a025c78f004313b41eb8bdc803f4b4460d4013809619343cd8013004201343db8001003e207c421804b00a2101c1a883d9299a4ca457988190e7a20d2026c82500961944010801300ba018420384e300990146328804b8096014400f802100261e6c02e805b00be01840e28407049e04943db87b30f8a1f1c8b095652ae21de43de865b09ee42fc2f587b4849f51c400987c10042004c0e283f3080d07160108307000e0714420804d10510716a38802107dd013600f80510096013421483eb05f9013e2148f0c8043014402684b50026013c3d98021003e01440259566809f0fcc010c013004220bc3e04021a8e6008402795630ca5013e010879b00ba016c0e2800100be01842c58345215a12ec3294021852e1e6c02e805b038a0004030835109ca2bcc02e879b00b60714000802100be01842c59423251e093a00fc01f0ca20fd400f801300b60184204804f0f620de4207440987ea004c3e2805d00be016c03084090f8e1ef4ab887b2809f016c030843b0812007c027804b09f2517432482990026017402f805b00c20fd43e387b70c021f142c084230809103e009805d00be016c03083f508121f1c3db86010f8a1604211804f00960a3414c84048813193c00f43f5803e0fce0e0947286f3517421d401f80b6018421f401380b60184009843f00ba1e6c0ca81c500a201341bc84b5081e06b441b84131041004e1f9806100b610ec2048413102e007c3cd80a506f206540278021009601341fa841b1bfa3bb46c0817904f202543f187d31416004a20dc37900a2012c0ce906088270de4028804b009a40e417e849b1c9a06741fa440980c2016c1f9843b00a201341bc84b50096206440f82fd084e39440ce8f6687e7065400f802102f601440268379096a012c27c840903560fcc40f95650846531a1f9c4f906f20fca204c04d00960fda1bcc379082645cc204805d00c21392209c195229d0de60ca841306f210262908195009a012c20983f686f3016c00f80a5032a00841bc928f0811104e02d805d2809103e028804d1eea3b647bf8807228910263cd804b009a380c070818526a1071e7bf81c71d81101e36089be880b165c3a344038956145a1fac051009a408c788849b20550fce028804d07e33c9481d849b20850fbe2f290bf0ee2197441f8a21104d0fae409903687b30144026805d00c2139425a804b20722fc4262882c87a3166421043c9820a33dc0bc43c59a3a06921d9c0151b5200ea1d6c5e5217e1d9c88289030f1e24321d5d02d1f8a09cc7f343a782a2035c8a043a59c1e39046fc4399878e4b2a05cd1db24a2182405c434b961a455c32683a5111626fc58688e915e62464a66877920b60e6458683a515e60d2c45c43a5961a2bcc1a8864d137e2c34579837709fe45c48b992fd074a0e4c9ab8ff908fe3adc6b483630f250e96586834915e50e661a488a3262623321cac5810bca0cdcaab43938be213fc12c438d8b8a223a1bcc05b00c2110420d436d85b600ea196c001112d0c961318d7118e50c7607f81a323b50c3e08594bc837306e45e743058fbe2242120c24120090bf64088dfc85cf1454802410f821e42942dc85c10e5613b42ae85550dc10b962d290ae85b3299c23542218252088208cc55b02310b56290886c858b0f143a24297809a4562148c41f0edd0a2e99d930e8507000c299426d8e561e3a12ccb8908a5091e3019095120d09161148d9e803b372c00e411982321542120c49b1ff908d6106947a80af2dac0568bb4802f005c1b58056845f4d941774223815a2542110c5ff246d026e04d88c2843f) (ReplayFast.packedGroup 6 0x6dc44243218a0e0c84122892525a22482190c3830642112a136c26d0ee1112e10588848707091446988c50a06112c489432184360cd4840878d06421cac2da87711971091663c81258a0e247204fc01517d2164400a91c5013e08a412281170705027e2c891c504ca09a40f2809f014204940f1445782a2238213acfbd1fb209d4722440d881a355a1f3c44f08ad0e161a9947482ff00040bf414f8b960e1205cc61f0171044e0a7811283bf188c1f3415f82be077a232d527002d0f6e1ed930683db07b436042d5834e45da0b3c16705a9002e2ec800a807301bc01c4047808e363a231c34708e5118630c855287230b9c1c84457915a22fc19a8880889f113c19b8854889f27ac19f8b2a8887114426883b7235910be0b9801687470d941ad8a6886bb0d741b4835b159d0d764a9835d12c10bee00a90f909a20e8c521416982d20bea20ed5192021100e3d28e7f2b29026e0a8809a87ab4b441dc93b70df6156205ac0b5276d0ee689193b6875f133c09642fb9f7605a478782fb1fe90e162e9845102050d36009918685b70aec176429182ce138a006cfc31ca63c8c7f2800d200908569e8872109120b6c0689364841b065c9448dcc83f7023c82941f188a212dc25e84d1077907b648994e325a22a7496880010c1219340d78bc1161a000463b821d0c3e182405e82ad0b02179419b912083ab179434f41b98c0e07720dbc91f0bca246c8ce83af0e0e06e20a8c1b5123a054447a88ea82a3247c075d2d101d606d4327815111d606dc48981d5097e2a6c49041d587aa16640fe83af124247d498c876e81d70f94327843711d6054400392d101d640fc2628914836f06d41f281b7086214420dbc1b511d607540f685e70c9e06dc5f890712236243a0eac8eb036a07540f6c8fb0bca45a414888f883ab05441f2864f086e2fc481e952b09b906e63278912836b193406bc651122623ac06b88f71baa247a06bc15111d6244c23183d50b32160c48f87950f3217eca66880b13ea1df420284cb01ae1c1436b884b083a46541c2407d886e361c03e4151884e054447883e50c9e0b420a8c641084e23bc1f2865105a104e6230803081ef05ac07b40eb8c9a24148fa8291120501f62938002809710c475840218e4212b49634017802e00840628c310b2e4c343bc90e509390086010865108c9008601080c50a26012c5f88a83018a2d9c4dc866f1601012e062930f0ef6144c5f885fb289e144c5f885e70df21c346e28309040204242368445181d008600b8651161a0d249ad8021009603140ca8001088a165c2fd8bf1199a4d4c2018151085e1e543cc91168097472c6464021802e0d24025935b245e3234010404b856e0086000890a802f005c63280c50bf6165c31f877921ca0d24994904f17dd005e1a493290be2193430e801708a21fdc305803b057e012c010807500e20a8c109935f041e1ba40f883b906fe03dc520886908850086025861d0be2005c228860b00760afc15e8349004203dc1dc84b309a2134c14b81ff0a8d008600b804b0c3a17c4228860b00760afc3fb8349265201f4075858f00420c0424540eb80fa005c025861d0be21144305803b057e1fdc1a4932920920d3418080218c16076c01084b9218a04e203ec61d0be2005c228860b00760af43fb81eb00960d24994864d09a2134c0ea829701d61ba41338a4110d224d2025c61d0be2005c228860b00760afc15e87f706924ca4326804b06fa4dec8c4834d25fa06d4106807d288a0ee407b89351fa621a20dac74d04c211449ff874b22aa076c8d6404b8692005c30e85f108a2182c01d82bd0fee4ca402581eb21be4bf40a2cbeb0e05012e1a4801708a2182c328806d00960e0465d84bc8097005c025860b0fee18740a285f108a200ec15e853d042a0d340f641458c3a17c400b84510c1600ec15f82bd028a3a4203ec22d03f5012e30e85f108a2182c01d82bf057a1fdc1a493290ac218d4025807103e21bc40ed85408097182c902854103fe43b4712402183b646aa00bc021002e193432881b50be203142fd8349265201f40dc85970c7e1de4872844f08d2115c02589b888d317ec2cb863f0ef2439423489d716cd11a65ee904f16b5115e2cb878117ba413c624444f835645449ab8082837303142fd83492652113a0dac349018a17ec9948468802f11dc01086350692187437f8017230e16940a28012802f03142fd86ff06924ca41a692fd26b607b431a85f10c3a115c19485d50bbe004c0a285950c7e1de487281b5126a005c8278942836b06d484881b90f3d11de32680210002091c1a49329089e031222bc34926b60d340f69329018a115c234c001089f113c4854457a53603e449a80171286114e988904e804307741a49329018a114c22b93110e12008222bc65118bd114e1a49329018a114c1a4935b069a11a407c932924060adca41865108ae0f82234c2b706920bbca82879088af4d9421b8e0b152627741bf846e88a717e4227c04b0e561dfc887444da42a181c5e0444b8bca2864383444787de2f02205c17706f10c5e0008317012625a44a8860f12c50fb64a980ab12a10e9e04f82fc859f042c82a414b86f64c1202ec05d1eb5034e214912726e102eea77876e812f111c32880bb0c9e249404b858128ba244466588f0812f02ec32880970c46111c26785130f46))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac8ab80d30c9a0f9406283850b0631a45e2810f154e08742cd81f281d7193408140e7886e4b0a069c64d17e6039c062858d01d6040c28392b301a6247a081c0e7188202b408740eb8b1a03140758507256606dc00080f3a2e605f2075c0c50daa3104062808125e9039e0628bc481a7139c1124081894200049d183dd0a0219445f894252a2e13d41bb84dd020e4154511403982a22362012c0250382194c1bb803900020094040842f284a4ca40e986d5028217ec21e92c88103009401c800106fa0ddc0e081bd013610bc166816b02e6046c28682c6804b00e4166800106ee07041bf81bf29c64b443269509112e15842b88081004a0304052826901a605cc9ad850d1465034e22b85810bda0464314876720f2547407588c2804b070404084370c1219349688039059a00041be8377034606f4014802503e2046c28882d11bf5020601c800129c6225c0d181c1037a06fc07380d30101039ea8485710c9a0ddc0d181c106fe05cc0ef941701ce14b420a40d38c12542432692d129c6068c0e0837f037e00a401381f107d6142c5cb921b1465020630492d10c3e16ec04087cf030207c4079810a810318248b984590bdd00e61be8377034607041bf81bd037e065401c861f29c64b4432695090c1206bc2b08571010207c401487cf22e6030468e8437014a09a457c8f0d07ce0dba040c01502060bbc2ef84bd0b7e12da01cc10f08d202040e08b0d0072128421b82c306fa125c0d1819501a610a48008f210516409a069c42f06aa02ac5cc4039835602040e08469085e00e45868c2101a64d4c618813f167a155c5c840d386aa034c0eb403988d20704040861d002a0df41bb81a3037a182c08182eb05de177c01c92a70afe1394aaf40398c16068c2d2818d085a0edc01c84b8831b07949ee408188d20ddc579801708d206341bb93290c3a068c1bf81bf0b1e46dc10d80a5010206ec13281e50b52110c216421b8b1e0ddc1bf91c5050e00541be906b1b26098c11481e5085a086c08b848705fa0ed420f421ba1f20e7c1bc418d867a0ddc234932908a20b0c1be81a303820dfc0df81ab032a02a40c682eb05de0bec2ea8439096e08bc25f831f065e086c7868a890856087a10dc21b13f10cbe1978a34863f3cbc199831f012a0d0c2158bb8868735bc6e48db70d1635ea18fcb8f110e086e2cb92fa831b0ddc23481ab03824ca419e8af3037e02a4084831f031a0d0c0d585830856086c51680d31435086e161837d06ee125c0d181ab032a025410d8333176e4404a65421b9b7e35e41458db2831b28d46178bbf16ea06341598333043641a218fc1c1177206ac0e081a306ee0df42348389058606542158451092e146c18f873108fa412c25b85f9221d0e269948af3142232b409f888686872f545f380d317d90cf61bb8469265210bc04dc09b075904160828210865f27cc0558a02863f3c94816900705170be40a38388845f082495386fb085a00e435c400b801608ba093c2c90e423ae2087c10f16f64b445bb410f821e2ae40258b290562049c4b888bb065e1f0a093c47b021f165c45d812712e2043c5bc880306862ca42f28490821f0d4409389711176165c3288b6f261e1dfc32e810f1652005c25094ad166d043e0d685fb063e0d8c381810f0b1e2d9c993935316a5049e09387671176122c2428b6705162d12093d04b299a2d12025c8bb00962dbc55c800112e2049c5bc8017069250945798483166d049e0d68581067a1da42148b4480972ae402587790cb622ec328920116f1012e025865116f1012e45d8ab9067a4804a9b876f0ece2d7438291050e722d9c674945d16a62cdc9d1810d00960d1c0934491a17e1d9c82585810b2e480c52d864512e205cc32f8b6689172de440192ff24c62ca48e58702890b12145ae88bb000219442508b3716de1226262927a890b54f445d8b37000219441a88b6f15e6120e5a98dd5168911ee00088ba80ef0ed403b44799e3626fa23bc315062601da108c0f90f2e084417744739f42389c1398e2e846315ec1198231083d11b610990aa8723133c79e40d1806204ec068839088970f641d6c15111c50ad622290670e1e179c5f880ad199a118423682b1056a1a021c1c13d28360eca1bcc263084207aa166c0011149093e944828c846b01b411a41e19f263e341668fee83bf093c02180e5044e4fec9f7838300e207940f08bcf03be56cc0b991d308ca17342ef8379268e142a0efc04327f601fc11381c103be1bfc009832883bf077c84343838086039411393ef23964aa48e9424f8086059403f93fb26b6472c8e985df057e093c29780312b660de48a9800110da4b046e88e2512350de615b82bd057e039411393fb28064fbcad981a10faa42c41bc42c7858e40721bcc64906590bd646c88e323762352163cec30592401a021c227008617541944043a396010c8498071058d077e0bb837909e2518a021c2631ae2089c1d68ca505ea150c225838310d6077c0218aa3193e0fd432444698382194a225c3ad07010fd62188652875b089c131871b06510e0e6b8950723a5075e0eb8c3086434d6c170424586fe0dd452041b987ea3d4a02dc05b1edd06de8b9890a824b13f44858125048a247a092c321063206dc8bf81250a0613f4283804d03720eb20dbc125114a09140db905f0ece44149b888ea836f) (ReplayFast.packedGroup 6 0xba4042801301f200c41d780bf22f6461429992ed02aa193c3064099802e06ac04c818d161a03cc5f88017159a476456141ab802e03cc0c68bf1161a02640568abd23b22ac20c6c1ab0c9e0632079c2cd158a03cc00b8ab3158a0d6c0d5818d036a18241598af5242a29141ca88a4836b2acc56281ab031a0b34079835b0c9e2c3426e8deb205506ae0d581f7156506ae166801703562b34557863d01320d74aa241ab8c7a005c0c681ab093217ec86787790cb6217445241ab86c60b341f6418d8f5e2b3a0a4c1e11d15050626d84d904cd04fe85f876f0e261b5c2c08429267a09c42de85a0826f005c7428bc08263054446a411f804a47a200bc651002d043610792a8821354ac1e4410380e23e12079c22312b103ae0a88bd681bf31e44e340dd86fe077a055c251023d029621883de80ab01542b384310eed0156a2e805527f6037c22c84310a5e14c4aaf84b5025a4fe4a2b8bef06fe341c06e8c3c80ab037ca2e843128c60ebc0758f3d0a56025c05284310c9e188482080ab2b1e05cc0a483f70b5601547f340ab884e0d540b9810313410296327843101be518c07580970eee51741d78ed10a563cf426b84d5011a125c05580a501e6040c084839a82070fdc944832281e7000400a83d70ea6384c08740a5811a10c40b981c5014a03cc1fb928907d103ce4b38427021902960b98431014a179c0818651021a109c4cf8833128a03cc4ce410d88fe3de475d92fd030e0d1c80a40a582e610c40818997084e11fc78f8ebb25fa029416291cb0e9a0c2c7ff4109884e4102081c36907ee4a2475b40ab8156043a079c29725d902aea2e80df08620ebc5eb85e728c603ac79e84bf0eee023405580f30616040c560801507ae1d4c5e04103861205cc328820115b6119c4aa40f38b2e2f5c2f380ab0bf6184c0fc875d06d2196c32890bf132605cc5c640eb88b2557c25a928b0505037e075843101bd03aea2e84310eee05cc2b79509013610c43bb831d28c604dca2e845900021024a2482831ec603ac9e8832281d7005443e40dfa8ba0c7495d904720ad035e72885151ca5034e0b883b280d30054a62406780d2019a063c0f905e102a62398274812b090478040939fb238bc0cd8f4c810300d40a1938280fb005c329404b9ef6376c7f481890095017e00a836c80974f5480b403f802e1434092850a8037017c7a6401781a6005c000804a802f012c03e801b002e00fc31e8081110e06b4049923d0efe197404a851917ad025603e8017007e18f400d8081110e06b401f80931ede0ddc579817c81270da41b18b1c8103005c079807d002e00fc04985010102037c8164093802e05f203ec01b002e034c01f8249137e012c01f83ed0bd217ec03e896306160abc04a81cd021a118437180932a7a031a04ad3290a0e0dcc803407d809600fc31e80ab00fa4ca48b9835312da02a4125407d809600fc31e81cd01020c5a00dc017007e01f404a80ab137e035c22984890036260204ac07d137e00fc06b801708a612244b6801b818e2bcc00d839280fb06d400b80d3007e18f403e809501d6217c1b1941906961b7ca6d8b6481d700fc1b180eb247902560da801700fa035c1f2810906560d4c4f580950205042601f8af308a62c9203ec01700fa00fc91980eb8efe1974a5681b481bf0da41b18b2081af00fc00b8b510c7a035c0e68dd50735035e215803f0bf6443c3bf865d225a06d200bc0d3007e17ec00b804b00020d2c06b842b01be44b4831910e81bf00fc00b80d3009600041a5834915e6035c4d48dd51335035e01f80d3002e012c000834b06925094579859717ae22344c740d3807e034c00b842f069600541a8950324060adc2cb80d701be250c5eb8bf10bce07e41848ca502121b8c5ee875317dd037e0698017085e0d2c06b804b002a0adc01f84890bf6037c887877f0cba52b44d587531345035e00b84ff2845034e01f80c501ae0d4457980d281af00fc1a880d32652035c987873d1715035e433803e81a700fc586804b0bf6034c25080d717e203ac3c98fa481d7031401f40d7961a2f5c21580d701564c3c93d877f097e131432e8b4d225a25a41f78b5481af2c34215930f24f61dfc25f83cf0cba44b4223897c81a700fc0698c31261e1de4872937117fd034e01f8b0d06a22fc406985e70bf611842228ccd055a419c18482ef0e1e530a069d44f234502a61998131261d012e01f80d7009622941a884a10ca24ca400b89130bf6034a025c0d7007e02a444b859f0bf603ac1a48651265218fc3bd870d027e0c2c161804a827f17ec6e288f681d702a444b88cf007e167c2fd8361043a43343bc905b22dd02a605480d7836a2372054c0a9045a1192054c0a9007d034e0a092c9056a233a062c0ab021d02a646780ab117500fe326803f01ae034a01fc6510c9a00fc63a407d869605f201fc0eb046e034c1f28095085600fc03e80a90a2610da054cdd91f3a02a4053806d1d2d01f606983e500fa18e4069842b01d6025411b864d07ca031497e8dc106662f1201fc0d3085603ac04a82370a2619341f280c5007e04fc0c6863909fe4bf40d58dc11b5a0ccc1bf8ba506062fc479e8dd68357034c1f2807c831b063421b8dd8831b511ca448fde827f034c075809507ca08e411b8103a5fa2e8201fc0c501a619340758c69178a52fc01f40eb8e06)) (q (ReplayFast.packedGroup 6 0xdec0a44137826e0732148c303066a2742143cf1b269e0b24070427986320d420dcc37b05d60b6c17687610572177c9e8837f03720f7c0be42758c9e54fa125ce9326dd06960d292891482090604280f902f203248c24239a83a0e0a0d2c1a725a20e04237909f05320a840d28238847b100421b41f3885610a40f942398e062dc415a85850bca46043b794ef168d034e22c8621257634dc0ae84e522a6034a119c2d11f15050e0a381431d5108c67e38238843f0cd435342119f8e084414390bf0ece412c4d090fb12cd08462f2828682b3144c02a84fa8017056400541fb879a4a420e4c81b268902ae6a680ab05d506ce2c891c5074e00c20c6c18d0d5a01f20c6c6ad031a0d0a0d7c24b193209d20d1c299013d06360c688ce818b031448f418d8c9e074c0c6820b0346031436a41a3a2e6219c488418d82a223720c2c1850662233a0c2c25125a20d0a0bfc0e91ec610cc23b41218a2601f2080cfcd03f650f46df40f1868a07743b040ed801a06ba064c00d2429025605f83f680af0aec15c83d7070e106a029c057186100b6a3e8eb6801b193c304800d080e00b41bb8195005a0dfc06485d5245e461c64f9417047900b60ca80c90baa48bc006891300a6181c01680951e360cfc51840958baa461c8c2402d832a032401684bf06f2181c304832701da169c1b9837505260a3c8bc908f0c220252076c195019200b48c283730c224d3a064c60921f9014e0068607048100b60068607048200b4303800d16e100b600685e50baa48bc303802d0eba196c48994d7146100b600685e50baa48bc01681950c0e18242fc89e70c260c245858a3124060d1406d89131a3a0f4a016c00d0c12101a006c0f1001a0324381802d06f204840bf819501da0d14080889d00a609c20bfc00d0c0e22f4078800d01921c0c016860702fe0d14000897282ff181c80d833f05690486006860702e625cc00680f102e600b430380ed117a04060d683771efd03c6262837881db17548c38609205643f47918199033a3dfc64f8e52819317549174053916e09b482f402d8c12001a006c05306f2181c30485d30b8a003487e82e9005a05d4205830709ea4d6c8d98ff906ee35fc0849357218e2c22016d45b005a4d9c17f902c805b05a41018075223a0efc1f8400d805a0d1402983790c0e1824193837706e600342d38375052602fc064829522f1032687e80f100ba0c2c4ae400d80a600b430490fd06ee0d141bc860706ea03240308101098a03b4003800c81db131417180c300d60a5484980ed1d81040608081211a1903b643b84c5030a35f2064d0fd040a081c03a911d005e0efc04a92bd00b6006c17c84c50b563c72016c0530baa48bc07683790c0e18248c3832921fa06cc01680c906fe0df4a0b8c9f034a08f40bf88768193032409481011e2204861b28896819321dc2628121034a03243a69091238e0eea078c05b266204040c6402d80a6175491780f10dfe4d6c01681a3086d03c6194823326b6103c0188f950422029e0f48796805b17548c38053230a0ca4119860921fa4d6c91780ed06f2181c01686ff0346029c0fb80f104620f040e4910310ee0b441d240f1873e121c6528cdd06fa03c423b41c9a3ba0f04881810106ae0cfc49b41a3a2e63232029c5d5245e03b41bc86070c1217e40b981c900020d148d9935b01ee05ac11981a3049206f420d83a1078201bc1e391c700a5068e2ea85f90c0e0de4076922f02e6072400091b30af60d1407b92031a3a18242e9821f06fa068c18a8d7f04323e1210fc609194a4d940b441c9807e40b40e491870652225c0d98fc507560bdc70c41c986560d1445282af0bda18ac4e0890c8347454c14840ed8c0e09441bc86070c12174c2ea922f043e000490183452366347407b85710af6007c0e4842903460df468680ed1df5072630f8007003e10a4262902b1efe406c7e182ad207e09e40c482190392356210fc21f06f104060d68100843f181c30485c5043e04a40d68007098a3c8c05c8f7e86f3181c3048c5686cf0d9c534436f8a5e001c03e436d89ee140c28984fb0382055211ec36d20223f6411e8dcc86db0d841b68f0b047a3bda1b6c19d1c5e38fc11ec23d0e050d866c0819d1ab108060be83e101f208021aec249268e06f21abc06308f104e631081390765005e00b83f484bb005c12e4355802e113a0bfc01702fd0d4e00b958c86a3005c201434b802e0f9a1a4c01708ad013600b804c8687005c3d24119802e046202bc01700ad0cf600b95988323005c0c8432f802e369a18fc0170f05004600b8010816f005c05b4317802e16da169c01705a50c0e00b840c85fb005c57242fb802e409211fc017047d0b3e00b8c7c858f005c4c142c5802e340215ac01716f90ab600b8aa8852f005c5cd4287802e267a13ac017121d09c600b88be84d3005c4824251802e2482125c01711c1092600b850a8483005c63b4239802e2732117c017124908a600b8a5e844b005c5a44223802e2e0210fc0171391086e00b8aac83f3005c1ab41f7802e14420f9c01717a507c600b89d483cb005c2c941e1802e27120ebc0171239073600b8c42837f005c60141bd802e14320ddc0170bed06de15f8030836b0b3c3b141ab9e0a402c0ce8e38831b244c0c686a510ed063643b81990a2a3c8a0aac0170a1a143c267800281e7) (q (ReplayFast.packedGroup 6 0x3eca032c063203a03649f6943d1d6629049e14047901a29fa013cf651c7e066c80840238c12192c2b8856125a2193c30f8023004e011c0fe8399215e0194a9f90ad06520c046bf40658c3e182432585610ae2011c22884b701fe52f48b98ccf0cfa522c18680fd0701011e22880d109a60e0413280fd272d009e011807f0c12486c32585a70ade15c4968864f0c3e011c8fb8065004e4d6c8568329040e4ffc2e6838101f60304630815d00b205a44b940278c9e011c0579575161a019408480230c12009c03f92d100ee060c9d280ff1fe501de3278047015e55d458680650212008c5de91f70c12009c03f864b0b4e15bc30f8c6109ca454c1e683b3290e4ffc04c81bb018a0522032c0470c9e008c304921b004e192c2d3856f25a20924032807718c206a427280d304c20004010838080ef0f8ca0d8ff280cb193c0118249008e4fb48fb92d10c12486c325857102e642b40ba913b27fe270c02cc2871621011e32780230c122c34013864b0ae24b4425b94e101fe0e640318d7f27a207dc12481110142011c0b990ad232601741648b10808f01fc304864b0b4e187c82a8c61008e0ecc74a8076808f00040c28098804f177c22e845923a652f2011c6090c964b443278d7100ca0aa4023802700b22c340118459010609245cb901e8107182432585a71ae2008c2ef91d308b20aa4a7c84a7035205f2011d2d10c12192c6b88065008e00a40138059055215bc2b0864f00463ad425e815d04ce07ec32793d103ee1d8c04140238c9e2c34304864b25a25384011908d215e10640fb4059854e182430f80d103d6005405e82dd0ff1011e304864b1ae20a9c03285a70ae24b44327861f00b203bc0238451096e03fc0bc935b1f59011e07792d10c3e193c304864b0b4e35c41bd8059055253e403281cb054e2c340dd810b01d600ec25b94e12552481c84690af23961af408880cb00c6016c02e84191e2a011c5e0825f0c223efa077c61f0c9e4b44304864b0b4e35c41bd8059054e01942b780d10376042c075803b039e030430481bb0c3e00ec9548163047103ae2ef845923a6060a068c4d309a2099a060c2e7054e0aa41338f2922a6112425e40599ae2019415482a718c2099c0608b0d0ade15840dd80c503f60344846932d2152474c02c40d1883242bc1ce932d01ee0162062d4fb086e03140fb8d7e818b129c8a983b31a91030622884d109660ed41d980010041016616785e5217e306c5e086b50849015e231838080a30dcc190947e807f2b5c1aa835305220d9a01cc5df210e0f741ba802100020ae401c84fd02e20fac02b824b01d500e61bd85df210e0dd4010800105720fac15d83dd06fe13d401f93d1023a11bc035837504f600e201fc375004200041758847048900e60108001007e177c2ea803908621f3c1bd84fd00520a849b082a3004200041bf8d6127a24a3c0d484b7050a1b04031805b00ba0d5403082f90312360201fc021000210c401f82a100a213f402c847729320bb202cc073023a5264179405180520a849b0802100020054124845507420b04a4c814b007500fe01480c1004200042368029032600e400a837f007e092431081a927a20bbc3a58315073a034201fc4fd0f9d00e60ab91cb056e11b4155402186fe0084327818d02e64d6c07b816b005200e402881bd049200fc0c9841b08aa0e84154922f0342092c2e685a308324774733936506b901460c6816b01ee4d6c010864f018a064c02880ef257a092c2ef805880a306349ad816b018a064c07b802900420034075838b074204f409088a502360144194810d0399046e035938d06f6048a075cb13281d03160418020807306340b580f726b600840b9864f03da0dfca71950919aa116c630837b0ade229408d824b018a35fc8a9826709ca512c01c8232818b06f4124803f0276099a041c64f05a24862011c37f1afe12cc077908c8043008406288ce804301f40b9802306fe03ac0a080f702d600e40aa845526b60dec04b828301060e1c85484b3096a52641768020810711540cf8270807300a49b0935b024a064c1d0813b0822105c9b78569012e07441944023828203dc014936101d6020c011812507421044295807c8047020c07580f708aa00a40b98039112e0a9415191870b9a3c6403e801709b6008a01cc91f04de05cc2cf8039048e020c0b98181097e0dfc0d78bdd21b2402423741af8bca459c480418184d206bc117408381d605cc0b5935b02820dec1bf8083086206048629499041d09c61c6848d027a046a107c20f260a0772107c8a5023605220c0c37f028205cc0418247086203ac07b802902d64d6c8c381570b9a22941d480390692482448f4083807e020a0a0c18d01d601f40a0801705420dec9ad80f702e648bc8e58c85005211542e685d5220e0744390838f097205a446088b5116e3264457413b88a20ed41ed40eb86f6005c075818d02d605cc1078181031a4d6c09d8c8502d206e2107c18d02423294452935b0542512c0a44181831a04840c041b9916622d413888b70bea23020c0c071031a3294452935b03d60522090c16b274604740ab91cb218903ae1bf81211226015407593d1035251349d180f924e642b40c040eb8242244c04b805506fe0a0c8a481b907b2112c01c813118a203aa0dcc20f1a9a05244524123837222940918148839b) (ReplayFast.packedGroup 6 0x962057c0ad08620ddc1838328815b015432780af014a02b40589185010a10c4a31834c81634a240c6922701f210c43b140ad815e029494480bf22f201bc06580ad0161032e8b9908709f2417420840ad814a10c405780bf05064a240568621064603cc79e40b1865605441a4832f0262238c2cc9412815f029405d843107ee02b687e80a582b205cc0c640998eca00d2040c36b06d208a2029c64f013202045868053001a0c5c39181bf015a089204cc081014a02bc61882430be60262057c0a50dee30c2052c081041602940568b3f04da1d3a052c74f0ece44143c78bfa8133193c586408180a64b44a71864f161a020404c85e520e204fc5424099980202b45a34081a5a2003409b4053801a014c61880ad168230c42f3864f17e2476458640778022008a039c01100ed01a62ea930522160bca032c343014617ec10b404385421d9201dc043239600ec00080bb001a01941bf9185002e1bba021c0130022472c01d800103be010c03f806900060ba402c922e80d34d5c2188340807748bc15f85df00224d6c0348013007602940bd403b80d2003403288690022404491782bf0176472c452808501ba00ec0cb81271fed01a600680112396089c0578141245e0c340b7838100861c6c3ab405182a20bd45ee403b8176464401ac027032d00c60ca893d157e0d945254011869e0042013c80f128d00760068007003a009ca7186090c9e093430f800903da005401a8281061e1f3c0858031010a4b4432580231ea61584253803b00a201a43b1801f090210a420b80e680d3002468e88cf112e1c0c0108067066a0942028c00d0012001c304824d0c3e054c3b1912b205900d6003860927a5009e304877708b21024004401d800e003400e806900110076006817c80230d1c004c01d06ee00741bf8027023200440048c9f28060c92008c01d01960b840be93f701fe0f8c22c83df2a2a10c408f4009804e06340088027023208dc00e837f179e032c05d8009006a3ae47228f111fb203340588080806b00240138119046e063400e837d06fe2f3c06580511dee3c046fe8e65029a09dc06680352705014605d819d028637cc71a818b059203d417c8e5506c20c4421895b301ca438c36781651c8e19ec0898e52804f007406580bb2426009c022d0111e16067471f4027863a007602280cb031a02ec013811900e6193c16381ad003a0a843b2831f0636004200ec18d019602ec022802700e6193c16381ad25a2046401183812122056c7a68099063e014433c801d0316083200ec0bb04e6007494481ee813301cc065818d008a009c08c843b109101ce065818d008a009c08c817d01a60e048488073002e13d40b685670ade327404c40d3819606340228027067a046405d82a10eca00444b7831e804f02ec0139227251203e452040d18176094c1f1927d01c2061c681408f84f6415a039c17d1a12172c2e984f103690116047818d008a01cc03e824d038e0dcc308807a811f06340228073011b10c4191404188fe0dd40204073819603e40bc808d2746489c849806b00e64d5c390817d031a02ec8e7917308820e9404780d105f9023e0d6894700b5011606581f904b64a241f18253011e08dc05d8373269e02ec10680e111a20b2c4a3819b008a37f2068c5e501a2035c16380cb01764b44315876720f247c45b840d181ae54fc06880cb17622b2c5d485ed161a45cc5c59169089a1db436580d281af032c0c680d70bda0364158849f2341036605d8bbf24be48cc59340d781762b2c3a88b0e81a702ec5348b2706be0882068c0cb244100ae7a987cf020e00aa065c001031902de94280b681930a6c1998a68817702ec32780df03c102ee7e3807c81273e1c127922a81070cb4041834526b646cc04582b70ae205aca4185491545020e44b84fb0a26004e03e800d801a193c04180c90026225c32592d1153a0ab4a1385e5217e1dc432e8429225a2532041c0c901260d14041409380260cb2041d35b00260034311832d01e20adc8e5808302c207a202cc2bd036d015e2b78561213242bc3d692cb290d004e02b82990c7a0dd41bd8093002602ec11840138c9e015c1ba837f06f6024c076826f0eca004c0ba935b038a05dc018845f04964b44006864b0ae20ca408685cd0ac2009c06880cb02be4aec02c40d1961a45cc985823e8197016c1b28b768027015c1ba837b012603b400686ff019648bc086801300fe4ab2065c05706ea09bc076935b06fe4314a1e9093190a52c4520891a8127008400080830242329202bc05701964a1404940cb86ee077a062c05b04ee035c70a401d803a06640cd82731be9015e049829b0e0600343258561068e015a049c0c5032a193c137809322060ddc8f4837d01da4d6c0ef924f2b8607fc0f38bcf1fc2019c629823f114a10a41694093812603140ca826f230a49f2049c0c504de0c740ca91850125031606280cb0177193c4df85810bca42f405d8210819703b432781ed0b02000416692f70ede1c4c1e892d111d9031631e823101da00040eb40c1842608d205ec173036102be1a380dc8143175c0a7409980020972041c00d03b901de012802280cb0d1c21f4047a02e09d421486090c96169c3278065008e54fa032d185004e0842023d2d10c12192c2d38023032a3cbc1bd846f0cb20ec444a804700ca402c71c8a1f072e)))) (q (q (ReplayFast.packedGroup 6 0x65490a8609000e181c2e985d50b4e09bc021801d00420b5430f863d00120dcc1ba8051010e1bec17880f905123d4c0488053005e0f0c11e82550036035402e8049009e00dc0198d9a809f4e0c308804e80a7080c66284fd03c9014616a825504de0024161828f0456014402d805d1df60dc46c4831080a302140048725086e4af41fd841303d2031a002c07d242a182400386070baa010c00e802105aa00241618081017605f41709227048206b40148cdd000a1fbc7a680650e4a3644028837300f60bc437d80610e060a749b64051820a029a021c01d00fa008416a8085010200240088051017605f4a0d82e10482010c01481390842019430393670126458a028c011003e01cc9688429000e014489182a12a910146008821908de018c13183810e7607d2010c61f256a4fcc1dc83f901690076010801d256a4fcc2c8807d00220f5200ec051003a01f2028c021013e02046bf807d28fa01dc0d4827b27e9008604080990042014404f8d7f00fa0dd400b92d1035240b47f3843704f64af49fa93150c125424a95820500ae12cc0fe80a100a6033c534409981120142010c09f034e008421b8d7f0131008604f81a700420266586812d0d810086816802101360c8a028c09f0ec603e403e800d003a07b402880a30f960262051c051013e01f40f6801d0ec6000400a81a925a235fc04c936517d24a2c0fe4051813e01f40f6801d001a10dc9618daf00a20cdc3c9409f813e02ec03e800d064603e490392270069027e94480bb00fa00341f183f68133515c04c409b81f21f2c04cd2a104f635fa027cdd704763e6a022c34b009e0112046c05902f90226126807c8103551c03e4065832a0e94944922701f23fa2028c1f305f9011600c82c5067e0ccc14b4031a28e104a014c02922e600b45864029805200b6214801e805300343c982fd03da02ec00c876b066e1dcc8f84027802610c40ca8027005200d490392bb050600ec010802d003100a60ca9185004e10c40ca9203251200840328eb70031009e00c8059032a00841bb837d0076505c20e8201179d0086006807d001f009c014800f193e00641bf80bb00b200341bb837d03be0082014c00f0176016401380450506458c01a80ff006200a2022c045001e02ec01a80272309011600792ba805301440bd400f801e005e1a28080801f009c04180170a264d6c07b816b0032000427d91cb001e000c6468001002a144c27d84cf06da0e3c25a4003805200640008d1d002a070432c9449026a0a0c001947d0ec604741d482d90c91005e2898045002e006400083f309f5005e05d8017004e0df48c29193006901161b98017802e00c61a280270032000405d805906ee10c4018803505be1c84191403180320004171808c802f0164013800d0076005c0e181c10186006405d802184020084194929b01fe011438183390061008605d803b00b20afc18e80210136022200bc03b004e00341c080a301520adc00b809f0131005e0008016815300ec01390c50a26003419480a90c164fd404c84fb002d026604c80ba815315c42a140a3804e0e049ad8c84813f464c3cf9056811b023400c409b84d60062013c09b004e0dfc04b80bb22f600d204dc00d013601f2028c07f010a014204dc02706ea025c90382a106fe10c477c8018804f009c009408d8646019604d9092804f10c404f801100b2028c04b8065011a027c00880590146025c0328019004e481c19140a386ee027e04b80bb230e0afc04f8059086205ec03f808500a20c74404409fa6b6025c901822d013e025c116935b23d2484c411409f8702027c3a69178811b02140bd80f9011a006204fc0ad0701026e0359178812f480c040c00100310196901801900024ad416f8027a406000401380ba80a3065400c8035240e2902010c08104360d9411140198d5a008400b80bb015e00640c69203112e180c91887790cb61d3c0eb4021802e02bc00c818d240621a41a280db0176241c460812900fa10c47874017923e00640c680af068a03dc85680212406225c0b981d7002e01f40e08381256e0c5402881d50b2e006445b81b9116a2eec45783a124a900660eb8581015e019403e843100aa247c2cb80a9119e009404b82830bf6108c00c88cb0136470ca09840501460cac0d18278803301f404b8065123e02bc2fd80a9119e165c21881d70b02006486683050ef200440a0865b0136027c97980a28153019403e80af056e009404b828324060d14007889700424d6c85680f70ba60e04a41857b1d2611dc07180a880cb02bc03e8065119e00ec901834510d202c41f989228163225c02a80bb03ae17ec918877d0ef61acc35b87130e1a02c423888888163225c2cd851303ae16040579021053616b413f85e503921d04100406580fa025c0578055002e02ec0eb8319123e165c1b180190162225c00a8065060a026c228848f17d2045c00882a1036502c60578319123e0d8c91e877d0d6e075c2cb801900fa025c02a80170b02189c10e832b00ca0c140e9809b04fa027a057c00900760024006891f0b2e02bc0eb82fb282502be0eb88a50676002401d870280a30f6402840ad8182208a044c0bb008a491c02cc08902ee05d421880af28c60162044c055015a144c004818d01120b841b780b128ae02b4218837d06ee0bbc2ef82bb07bd02c6004801509ee) (ReplayFast.packedGroup 5 0x402c817d000e0014218803b001e505475b40018012001421881910016069c24b8001058602940ca80070f9e003467d8eb702660a2c2d8400d810a4ad4008842102fe11dc26a828280170014052800d001201fc005400d800a10c43b18017000a029421882810f9e33ac3b18191000206541ba8eb700220dcc4538a0d04ee34d42d88079011602cc33986770da21afc14f800d051a208c3d5807504120ef423a82f10a5642a2006c00105860014218864f016e29a42f2821f056604bc1884007800a10c4003853101d20c8a003c00503860014218800700821d8a003c06f00da01ac93c80e5000a01fc00380a50012002e3e782811a6900260028431002e003c0b6400780d6415c037806d24f2039400280bb08620fda002c00506ee01f40068009002a00140098007004a440c05c95c1003602ea003c00500260dfc1be807d001a002416180810c7a001c005801d003e13147f68f07201a3f4417c814706221b3490986ab1c7609dc1b8401f800a01f4009837d001a0024005801d06fe0b0c90992d1003e008495e9339078a08140338a5480433fc4805828b1e09007600681952206570400dd21302fa00a40d5401380fa450c19b807d001a45d2002c0130012005400e807d000a007c010801b2872008c968843704f64af42008f85040a013430485df00620454259809d01121b4c01640319f0a01cc968943922e600e49508aa308e64a1401e402d84ae214c0678aa2804702ec00f807d000a008400d808f0069008600492150c12008405d90fd0069008690a86070c1217540d48f8526ca01c418a82ef06ea4c5200fc07d005a020200dc00500fa0204004801d003e008402e802306ea4b4402d801b018a00c452e82f71f82432c102804d020500c603e92d101760e8c52e4023804602ec0d68f7a8047018c02e800903524b441c0805b1a3a008c9b280ab0c8d008e039943d06960bdc4f081891b41008600f8009003a4fb4044864701560e0200fc00500fa0204004801d06260dcc18a837b003e4fb400381670c8e0134023807f01a2177c15d92af0061007e02d801b00c603140648a69066e08a40f8835b00463e1405d400580fa020400e82d50042010c00282190066007c968846f29f610a43aa804b07020d6402d801b1df61c0c14d8a5c80670b5405d817d00520192002c043003a01f401082d50c3e020400492150baa181c00f8005006600dc1778381034a03e40228289086e10040954037803a01f40108043242a181c00f80050066169c004831306f60a3c11581e9028900ce04084290baa002414286fb07020bcc03480f90f9610dc0254005810201f4002801f0852)) (q (ReplayFast.packedGroup 3 0x3e400681db272212cc01787cf002e025c8e5800301050036228860b05ae11ac02f838080170014000839100120c7414184310e4200549e8919b00aa15c400591b30f9e4e42005c00100124f4400283910ae215b4390864f2366002c8549349021e384c63f400b800200243908571236600142188391002a4f448cd831d05060ffc21a845103c616542b684230c9e12c410a82e503b24adc9ac82991d0200fc08085ad0e920c0a004c00d000a00240008391050610c4005400d800a00240008391050612d41e3805501f210c41d7811d18c2025c015400b812a02ea000c005000200260e080078176009c0464001800a) (q (ReplayFast.packedGroup 2 0x69c02a80030c461f3c9c885d90af2188c002828308621144327843503c600341ba80110526342c381829b1135003623692b68007002c00280010722002418e828308621c8400a93d12336481c02a80f900062fa41fe80bd031d000e00280010722002418e828308621c8400a93d123360f2c228920700aa) (ReplayFast.packedGroup 1 0x640028513000213ec003400180160014000839100120c7414193d108621c8400a919b240e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31471 : (runProg 6 (evenMask 217) (s31471,get4 s31471 0) p31471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h111 h114 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4327 u91 91) u103 103),(R (R Z7720 u47 47) u111 111),(R u1 Z4 1)⟩,⟨Z966,Z5107,Z966,Z966⟩,⟨Z1964,(R (R Z5712 u51 51) u103 103),Z1964,Z1964⟩,⟨(R u57 Z3011 57),Z6933,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4753 u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R Z5267 u103 103),Z1156,Z1156⟩,⟨Z2177,(R (R Z5862 u50 50) u114 114),Z2177,Z2177⟩,⟨Z3418,Z7083,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4870 u50 50) u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5391 u50 50) u114 114),Z1363,Z1363⟩,⟨Z2382,Z6450,Z2382,Z2382⟩,⟨Z3671,(R (R Z7245 u47 47) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),Z4971,(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5508 u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z6761 u47 47) u111 111),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3886,(R (R (R Z7483 u46 46) u47 47) u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4528 u103 103),(R (R Z7778 u46 46) u95 95),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),Z5157,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2001 u47 47),(R (R Z5746 u51 51) u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6964,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z270,(R Z4791 u78 78),Z270,Z270⟩,⟨(R u96 Z1210 96),Z5297,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2213,Z6078,Z2213,Z2213⟩,⟨Z3488,Z7120,Z3488,Z3488⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4896 u51 51) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1472 u13 13),(R Z5421 u91 91),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u128 Z2492 128),(R (R Z6558 u47 47) u111 111),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3729,(R (R Z7280 u47 47) u111 111),Z3729,Z3729⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),(R Z5011 u103 103),(R (R Z731 u13 13) u47 47),(R (R Z731 u13 13) u47 47)⟩,⟨Z1743,Z5544,Z1743,Z1743⟩,⟨(R u53 Z2822 53),Z6812,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4043 u78 78),(R (R (R Z7561 u46 46) u47 47) u111 111),(R Z4043 u78 78),(R Z4043 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4616,(R (R (R Z7837 u46 46) u47 47) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1099,(R Z5193 u91 91),Z1099,Z1099⟩,⟨(R Z2082 u120 120),(R (R Z5778 u50 50) u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3233 u64 64),(R Z7003 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4812 u78 78) u91 91),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1282 u91 91),Z5328,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z6174,Z2243,Z2243⟩,⟨Z3563,(R (R Z7164 u47 47) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z546,Z4923,Z546,Z546⟩,⟨(R Z1521 u32 32),(R (R Z5456 u91 91) u103 103),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2660 u116 116),(R (R Z6678 u47 47) u111 111),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,Z7423,Z3806,Z3806⟩⟩,⟨⟨(R u96 Z794 96),Z5041,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1816 u103 103),(R (R (R Z5572 u50 50) u51 51) u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 Z2928 57),Z6842,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4104 u51 51),(R (R Z7620 u47 47) u111 111),(R Z4104 u51 51),(R Z4104 u51 51)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4691 u50 50) u114 114),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,(R Z5221 u91 91),Z1122,Z1122⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z366 68),(R Z4847 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5364 u103 103),Z1326,Z1326⟩,⟨(R Z2292 u124 124),Z6322,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3596,Z7216,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z586 68),Z4951,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1568,(R Z5479 u91 91),Z1568,Z1568⟩,⟨(R u117 Z2737 117),Z6735,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3861,Z7448,Z3861,Z3861⟩⟩,⟨⟨Z891,Z5078,Z891,Z891⟩,⟨(R u117 Z1914 117),Z5678,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2945 121),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z4198,(R (R Z7675 u47 47) u111 111),Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4362 u91 91),(R Z7733 u95 95),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z5114,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R (R (R Z5719 u50 50) u103 103) u114 114),Z1968,Z1968⟩,⟨(R u121 Z3037 121),(R Z6937 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4760 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1167,Z5276,Z1167,Z1167⟩,⟨Z2182,Z5974,Z2182,Z2182⟩,⟨Z3427,Z7089,Z3427,Z3427⟩⟩,⟨⟨Z440,(R Z4876 u78 78),Z440,Z440⟩,⟨Z1394,(R (R Z5397 u50 50) u114 114),Z1394,Z1394⟩,⟨(R Z2396 u78 78),(R Z6478 u46 46),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3684,(R Z7253 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z666,(R Z4991 u103 103),Z666,Z666⟩,⟨(R u65 Z1692 65),Z5525,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2762 53),Z6782,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R Z3982 u78 78),(R (R Z7509 u47 47) u111 111),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4548 u103 103),(R (R Z7787 u46 46) u95 95),(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z5166 u50 50) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u56 Z2038 56),(R Z5756 u51 51),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3180 u64 64),Z6972,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4797 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1222 96),(R Z5305 u51 51),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2223,(R (R Z6090 u47 47) u111 111),Z2223,Z2223⟩,⟨Z3496,(R (R Z7125 u47 47) u111 111),Z3496,Z3496⟩⟩,⟨⟨Z512,Z4905,Z512,Z512⟩,⟨(R Z1495 u95 95),(R (R (R Z5425 u50 50) u91 91) u114 114),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u128 Z2496 128),(R (R Z6618 u47 47) u111 111),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3738,Z7400,Z3738,Z3738⟩⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R Z5015 u50 50) u114 114),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨(R Z1762 u114 114),Z5552,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6820 u95 95),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z4048 u78 78),(R (R Z7575 u47 47) u111 111),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4650 u50 50) u114 114),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1107,Z5206,Z1107,Z1107⟩,⟨(R u57 Z2097 57),(R (R Z5790 u50 50) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u128 Z3242 128),Z7017,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4817 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1300,Z5332,Z1300,Z1300⟩,⟨(R u60 Z2258 60),Z6206,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3572,Z7190,Z3572,Z3572⟩⟩,⟨⟨(R u4 Z555 4),Z4928,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R (R Z5462 u91 91) u103 103),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2665,Z6716,Z2665,Z2665⟩,⟨Z3827,Z7429,Z3827,Z3827⟩⟩,⟨⟨(R u1 Z814 1),(R Z5049 u51 51),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z5653 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2932 121),(R Z6850 u95 95),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4120,Z7637,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4736 u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R (R Z5229 u50 50) u114 114),Z1126,Z1126⟩,⟨Z2151,(R (R Z5827 u50 50) u114 114),Z2151,Z2151⟩,⟨Z3357,Z7069,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4852 u78 78) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R (R Z5368 u51 51) u103 103),Z1331,Z1331⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6333 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3609,Z7222,Z3609,Z3609⟩⟩,⟨⟨Z595,(R Z4956 u91 91),Z595,Z595⟩,⟨Z1572,(R (R Z5483 u51 51) u91 91),Z1572,Z1572⟩,⟨(R u117 Z2741 117),(R Z6739 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3874,(R Z7455 u95 95),Z3874,Z3874⟩⟩,⟨⟨(R Z913 u114 114),Z5087,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1937,(R (R Z5687 u50 50) u114 114),Z1937,Z1937⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6890,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z4258,(R Z7688 u95 95),Z4258,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4390,(R (R (R Z7738 u47 47) u95 95) u111 111),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z5139 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1972,(R Z5730 u103 103),Z1972,Z1972⟩,⟨(R u60 (R u52 Z3072 52) 60),Z6941,(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨Z237,(R Z4767 u78 78),Z237,Z237⟩,⟨Z1178,Z5284,Z1178,Z1178⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨Z3460,Z7107,Z3460,Z3460⟩⟩,⟨⟨Z462,(R Z4882 u78 78),Z462,Z462⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5403 u50 50) u51 51) u114 114),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R Z2400 u78 78),Z6494,(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨Z3708,(R (R (R Z7262 u47 47) u95 95) u111 111),Z3708,Z3708⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R Z4997 u51 51),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨Z1706,(R Z5532 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2789 117),Z6787,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z3990 u78 78) u91 91),Z7525,(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4568 u50 50) u114 114),(R Z7804 u46 46),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z5173 u51 51),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2052 u36 36),(R (R Z5762 u50 50) u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u128 Z3196 128),Z6985,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z301,(R (R (R Z4802 u78 78) u91 91) u103 103),Z301,Z301⟩,⟨(R u57 Z1242 57),(R (R Z5316 u91 91) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨Z3505,(R Z7133 u46 46),Z3505,Z3505⟩⟩,⟨⟨Z518,Z4912,Z518,Z518⟩,⟨Z1507,(R Z5445 u91 91),Z1507,Z1507⟩,⟨(R u128 Z2500 128),Z6653,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3758,(R Z7407 u46 46),Z3758,Z3758⟩⟩,⟨⟨Z771,Z5021,Z771,Z771⟩,⟨(R Z1787 u36 36),Z5559,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2916 57),(R (R Z6826 u47 47) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4056,(R Z7588 u95 95),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4673 u50 50) u51 51) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,(R (R Z5211 u91 91) u103 103),Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z5797 u51 51),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R (R Z7024 u47 47) u111 111),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4824 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1311,(R Z5352 u103 103),Z1311,Z1311⟩,⟨Z2270,(R (R Z6224 u47 47) u111 111),Z2270,Z2270⟩,⟨Z3583,Z7195,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z563 4),(R Z4937 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1539 96),(R Z5466 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2725 53),(R Z6722 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3833,(R Z7435 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),Z5059,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1865 u116 116),(R (R Z5658 u51 51) u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2936 121),Z6858,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z4144,Z7647,Z4144,Z4144⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4742 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1132,Z5250,Z1132,Z1132⟩,⟨Z2163,(R (R (R Z5838 u50 50) u51 51) u114 114),Z2163,Z2163⟩,⟨Z3382,(R Z7073 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z384,(R (R Z4858 u78 78) u103 103),Z384,Z384⟩,⟨Z1338,Z5375,Z1338,Z1338⟩,⟨(R u77 Z2328 77),Z6358,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3633,Z7228,Z3633,Z3633⟩⟩,⟨⟨(R u77 Z640 77),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R Z1578 u32 32),(R (R Z5489 u51 51) u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u117 Z2745 117),(R Z6744 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3878,Z7462,Z3878,Z3878⟩⟩,⟨⟨Z917,(R Z5093 u91 91),Z917,Z917⟩,⟨(R Z1950 u46 46),(R (R Z5696 u50 50) u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2978 121),(R Z6897 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z4288,(R (R Z7694 u47 47) u111 111),Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4480,(R Z7759 u46 46),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R Z5146 u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R Z5737 u103 103),Z1976,Z1976⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6956 u47 47) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z250,(R (R Z4779 u51 51) u78 78),Z250,Z250⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨Z2193,Z6042,Z2193,Z2193⟩,⟨Z3470,Z7113,Z3470,Z3470⟩⟩,⟨⟨Z482,(R Z4888 u78 78),Z482,Z482⟩,⟨Z1447,(R Z5411 u51 51),Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6518 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3716,(R Z7274 u46 46),Z3716,Z3716⟩⟩,⟨⟨Z711,(R Z5003 u103 103),Z711,Z711⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R (R Z5536 u50 50) u103 103) u114 114),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6798,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R (R (R Z4027 u50 50) u78 78) u114 114),(R (R (R Z7536 u47 47) u95 95) u111 111),(R (R (R Z4027 u50 50) u78 78) u114 114),(R (R (R Z4027 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4598 u50 50) u114 114),(R (R Z7824 u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z5181 u50 50) u114 114),Z1087,Z1087⟩,⟨(R Z2078 u103 103),(R (R Z5768 u50 50) u114 114),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z3200 128),Z6995,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z310,(R (R Z4806 u78 78) u91 91),Z310,Z310⟩,⟨(R u121 Z1270 121),(R (R (R Z5321 u50 50) u91 91) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z6146,Z2239,Z2239⟩,⟨Z3545,(R (R (R Z7142 u47 47) u95 95) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R Z540 u91 91),Z4919,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1517,(R Z5452 u91 91),Z1517,Z1517⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6662 u47 47) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3762,Z7413,Z3762,Z3762⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5030 u50 50) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1805,(R (R Z5566 u50 50) u114 114),Z1805,Z1805⟩,⟨(R u57 Z2921 57),Z6834,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4089,(R Z7599 u95 95),Z4089,Z4089⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),(R (R Z4687 u50 50) u114 114),(R (R (R u4 Z158 4) u20 20) u36 36),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨Z1118,(R Z5215 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2121 121),(R (R Z5805 u50 50) u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z7041,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z352 4),(R Z4841 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1319,(R Z5358 u51 51),Z1319,Z1319⟩,⟨Z2279,Z6306,Z2279,Z2279⟩,⟨Z3591,(R (R Z7199 u47 47) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z577 68),Z4942,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1564,(R Z5472 u91 91),Z1564,Z1564⟩,⟨(R u53 Z2731 53),(R (R Z6728 u47 47) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3854,(R Z7440 u46 46),Z3854,Z3854⟩⟩,⟨⟨Z864,(R Z5073 u91 91),Z864,Z864⟩,⟨(R u53 Z1885 53),Z5670,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2941 121),(R Z6870 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4166 u50 50) u114 114),(R (R (R Z7657 u47 47) u95 95) u111 111),(R (R Z4166 u50 50) u114 114),(R (R Z4166 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4746 u51 51) u78 78),Z175,Z175⟩,⟨Z1146,(R Z5259 u103 103),Z1146,Z1146⟩,⟨Z2173,(R Z5846 u51 51),Z2173,Z2173⟩,⟨Z3412,Z7077,Z3412,Z3412⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z4863 u51 51) u78 78),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1347,(R (R Z5384 u50 50) u114 114),Z1347,Z1347⟩,⟨Z2376,(R (R Z6390 u47 47) u111 111),Z2376,Z2376⟩,⟨Z3641,Z7238,Z3641,Z3641⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),Z4967,(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R u96 Z1649 96),(R (R (R Z5497 u50 50) u91 91) u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u117 Z2750 117),Z6754,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3882,(R Z7475 u46 46),Z3882,Z3882⟩⟩,⟨⟨Z947,(R Z5101 u91 91),Z947,Z947⟩,⟨Z1959,Z5707,Z1959,Z1959⟩,⟨Z2999,Z6911,Z2999,Z2999⟩,⟨Z4310,(R Z7708 u46 46),Z4310,Z4310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4330 u91 91),(R Z7723 u46 46),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),Z5108,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,(R Z5715 u103 103),Z1965,Z1965⟩,⟨(R u57 Z3012 57),Z6934,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4754 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R (R Z5271 u50 50) u114 114),Z1158,Z1158⟩,⟨Z2178,(R Z5868 u51 51),Z2178,Z2178⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4871 u51 51) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1364,(R Z5392 u51 51),Z1364,Z1364⟩,⟨Z2385,Z6454,Z2385,Z2385⟩,⟨Z3672,(R Z7248 u95 95),Z3672,Z3672⟩⟩,⟨⟨(R u77 Z651 77),Z4972,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1659,(R Z5521 u103 103),Z1659,Z1659⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6779,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨(R Z3974 u78 78),Z7501,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4530 u50 50) u103 103) u114 114),(R (R (R Z7779 u47 47) u95 95) u111 111),(R u65 Z27 65)⟩,⟨(R u117 Z1053 117),(R (R Z5159 u50 50) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,(R Z5752 u103 103),Z2030,Z2030⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6966,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4792 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1213 96),(R (R (R Z5298 u50 50) u51 51) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3489,Z7122,Z3489,Z3489⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4897 u51 51) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1473 u13 13),(R Z5422 u91 91),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2493,(R Z6581 u95 95),Z2493,Z2493⟩,⟨Z3733,(R (R Z7284 u47 47) u111 111),Z3733,Z3733⟩⟩,⟨⟨(R u77 Z732 77),Z5012,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1749,(R (R Z5545 u50 50) u114 114),Z1749,Z1749⟩,⟨(R u117 Z2843 117),Z6813,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z4045 u78 78),Z7568,(R Z4045 u78 78),(R Z4045 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4620,(R (R (R Z7843 u46 46) u47 47) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z5194,Z1100,Z1100⟩,⟨(R u57 Z2086 57),(R Z5781 u51 51),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7005 u46 46) u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4814 u78 78),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1288,(R Z5329 u103 103),Z1288,Z1288⟩,⟨(R u60 Z2245 60),Z6182,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3564,(R (R (R Z7167 u46 46) u47 47) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z548 4),Z4925,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1526 u32 32),(R (R Z5457 u91 91) u103 103),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2661 u116 116),(R (R Z6679 u47 47) u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3809,Z7424,Z3809,Z3809⟩⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5042 u50 50) u51 51) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1817 u103 103),(R (R Z5575 u50 50) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2929 57),Z6843,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z4114,(R (R Z7624 u47 47) u111 111),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4692 u50 50) u114 114),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R Z5224 u103 103),Z1123,Z1123⟩,⟨Z2136,Z5822,Z2136,Z2136⟩,⟨Z3352,(R Z7049 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z367 68),(R Z4848 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z5365 u103 103),Z1328,Z1328⟩,⟨(R Z2293 u124 124),Z6326,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3601,Z7217,Z3601,Z3601⟩⟩,⟨⟨(R u68 Z587 68),(R Z4952 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1569,(R Z5480 u91 91),Z1569,Z1569⟩,⟨(R u117 Z2738 117),Z6736,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3866,(R Z7449 u46 46),Z3866,Z3866⟩⟩,⟨⟨Z895,Z5080,Z895,Z895⟩,⟨(R u117 Z1917 117),Z5679,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2946,Z6886,Z2946,Z2946⟩,⟨(R Z4212 u103 103),(R Z7678 u46 46),(R Z4212 u103 103),(R Z4212 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4378 u103 103),(R Z7735 u95 95),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R (R Z5132 u50 50) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R Z5723 u103 103),Z1969,Z1969⟩,⟨(R u121 Z3039 121),Z6938,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R Z4761 u78 78),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1174,Z5277,Z1174,Z1174⟩,⟨Z2183,Z5982,Z2183,Z2183⟩,⟨Z3428,(R Z7091 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z452,(R (R (R Z4877 u50 50) u78 78) u114 114),Z452,Z452⟩,⟨(R u60 Z1398 60),(R Z5398 u51 51),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2397 u78 78),(R Z6480 u46 46),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3686,(R (R Z7254 u47 47) u111 111),Z3686,Z3686⟩⟩,⟨⟨Z669,Z4993,Z669,Z669⟩,⟨(R u65 Z1694 65),(R (R Z5526 u50 50) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2763 53),Z6783,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3984 u78 78),Z7516,(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4551 u103 103),(R (R (R Z7788 u47 47) u95 95) u111 111),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5170,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2044 56),Z5759,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6976,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z281,(R Z4798 u78 78),Z281,Z281⟩,⟨(R Z1231 u120 120),(R Z5306 u51 51),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2224,Z6110,Z2224,Z2224⟩,⟨Z3498,(R Z7128 u95 95),Z3498,Z3498⟩⟩,⟨⟨Z514,(R Z4906 u91 91),Z514,Z514⟩,⟨Z1500,(R Z5429 u91 91),Z1500,Z1500⟩,⟨(R u128 Z2497 128),Z6634,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3739,Z7401,Z3739,Z3739⟩⟩,⟨⟨Z758,(R Z5016 u51 51),Z758,Z758⟩,⟨(R Z1763 u114 114),(R (R Z5553 u50 50) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6821,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,⟨Z4053,Z7578,Z4053,Z4053⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4652 u50 50) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z5207,Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z5794,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3263 u95 95) u111 111),(R Z7018 u46 46),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4818 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1302,Z5333,Z1302,Z1302⟩,⟨(R u60 Z2261 60),Z6214,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3575,Z7191,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z557 4),Z4929,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R (R Z5463 u91 91) u103 103),Z1533,Z1533⟩,⟨(R u53 Z2721 53),Z6718,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3829,(R Z7430 u46 46),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z840 65),(R Z5050 u51 51),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5654 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2933 121),(R (R Z6852 u46 46) u95 95),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z4122,(R (R Z7640 u47 47) u111 111),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4739 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,Z5233,Z1127,Z1127⟩,⟨(R Z2157 u46 46),(R Z5830 u51 51),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3359,Z7070,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4853 u50 50) u78 78) u103 103) u114 114),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,(R Z5371 u103 103),Z1335,Z1335⟩,⟨(R (R (R Z2318 u13 13) u46 46) u47 47),(R Z6334 u46 46),(R (R (R Z2318 u13 13) u46 46) u47 47),(R (R (R Z2318 u13 13) u46 46) u47 47)⟩,⟨Z3610,(R Z7223 u46 46),Z3610,Z3610⟩⟩,⟨⟨(R u77 Z637 77),(R Z4957 u91 91),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1573,(R Z5486 u91 91),Z1573,Z1573⟩,⟨(R u117 Z2742 117),Z6740,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3875,(R Z7456 u95 95),Z3875,Z3875⟩⟩,⟨⟨(R Z914 u114 114),(R Z5088 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1945 u46 46),Z5691,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2952 57),(R Z6892 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R Z4270 u103 103),Z7691,(R Z4270 u103 103),(R Z4270 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4398 u50 50) u114 114),Z7754,(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5140 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5731 u103 103),Z1973,Z1973⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6942 u46 46),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z243,(R (R Z4769 u78 78) u91 91),Z243,Z243⟩,⟨(R Z1179 u95 95),(R (R Z5286 u50 50) u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨Z3465,Z7108,Z3465,Z3465⟩⟩,⟨⟨Z464,(R (R (R Z4883 u50 50) u78 78) u114 114),Z464,Z464⟩,⟨(R u96 Z1431 96),(R (R Z5406 u50 50) u114 114),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2454,Z6506,Z2454,Z2454⟩,⟨Z3710,Z7266,Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),Z5000,(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1712,(R Z5533 u103 103),Z1712,Z1712⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6789 u46 46),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨(R Z4010 u78 78),(R Z7527 u46 46),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4582,(R (R Z7805 u47 47) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5176,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2067,(R Z5763 u51 51),Z2067,Z2067⟩,⟨(R u128 Z3197 128),Z6986,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z302,(R (R Z4803 u78 78) u91 91),Z302,Z302⟩,⟨(R u57 Z1248 57),(R Z5317 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u111 111),Z6129,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3531,(R (R Z7134 u47 47) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z523,Z4913,Z523,Z523⟩,⟨Z1508,(R Z5446 u91 91),Z1508,Z1508⟩,⟨(R Z2502 u111 111),Z6654,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3759,(R (R Z7408 u47 47) u111 111),Z3759,Z3759⟩⟩,⟨⟨Z773,(R (R Z5023 u50 50) u114 114),Z773,Z773⟩,⟨(R (R Z1789 u36 36) u51 51),(R (R Z5560 u50 50) u114 114),(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u57 Z2917 57),Z6829,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4080 u103 103),Z7591,(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4674 u50 50) u51 51) u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1115,(R Z5212 u91 91),Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z5800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R (R Z7028 u47 47) u111 111),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4825 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,Z5355,Z1313,Z1313⟩,⟨Z2272,Z6294,Z2272,Z2272⟩,⟨Z3585,Z7196,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z564 4),Z4938,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1541 96),(R (R (R Z5467 u50 50) u91 91) u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u53 Z2726 53),Z6725,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3835,Z7437,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z851 65),(R Z5068 u51 51),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5661 u103 103),Z1871,Z1871⟩,⟨(R u121 Z2937 121),(R (R Z6860 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4148 u103 103),(R (R Z7649 u47 47) u111 111),(R Z4148 u103 103),(R Z4148 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4743 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,Z5251,Z1134,Z1134⟩,⟨Z2164,(R (R Z5841 u50 50) u114 114),Z2164,Z2164⟩,⟨Z3385,Z7074,Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z4859 u78 78),Z387,Z387⟩,⟨Z1339,(R (R Z5376 u50 50) u114 114),Z1339,Z1339⟩,⟨(R u77 Z2330 77),Z6362,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3635,Z7232,Z3635,Z3635⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4961 u51 51) u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5492 u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u117 Z2747 117),(R (R Z6745 u47 47) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3879,Z7463,Z3879,Z3879⟩⟩,⟨⟨(R Z938 u20 20),(R Z5095 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1954,(R (R Z5697 u50 50) u114 114),Z1954,Z1954⟩,⟨(R u121 Z2979 121),(R (R Z6898 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R (R Z4290 u50 50) u114 114),(R Z7699 u95 95),(R (R Z4290 u50 50) u114 114),(R (R Z4290 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4490 u50 50) u114 114),(R (R Z7760 u47 47) u111 111),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z5147 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R (R (R (R Z5738 u50 50) u51 51) u103 103) u114 114),Z1984,Z1984⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6959,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z251,(R Z4782 u78 78),Z251,Z251⟩,⟨(R u56 Z1186 56),(R (R Z5292 u50 50) u114 114),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨Z3471,(R Z7114 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R (R Z4889 u50 50) u51 51) u78 78) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1469,Z5417,Z1469,Z1469⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6522 u47 47) u111 111),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3718,(R (R Z7275 u47 47) u111 111),Z3718,Z3718⟩⟩,⟨⟨Z713,(R (R (R Z5006 u50 50) u103 103) u114 114),Z713,Z713⟩,⟨(R (R Z1736 u36 36) u50 50),(R Z5540 u103 103),(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6800,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R (R (R Z4028 u50 50) u78 78) u114 114),Z7552,(R (R (R Z4028 u50 50) u78 78) u114 114),(R (R (R Z4028 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4600 u50 50) u114 114),(R (R (R Z7827 u46 46) u47 47) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z5182 u50 50) u114 114),Z1088,Z1088⟩,⟨(R (R Z2079 u103 103) u120 120),Z5773,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3209,Z6996,Z3209,Z3209⟩⟩,⟨⟨Z321,(R (R (R (R Z4807 u50 50) u78 78) u91 91) u114 114),Z321,Z321⟩,⟨(R u121 Z1271 121),(R (R Z5322 u51 51) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),Z6150,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3547,(R Z7159 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R Z543 u91 91),Z4920,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,(R Z5453 u91 91),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3763,(R Z7414 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R Z784 u32 32),Z5034,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1813 u103 103),(R Z5567 u51 51),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u57 Z2922 57),(R Z6835 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z4091,(R (R Z7601 u46 46) u95 95),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4688 u50 50) u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1119,(R (R (R Z5216 u50 50) u91 91) u114 114),Z1119,Z1119⟩,⟨(R u121 Z2123 121),(R (R Z5806 u50 50) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3331,Z7042,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z353 4),(R Z4842 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,Z5361,Z1320,Z1320⟩,⟨Z2281,Z6310,Z2281,Z2281⟩,⟨Z3593,Z7202,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z580 68),Z4944,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1565,(R Z5473 u91 91),Z1565,Z1565⟩,⟨(R u53 Z2732 53),Z6731,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3858,(R (R Z7441 u47 47) u111 111),Z3858,Z3858⟩⟩,⟨⟨(R Z885 u20 20),Z5074,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),Z5671,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),(R (R Z6871 u47 47) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4167 u50 50) u114 114),(R Z7663 u46 46),(R (R Z4167 u50 50) u114 114),(R (R Z4167 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4749 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R Z5261 u103 103),Z1151,Z1151⟩,⟨Z2174,Z5852,Z2174,Z2174⟩,⟨Z3413,(R Z7078 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z421 65),(R Z4866 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R Z5385 u51 51),Z1349,Z1349⟩,⟨Z2377,Z6422,Z2377,Z2377⟩,⟨Z3642,Z7242,Z3642,Z3642⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4968 u103 103),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5498 u50 50) u91 91) u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u117 Z2751 117),Z6758,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3883,(R (R Z7476 u47 47) u111 111),Z3883,Z3883⟩⟩,⟨⟨Z950,Z5103,Z950,Z950⟩,⟨Z1961,(R Z5708 u103 103),Z1961,Z1961⟩,⟨(R u60 (R u57 Z3000 57) 60),Z6912,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z4312,(R (R Z7709 u47 47) u111 111),Z4312,Z4312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4338 u91 91),(R (R Z7724 u47 47) u111 111),(R u1 Z8 1)⟩,⟨(R Z968 u91 91),(R (R Z5109 u50 50) u114 114),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1966,(R Z5716 u103 103),Z1966,Z1966⟩,⟨(R u57 Z3015 57),Z6935,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4757 u78 78) u103 103),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1161,(R Z5272 u51 51),Z1161,Z1161⟩,⟨Z2179,Z5958,Z2179,Z2179⟩,⟨Z3424,(R Z7086 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4874 u78 78),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1365,Z5395,Z1365,Z1365⟩,⟨Z2388,Z6470,Z2388,Z2388⟩,⟨Z3675,Z7251,Z3675,Z3675⟩⟩,⟨⟨Z663,Z4977,Z663,Z663⟩,⟨(R u1 Z1663 1),Z5523,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6780,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨(R Z3976 u78 78),Z7502,(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4532 u50 50) u103 103) u114 114),(R (R Z7783 u46 46) u95 95),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z5163,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,Z5753,Z2032,Z2032⟩,⟨Z3158,(R Z6967 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4793 u50 50) u78 78) u114 114),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1216 96),(R (R Z5301 u50 50) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2217,(R Z6086 u46 46),Z2217,Z2217⟩,⟨Z3491,Z7123,Z3491,Z3491⟩⟩,⟨⟨Z493,(R Z4903 u78 78),Z493,Z493⟩,⟨(R u77 Z1479 77),(R Z5423 u91 91),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u128 Z2494 128),(R Z6582 u95 95),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3735,(R (R (R Z7287 u46 46) u47 47) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u77 Z733 77),Z5013,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1760,Z5550,Z1760,Z1760⟩,⟨(R u117 Z2845 117),Z6818,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R Z4046 u78 78),Z7572,(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4626 u50 50) u114 114),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5198,Z1101,Z1101⟩,⟨(R u57 Z2089 57),(R Z5782 u51 51),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7006 u47 47) u95 95) u111 111),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4815 u78 78) u103 103),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1291,Z5330,Z1291,Z1291⟩,⟨(R u60 Z2248 60),Z6190,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3566,Z7188,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z551 4),(R Z4926 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1527 96),(R (R (R (R Z5458 u50 50) u91 91) u103 103) u114 114),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2662 u116 116),(R (R (R Z6690 u46 46) u47 47) u111 111),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3823,(R Z7425 u95 95),Z3823,Z3823⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5045 u50 50) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1848 68),(R (R Z5576 u50 50) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2930 121),(R Z6844 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z4116,(R (R (R Z7627 u46 46) u47 47) u111 111),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4730,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,Z5227,Z1124,Z1124⟩,⟨Z2140,(R (R (R Z5823 u50 50) u51 51) u114 114),Z2140,Z2140⟩,⟨Z3353,(R (R Z7050 u47 47) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4849 u78 78) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,(R Z5366 u103 103),Z1329,Z1329⟩,⟨(R Z2294 u124 124),Z6329,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3603,Z7219,Z3603,Z3603⟩⟩,⟨⟨(R u68 Z590 68),(R Z4954 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1570,(R Z5481 u91 91),Z1570,Z1570⟩,⟨(R u117 Z2739 117),Z6737,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3868,(R (R Z7450 u47 47) u111 111),Z3868,Z3868⟩⟩,⟨⟨Z901,Z5081,Z901,Z901⟩,⟨Z1924,Z5685,Z1924,Z1924⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6888,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z4214,(R (R Z7679 u47 47) u111 111),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4380 u103 103),(R Z7736 u95 95),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z5136,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,(R Z5724 u103 103),Z1970,Z1970⟩,⟨(R (R Z3050 u91 91) u124 124),Z6939,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),(R (R (R Z4762 u50 50) u78 78) u114 114),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R Z1176 u95 95),(R Z5280 u51 51),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2184,Z5985,Z2184,Z2184⟩,⟨Z3430,(R Z7098 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z459,(R (R Z4878 u51 51) u78 78),Z459,Z459⟩,⟨(R u60 Z1404 60),Z5401,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨(R Z2398 u78 78),(R (R Z6482 u47 47) u111 111),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3696,(R Z7259 u95 95),Z3696,Z3696⟩⟩,⟨⟨(R (R Z674 u13 13) u46 46),Z4994,(R (R Z674 u13 13) u46 46),(R (R Z674 u13 13) u46 46)⟩,⟨(R u65 Z1698 65),Z5530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2787 117),(R Z6784 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R Z3986 u78 78),(R Z7518 u46 46),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4556,(R (R (R (R Z7791 u46 46) u47 47) u95 95) u111 111),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),Z5171,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2046 56),Z5760,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6978 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4799 u78 78) u91 91),Z290,Z290⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨Z3501,Z7131,Z3501,Z3501⟩⟩,⟨⟨Z515,Z4907,Z515,Z515⟩,⟨Z1505,(R Z5430 u91 91),Z1505,Z1505⟩,⟨Z2498,(R Z6638 u46 46),Z2498,Z2498⟩,⟨Z3741,(R Z7402 u95 95),Z3741,Z3741⟩⟩,⟨⟨Z762,Z5019,Z762,Z762⟩,⟨(R Z1764 u114 114),Z5557,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6823,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨Z4054,Z7582,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4670,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1110,(R Z5208 u91 91),Z1110,Z1110⟩,⟨(R u57 Z2100 57),Z5795,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R (R Z7019 u47 47) u111 111),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4819 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5338,Z1305,Z1305⟩,⟨(R Z2264 u36 36),(R Z6218 u46 46),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3581,(R Z7193 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u4 Z560 4),(R Z4932 u51 51),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1535,(R Z5464 u91 91),Z1535,Z1535⟩,⟨(R u53 Z2722 53),Z6719,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3830,(R (R Z7431 u47 47) u111 111),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z843 65),Z5056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R Z5655 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2934 121),(R (R (R Z6853 u47 47) u95 95) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4126,(R Z7643 u95 95),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4740 u78 78) u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,Z5234,Z1128,Z1128⟩,⟨(R Z2159 u46 46),(R Z5831 u51 51),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3373,Z7071,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4854 u51 51) u78 78) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R Z5372 u103 103),Z1336,Z1336⟩,⟨(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R Z6338 u47 47) u111 111),(R (R (R Z2319 u13 13) u46 46) u47 47),(R (R (R Z2319 u13 13) u46 46) u47 47)⟩,⟨Z3613,(R (R Z7224 u47 47) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u77 Z638 77),(R Z4958 u91 91),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R Z1574 u32 32),(R Z5487 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u117 Z2743 117),Z6741,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3876,(R (R Z7457 u46 46) u95 95),Z3876,Z3876⟩⟩,⟨⟨(R Z915 u114 114),(R Z5090 u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1948 u46 46),Z5692,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2953 57),Z6895,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4272 u103 103),Z7692,(R Z4272 u103 103),(R Z4272 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4414,(R Z7755 u46 46),(R u1 Z16 1)⟩,⟨(R Z1018 u116 116),(R Z5141 u103 103),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1974,(R (R (R Z5732 u50 50) u103 103) u114 114),Z1974,Z1974⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6943 u47 47) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z248,(R Z4777 u78 78),Z248,Z248⟩,⟨(R Z1180 u95 95),(R Z5287 u51 51),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2188,Z6010,Z2188,Z2188⟩,⟨Z3467,(R Z7109 u95 95),Z3467,Z3467⟩⟩,⟨⟨Z466,(R (R Z4884 u51 51) u78 78),Z466,Z466⟩,⟨(R u96 Z1432 96),(R (R Z5407 u50 50) u114 114),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,Z6510,Z2472,Z2472⟩,⟨Z3712,Z7272,Z3712,Z3712⟩⟩,⟨⟨Z705,Z5001,Z705,Z705⟩,⟨Z1717,(R Z5534 u103 103),Z1717,Z1717⟩,⟨Z2806,(R (R Z6790 u47 47) u111 111),Z2806,Z2806⟩,⟨(R (R (R Z4025 u50 50) u78 78) u114 114),(R (R Z7528 u47 47) u111 111),(R (R (R Z4025 u50 50) u78 78) u114 114),(R (R (R Z4025 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4592,(R (R (R Z7812 u46 46) u47 47) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,Z5177,Z1070,Z1070⟩,⟨Z2071,Z5766,Z2071,Z2071⟩,⟨(R u128 Z3198 128),(R (R Z6989 u47 47) u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z304,(R (R Z4804 u78 78) u91 91),Z304,Z304⟩,⟨(R u57 Z1254 57),(R Z5318 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2237 u111 111),Z6130,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3534,(R Z7139 u95 95),Z3534,Z3534⟩⟩,⟨⟨Z526,(R (R Z4915 u50 50) u114 114),Z526,Z526⟩,⟨Z1509,(R Z5447 u91 91),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6657 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3760,Z7411,Z3760,Z3760⟩⟩,⟨⟨(R Z779 u32 32),Z5027,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1793,Z5564,Z1793,Z1793⟩,⟨(R u57 Z2918 57),Z6831,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z4084,(R Z7593 u46 46),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4685 u50 50) u114 114),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1116,(R Z5213 u91 91),Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z5801,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R (R Z7031 u46 46) u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4838 u78 78) u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z5356,Z1316,Z1316⟩,⟨Z2273,Z6298,Z2273,Z2273⟩,⟨Z3586,Z7197,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z566 4),Z4940,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1544,(R (R Z5468 u51 51) u91 91),Z1544,Z1544⟩,⟨(R u53 Z2728 53),Z6726,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3837,Z7438,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z854 65),Z5071,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),(R Z5662 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2938 121),(R (R Z6866 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z4150,(R Z7654 u95 95),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4744 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,Z5256,Z1135,Z1135⟩,⟨Z2166,(R (R Z5842 u50 50) u114 114),Z2166,Z2166⟩,⟨Z3386,Z7075,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R Z4861 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,Z5380,Z1340,Z1340⟩,⟨(R Z2342 u111 111),Z6370,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3637,Z7233,Z3637,Z3637⟩⟩,⟨⟨(R u77 Z644 77),(R Z4964 u91 91),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5493 u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u117 Z2748 117),Z6751,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3880,(R (R Z7471 u47 47) u111 111),Z3880,Z3880⟩⟩,⟨⟨(R (R Z940 u20 20) u51 51),(R (R (R Z5096 u50 50) u91 91) u114 114),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1955,(R Z5700 u51 51),Z1955,Z1955⟩,⟨(R u121 Z2982 121),Z6904,(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨(R (R Z4291 u50 50) u114 114),(R (R Z7701 u46 46) u95 95),(R (R Z4291 u50 50) u114 114),(R (R Z4291 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4511,(R (R (R Z7763 u46 46) u47 47) u111 111),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R (R Z5151 u50 50) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),(R (R (R Z5741 u50 50) u103 103) u114 114),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6960,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z254,(R (R Z4784 u78 78) u91 91),Z254,Z254⟩,⟨(R u56 Z1198 56),(R Z5293 u51 51),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2210 u47 47),Z6054,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3472,(R (R Z7115 u47 47) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4892 u50 50) u78 78) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1470 u13 13),(R Z5419 u91 91),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6546,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3719,Z7278,Z3719,Z3719⟩⟩,⟨⟨Z722,(R (R Z5007 u51 51) u103 103),Z722,Z722⟩,⟨Z1739,(R Z5541 u103 103),Z1739,Z1739⟩,⟨(R u53 Z2820 53),(R (R Z6803 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4041 u78 78),(R Z7553 u46 46),(R Z4041 u78 78),(R Z4041 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4603 u51 51),(R Z7833 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z5186 u51 51),Z1090,Z1090⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z5774 u50 50) u51 51) u114 114),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3211,(R Z6997 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z328,(R (R (R Z4808 u51 51) u78 78) u91 91),Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z5325 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),(R (R Z6157 u47 47) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3548,(R (R Z7160 u47 47) u111 111),Z3548,Z3548⟩⟩,⟨⟨(R Z544 u91 91),Z4921,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1519,(R (R Z5454 u91 91) u103 103),Z1519,Z1519⟩,⟨Z2658,(R Z6674 u46 46),Z2658,Z2658⟩,⟨Z3801,Z7417,Z3801,Z3801⟩⟩,⟨⟨(R u96 Z790 96),Z5035,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1814 u103 103),Z5570,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 Z2926 57),(R (R Z6836 u47 47) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z4092,(R (R (R Z7602 u47 47) u95 95) u111 111),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4689 u50 50) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1120,(R (R Z5217 u51 51) u91 91),Z1120,Z1120⟩,⟨(R u121 Z2125 121),Z5816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z7043,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4843 u50 50) u78 78) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,Z5362,Z1322,Z1322⟩,⟨(R Z2289 u124 124),(R Z6314 u95 95),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3594,(R (R Z7212 u47 47) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z581 68),(R Z4947 u51 51),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1566,(R (R (R Z5475 u50 50) u91 91) u114 114),Z1566,Z1566⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3859,(R Z7444 u95 95),Z3859,Z3859⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5076,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u117 Z1905 117),(R (R Z5674 u50 50) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2943 121),(R Z6874 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z4190,(R Z7669 u46 46),Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4750 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R (R Z5262 u50 50) u103 103) u114 114),Z1153,Z1153⟩,⟨Z2175,(R (R (R Z5855 u50 50) u51 51) u114 114),Z2175,Z2175⟩,⟨Z3415,(R (R Z7079 u47 47) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R Z4867 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,Z5388,Z1355,Z1355⟩,⟨Z2379,Z6430,Z2379,Z2379⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),Z4969,(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5501 u51 51) u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u117 Z2752 117),Z6759,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3884,(R Z7479 u46 46),Z3884,Z3884⟩⟩,⟨⟨Z956,(R Z5104 u103 103),Z956,Z956⟩,⟨Z1962,(R Z5709 u103 103),Z1962,Z1962⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z6914 u47 47) u111 111),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z4314 u91 91),(R (R Z7715 u47 47) u111 111),(R Z4314 u91 91),(R Z4314 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4346 u50 50) u91 91) u114 114),(R (R (R Z7727 u46 46) u47 47) u111 111),(R u1 Z9 1)⟩,⟨(R Z969 u91 91),Z5113,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1967,(R Z5717 u103 103),Z1967,Z1967⟩,⟨(R u121 Z3036 121),Z6936,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4759 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1165,Z5275,Z1165,Z1165⟩,⟨Z2180,Z5970,Z2180,Z2180⟩,⟨Z3425,Z7087,Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4875 u78 78),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1367,Z5396,Z1367,Z1367⟩,⟨Z2391,Z6474,Z2391,Z2391⟩,⟨Z3680,Z7252,Z3680,Z3680⟩⟩,⟨⟨Z664,Z4978,Z664,Z664⟩,⟨(R u65 Z1689 65),Z5524,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2761 53),Z6781,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R Z3978 u78 78),Z7506,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4536 u51 51) u103 103),(R (R (R Z7784 u47 47) u95 95) u111 111),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z5164,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2033 56),(R (R Z5755 u50 50) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6968 u47 47) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4794 u51 51) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1219 96),(R (R Z5302 u50 50) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2219,(R (R Z6089 u47 47) u111 111),Z2219,Z2219⟩,⟨Z3495,(R Z7124 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z505,Z4904,Z505,Z505⟩,⟨(R u77 Z1481 77),(R Z5424 u91 91),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2495,(R (R Z6585 u46 46) u95 95),Z2495,Z2495⟩,⟨Z3737,Z7399,Z3737,Z3737⟩⟩,⟨⟨(R u77 Z742 77),Z5014,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1761 u114 114),Z5551,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2847 117),Z6819,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z4047 u78 78),(R Z7574 u46 46),(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4628 u50 50) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,(R Z5203 u51 51),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z5788,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3237 u47 47),(R (R Z7013 u47 47) u111 111),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z334,(R Z4816 u78 78),Z334,Z334⟩,⟨Z1299,Z5331,Z1299,Z1299⟩,⟨(R u60 Z2254 60),Z6194,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3569,Z7189,Z3569,Z3569⟩⟩,⟨⟨(R u4 Z554 4),Z4927,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1528 96),(R (R (R Z5459 u51 51) u91 91) u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2663 u116 116),Z6713,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3826,Z7428,Z3826,Z3826⟩⟩,⟨⟨Z811,(R (R Z5046 u50 50) u114 114),Z811,Z811⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2931 121),(R (R Z6845 u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4118,Z7633,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4732,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,Z5228,Z1125,Z1125⟩,⟨Z2145,(R (R Z5826 u50 50) u114 114),Z2145,Z2145⟩,⟨Z3355,Z7068,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4850 u78 78) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R (R (R Z5367 u50 50) u103 103) u114 114),Z1330,Z1330⟩,⟨Z2295,Z6330,Z2295,Z2295⟩,⟨Z3606,Z7221,Z3606,Z3606⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4955 u91 91) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1571,Z1571⟩,⟨(R u117 Z2740 117),Z6738,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3873,(R Z7454 u95 95),Z3873,Z3873⟩⟩,⟨⟨Z911,Z5086,Z911,Z911⟩,⟨Z1928,Z5686,Z1928,Z1928⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6889,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R Z4230 u50 50) u114 114),(R (R (R Z7682 u46 46) u47 47) u111 111),(R (R Z4230 u50 50) u114 114),(R (R Z4230 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4382,(R (R Z7737 u46 46) u95 95),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),Z5137,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1971,(R (R (R Z5726 u50 50) u103 103) u114 114),Z1971,Z1971⟩,⟨(R u60 Z3062 60),Z6940,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z228,(R Z4766 u78 78),Z228,Z228⟩,⟨(R Z1177 u95 95),Z5283,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨Z3456,Z7101,Z3456,Z3456⟩⟩,⟨⟨Z461,(R Z4881 u78 78),Z461,Z461⟩,⟨(R u60 Z1410 60),Z5402,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2399 u78 78),Z6493,(R Z2399 u78 78),(R Z2399 u78 78)⟩,⟨Z3707,(R (R Z7261 u46 46) u95 95),Z3707,Z3707⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4996 u50 50) u114 114),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u65 Z1700 65),Z5531,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2788 117),Z6786,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z3988 u78 78),(R Z7522 u95 95),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4566 u50 50) u114 114),(R (R Z7800 u47 47) u111 111),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z5172 u50 50) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u56 Z2050 56),Z5761,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3183 u46 46),(R (R Z6979 u47 47) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z296,(R (R Z4801 u78 78) u91 91),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5313 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z6122,Z2230,Z2230⟩,⟨Z3503,Z7132,Z3503,Z3503⟩⟩,⟨⟨Z517,(R Z4910 u103 103),Z517,Z517⟩,⟨Z1506,(R (R Z5443 u91 91) u103 103),Z1506,Z1506⟩,⟨(R u128 Z2499 128),(R (R Z6642 u47 47) u111 111),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3756,Z7405,Z3756,Z3756⟩⟩,⟨⟨Z765,Z5020,Z765,Z765⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u57 Z2914 57),(R Z6825 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4055,(R Z7584 u46 46),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4672,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R Z5210 u91 91),Z1113,Z1113⟩,⟨(R u57 Z2102 57),(R (R Z5796 u50 50) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7023 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4820 u50 50) u78 78) u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1310,Z5339,Z1310,Z1310⟩,⟨Z2269,(R (R Z6222 u47 47) u111 111),Z2269,Z2269⟩,⟨Z3582,Z7194,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z561 4),Z4935,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1537 96),(R Z5465 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2724 53),Z6720,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3832,Z7434,Z3832,Z3832⟩⟩,⟨⟨(R u65 Z845 65),(R Z5058 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1862 68),(R (R (R Z5657 u50 50) u103 103) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2935 121),Z6857,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z4130 u91 91),Z7646,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4741 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z5247 u103 103),Z1129,Z1129⟩,⟨(R Z2161 u46 46),Z5837,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,Z7072,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4857 u78 78) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,Z5373,Z1337,Z1337⟩,⟨(R (R Z2320 u13 13) u46 46),Z6354,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3620,Z7227,Z3620,Z3620⟩⟩,⟨⟨(R u77 Z639 77),(R Z4959 u91 91),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R Z1577 u32 32),(R (R (R Z5488 u50 50) u91 91) u114 114),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u117 Z2744 117),Z6742,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3877,(R (R (R Z7458 u47 47) u95 95) u111 111),Z3877,Z3877⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5091 u91 91) u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1949 u46 46),(R (R (R Z5693 u50 50) u51 51) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2956 57),Z6896,(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z4274,(R Z7693 u46 46),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4472 u103 103),(R (R Z7756 u47 47) u111 111),(R u1 Z18 1)⟩,⟨Z1023,(R (R (R Z5142 u50 50) u103 103) u114 114),Z1023,Z1023⟩,⟨Z1975,(R Z5736 u103 103),Z1975,Z1975⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6946,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z249,(R (R (R Z4778 u50 50) u78 78) u114 114),Z249,Z249⟩,⟨(R Z1181 u95 95),Z5290,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2189,(R (R Z6018 u47 47) u111 111),Z2189,Z2189⟩,⟨Z3469,Z7112,Z3469,Z3469⟩⟩,⟨⟨Z476,(R Z4887 u78 78),Z476,Z476⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5410 u51 51),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6514,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3713,Z7273,Z3713,Z3713⟩⟩,⟨⟨Z710,(R Z5002 u103 103),Z710,Z710⟩,⟨(R Z1734 u36 36),(R Z5535 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6796,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨(R (R (R Z4026 u50 50) u78 78) u114 114),(R Z7533 u95 95),(R (R (R Z4026 u50 50) u78 78) u114 114),(R (R (R Z4026 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4596,(R (R Z7820 u47 47) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R (R Z5178 u50 50) u51 51) u114 114),Z1076,Z1076⟩,⟨(R (R Z2077 u103 103) u120 120),Z5767,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u128 Z3199 128),(R Z6992 u95 95),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z306,(R (R Z4805 u78 78) u91 91),Z306,Z306⟩,⟨(R u121 Z1268 121),(R Z5320 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),Z6138,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3540,(R (R Z7141 u46 46) u95 95),Z3540,Z3540⟩⟩,⟨⟨Z532,(R Z4916 u51 51),Z532,Z532⟩,⟨Z1510,(R (R (R Z5448 u50 50) u91 91) u114 114),Z1510,Z1510⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6660 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3761,Z7412,Z3761,Z3761⟩⟩,⟨⟨Z780,Z5028,Z780,Z780⟩,⟨Z1799,Z5565,Z1799,Z1799⟩,⟨(R u57 Z2920 57),Z6833,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z4088,(R (R Z7594 u47 47) u111 111),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4686 u50 50) u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R Z5214 u91 91),Z1117,Z1117⟩,⟨(R u121 Z2119 121),(R (R (R Z5802 u50 50) u51 51) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,Z7038,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z351 4),(R Z4840 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R (R Z5357 u50 50) u114 114),Z1317,Z1317⟩,⟨Z2275,Z6302,Z2275,Z2275⟩,⟨Z3589,(R Z7198 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z574 68),(R Z4941 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1551 u78 78),(R Z5471 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2729 53),(R Z6727 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3840,Z7439,Z3840,Z3840⟩⟩,⟨⟨Z859,Z5072,Z859,Z859⟩,⟨(R u53 Z1879 53),(R (R Z5666 u50 50) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2940 121),Z6869,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z4164,(R (R Z7656 u46 46) u95 95),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,Z5257,Z1137,Z1137⟩,⟨Z2167,(R Z5845 u51 51),Z2167,Z2167⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4862 u50 50) u78 78) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,Z5381,Z1346,Z1346⟩,⟨Z2375,Z6382,Z2375,Z2375⟩,⟨Z3639,(R (R Z7235 u47 47) u111 111),Z3639,Z3639⟩⟩,⟨⟨(R u77 Z645 77),(R Z4965 u91 91),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R (R Z5494 u50 50) u51 51) u91 91) u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u117 Z2749 117),Z6752,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3881,Z7474,Z3881,Z3881⟩⟩,⟨⟨(R (R Z941 u20 20) u51 51),(R Z5100 u91 91),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1957,(R Z5701 u51 51),Z1957,Z1957⟩,⟨(R (R Z2998 u114 114) u124 124),Z6910,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩,⟨Z4306,(R (R (R Z7702 u47 47) u95 95) u111 111),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4520 u103 103),(R Z7776 u95 95),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z5156,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2000,(R (R (R Z5742 u50 50) u103 103) u114 114),Z2000,Z2000⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6961,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z264,(R Z4785 u78 78),Z264,Z264⟩,⟨(R (R Z1203 u20 20) u32 32),Z5296,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2212 u47 47),Z6058,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3473,Z7118,Z3473,Z3473⟩⟩,⟨⟨Z490,(R (R (R Z4893 u50 50) u78 78) u114 114),Z490,Z490⟩,⟨(R Z1471 u13 13),(R (R Z5420 u91 91) u103 103),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2491,Z6550,Z2491,Z2491⟩,⟨Z3727,(R Z7279 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),(R Z5010 u103 103),(R (R Z728 u13 13) u47 47),(R (R Z728 u13 13) u47 47)⟩,⟨Z1740,Z5542,Z1740,Z1740⟩,⟨(R u53 Z2821 53),(R Z6809 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4042 u78 78),(R (R Z7554 u47 47) u111 111),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4604 u51 51),(R (R Z7834 u47 47) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,Z5192,Z1093,Z1093⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5777 u50 50) u114 114),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6998 u47 47) u111 111),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4811 u78 78) u91 91),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u121 Z1280 121),(R Z5326 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R (R Z6158 u47 47) u111 111),Z2242,Z2242⟩,⟨Z3550,(R Z7163 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R Z545 u91 91),(R Z4922 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1520,(R (R Z5455 u91 91) u103 103),Z1520,Z1520⟩,⟨Z2659,(R (R Z6677 u47 47) u111 111),Z2659,Z2659⟩,⟨Z3803,Z7418,Z3803,Z3803⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5036 u50 50) u114 114),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1815,Z5571,Z1815,Z1815⟩,⟨(R u57 Z2927 57),(R Z6839 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4100 u50 50) u114 114),Z7618,(R (R Z4100 u50 50) u114 114),(R (R Z4100 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4690 u50 50) u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,(R Z5220 u91 91),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R (R Z5817 u50 50) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7047,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4844 u51 51) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R Z5363 u103 103),Z1325,Z1325⟩,⟨(R Z2291 u124 124),Z6318,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3595,Z7215,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z583 68),Z4950,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1567,(R (R Z5476 u51 51) u91 91),Z1567,Z1567⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3860,Z7447,Z3860,Z3860⟩⟩,⟨⟨(R (R Z890 u20 20) u50 50),(R Z5077 u103 103),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u117 Z1907 117),(R Z5675 u51 51),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2944 121),(R (R Z6875 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4194 u91 91),(R Z7674 u46 46),(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z4752 u78 78),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1154,(R (R Z5263 u51 51) u103 103),Z1154,Z1154⟩,⟨Z2176,(R (R (R Z5856 u50 50) u51 51) u114 114),Z2176,Z2176⟩,⟨Z3417,Z7082,Z3417,Z3417⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4869 u78 78),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨Z2380,(R (R Z6438 u47 47) u111 111),Z2380,Z2380⟩,⟨Z3651,(R Z7244 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),Z4970,(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5502 u51 51) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2753,(R Z6760 u46 46),Z2753,Z2753⟩,⟨Z3885,(R (R Z7480 u47 47) u111 111),Z3885,Z3885⟩⟩,⟨⟨(R Z964 u91 91),Z5105,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,(R (R (R Z5711 u50 50) u103 103) u114 114),Z1963,Z1963⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6932,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z4326 u91 91) u103 103),(R Z7719 u46 46),(R (R Z4326 u91 91) u103 103),(R (R Z4326 u91 91) u103 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31471 ok31471)
