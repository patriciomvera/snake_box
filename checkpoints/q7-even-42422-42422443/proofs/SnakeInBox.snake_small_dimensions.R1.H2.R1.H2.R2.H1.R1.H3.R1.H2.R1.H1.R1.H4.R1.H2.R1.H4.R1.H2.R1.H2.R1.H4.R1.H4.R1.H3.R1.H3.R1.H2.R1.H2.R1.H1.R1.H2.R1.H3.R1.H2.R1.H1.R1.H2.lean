import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30952 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277145) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 1144040757645852679) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097464516) (lf 124809066274904) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718415) (lf 120955809169422) (lf 17114718415) (lf 17114718415))) (node (node (lf 1384581) (lf 9060122629) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 14362001492) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 1022424877887946778) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 1153025968278323222) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 138546787024901) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 1135030259721961524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821465) (lf 140752723509296) (lf 17248821465) (lf 17248821465)) (node (lf 17114783935) (lf 855787294299766820) (lf 17114783935) (lf 17114783935))) (node (node (lf 10403094669) (lf 1080977169327194190) (lf 10403094669) (lf 10403094669)) (node (lf 918844288368394372) (lf 981896874993287244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241449) (lf 17181925596) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 120958627741752) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 14630469684) (lf 15637881001) (lf 15637881001)) (node (lf 13893165199) (lf 140752723214348) (lf 13893165199) (lf 13893165199)) (node (lf 1153054011731804336) (lf 990879888884105236) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10403029131) (lf 12482723847) (lf 10403029131) (lf 10403029131)) (node (lf 11363446580124630417428) (lf 126458467762266) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564384969) (lf 1022424878290599968) (lf 14564384969) (lf 14564384969)) (node (lf 17248985273) (lf 1153025968546758682) (lf 17248985273) (lf 17248985273))) (node (node (lf 84023517546404981246148614) (lf 1144014369836744758) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 981884780365381686) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 107764756799556) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 855787294433984550) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 126452897726548) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7896134315035445444742) (lf 9372081008709192351820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 1153009474932572172) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277113) (lf 140750777450566) (lf 3277113) (lf 3277113)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 12685025445) (lf 138550679928886) (lf 12685025445) (lf 12685025445)) (node (lf 5839167571) (lf 1022418280415428628) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 103364025778196) (lf 2007251) (lf 2007251))) (node (node (lf 9961593089371192508422) (lf 15033491552) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224362949183415074970) (lf 90166597910564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 792721500716531744) (lf 1040507) (lf 1040507))) (node (node (lf 3825475609) (lf 1144016568389681157) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044470) (lf 918836584202731578) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003074083391570215076) (lf 104460249071678) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326221) (lf 882808892869345328) (lf 3326221) (lf 3326221))) (node (node (lf 87650737709102135901454371) (lf 1026940570868416602) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 1144040757645852756) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 1153025967607234572) (lf 7584194661) (lf 7584194661)) (node (lf 3195205) (lf 1153040264614051902) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204805) (lf 3187075) (lf 204805) (lf 204805)) (node (lf 3288686631) (lf 119860458373196) (lf 3288686631) (lf 3288686631)) (node (lf 12544308436063486623812) (lf 103364160151574) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566517) (lf 846767999477399574) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219409) (lf 112159246352436) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 113255335444532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114554575) (lf 1022435873809694758) (lf 17114554575) (lf 17114554575)) (node (lf 141304224522429) (lf 8560145022098342395936) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 50031738707979) (lf 1035940073541779532) (lf 50031738707979) (lf 50031738707979)) (node (lf 13624713411) (lf 8412679170193105797178) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 140752723689542) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 1153030368069730352) (lf 3326231) (lf 3326231))) (node (node (lf 15369314469) (lf 1035953267547095140) (lf 15369314469) (lf 15369314469)) (node (lf 13758980235) (lf 9298185957018279116896) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1153009475066789902) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 120960775290960) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286727) (lf 3391835) (lf 286727) (lf 286727)) (node (lf 3825606697) (lf 1144046255673950320) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 1022405085738827788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 1153049057485979662) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1646737) (lf 131950455947269) (lf 1646737) (lf 1646737)) (node (lf 3959857203) (lf 15435874388) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 124809334964250) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 1153040261929697302) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 139646432870405) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 1144040757645852724) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890961569) (lf 124807187726392) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304359002337) (lf 7231979450987862016036) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832328845) (lf 1144027564110495822) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649892996) (lf 8412697194487219961932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909421) (lf 639588118269378572) (lf 909421) (lf 909421)) (node (lf 3326247) (lf 1044956072177893432) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 352267) (lf 16912449588) (lf 352267) (lf 352267)) (node (lf 62127843434573) (lf 103363623280654) (lf 62127843434573) (lf 62127843434573)) (node (lf 958547) (lf 990882087907393556) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 13690830855) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741415444) (lf 125359358771296) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008925627905540248) (lf 124809335013408) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248887001) (lf 140752253567002) (lf 17248887001) (lf 17248887001))) (node (node (lf 963853893275631750) (lf 918836583665713159) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516155) (lf 8412697182392592056374) (lf 516155) (lf 516155)) (node (lf 107598678076773038304280644) (lf 12617277520) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 855775194034716710) (lf 3547567) (lf 3547567))) (node (node (lf 990895282450497676) (lf 138547391594580) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8486466157489704943750) (lf 8412724217184495861838) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 846767998806310924) (lf 1941707) (lf 1941707)) (node (lf 3391803) (lf 17181409360) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 15906349233) (lf 12482936890) (lf 15906349233) (lf 15906349233)) (node (lf 6107586579) (lf 1022424877485293588) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 990896381558767636) (lf 2023635) (lf 2023635))) (node (node (lf 113259362508934) (lf 16107217008) (lf 113259362508934) (lf 113259362508934)) (node (lf 135802505339063) (lf 1026920777309929524) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 1044959919126413348) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 846777895753285664) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 927853678659469317) (lf 10805780631) (lf 10805780631)) (node (lf 4228325425) (lf 8855355991966666555450) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798918) (lf 140754334236734) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260687) (lf 120958896963632) (lf 3260687) (lf 3260687))) (node (node (lf 12013854883) (lf 1135026961925505114) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 9371972927815693402198) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 140746884251660) (lf 7315693645) (lf 7315693645)) (node (lf 3342661) (lf 8560181070686570725444) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 7449485351) (lf 131955086458956) (lf 7449485351) (lf 7449485351)) (node (lf 12544308436063486509076) (lf 124804636737558) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2072821) (lf 846773497035620374) (lf 2072821) (lf 2072821))) (node (node (lf 10805715085) (lf 5637570567) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 1144027563506122804) (lf 31339772813353) (lf 31339772813353)) (node (lf 139653010899158) (lf 140754334040102) (lf 139653010899158) (lf 139653010899158)) (node (lf 9445872513899808129212) (lf 120957017128992) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1270064576834265098) (lf 1135019265209892940) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 14161633475) (lf 9371927876426256826426) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 118755510911056) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277083) (lf 990910677089189936) (lf 3277083) (lf 3277083))) (node (node (lf 6912663591) (lf 1135032459349426276) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 9372026976508780085344) (lf 14698504387) (lf 14698504387)) (node (lf 925807) (lf 747675608838094862) (lf 925807) (lf 925807)) (node (lf 3260753) (lf 140752254074968) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 1144052852273938439) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 7010438369321756573716) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7379454317793767374980) (lf 1089588) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550856883) (lf 119861129461846) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 140754333941786) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001705) (lf 1153009475872096282) (lf 17249001705) (lf 17249001705))) (node (node (lf 46732801155093) (lf 837769595174993974) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 124806918438968) (lf 1859683) (lf 1859683)) (node (lf 17249050865) (lf 6789194543922755797030) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378005) (lf 119855827861588) (lf 14832378005) (lf 14832378005)) (node (lf 98531217785703672605851654) (lf 8486511192379956658252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 6493920523659648335884) (lf 892971) (lf 892971)) (node (lf 3424565) (lf 104466221760574) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 113261912113206) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 124809334865934) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 7010555462912068419604) (lf 974899) (lf 974899))) (node (node (lf 1206973497100812292) (lf 1106004) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638441930791) (lf 139653010145376) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547386998810) (lf 1022408385884373028) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1153056760913527000) (lf 7010501426313609642016) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1253401) (lf 1008908580038639674) (lf 1253401) (lf 1253401)) (node (lf 1040447) (lf 9371954895824997842998) (lf 1040447) (lf 1040447)) (node (lf 134705812644037) (lf 14765490275) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227913) (lf 140748629082150) (lf 3227913) (lf 3227913))) (node (node (lf 6509830161) (lf 139646433132551) (lf 6509830161) (lf 6509830161)) (node (lf 5973286983) (lf 9372026966613175435342) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7969786150348663422988) (lf 1958091) (lf 1958091)) (node (lf 3350935) (lf 17181671612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (node (lf 15906152589) (lf 125356808634426) (lf 15906152589) (lf 15906152589)) (node (lf 14698569923) (lf 1022435872601735188) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 120956211822612) (lf 2056371) (lf 2056371))) (node (node (lf 2214731791) (lf 16912449543) (lf 2214731791) (lf 2214731791)) (node (lf 105015642841255) (lf 1008908577555300404) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101288663) (lf 103365233893414) (lf 15101288663) (lf 15101288663)) (node (lf 1711436586065756268) (lf 8560118000500578123808) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 112159246417996) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 8265069188806141919290) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805324288199) (lf 124809335308356) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227925) (lf 7969849220534656024624) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 1026943869403299936) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302231115) (lf 8412724223781565628506) (lf 5302231115) (lf 5302231115)) (node (lf 16175177933) (lf 846758103335731214) (lf 16175177933) (lf 16175177933)) (node (lf 3260743) (lf 8560262135479863541828) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328850567661961254) (lf 117661569302606) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12618104419557713788998) (lf 140754333909014) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 846777895082197014) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 119852807651333) (lf 1204243) (lf 1204243)) (node (lf 11511025036863824265240) (lf 1026938369496236084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 103365905178672) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 1153049058693939232) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111115) (lf 1144026464598868044) (lf 14698111115) (lf 14698111115)) (node (lf 55531042086981) (lf 9371954898024021098554) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960348811304) (lf 17181925456) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3277089) (lf 855787295641944120) (lf 3277089) (lf 3277089))) (node (node (lf 1035920284480454790) (lf 1144039658738401380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 1153018271159943182) (lf 8523735119) (lf 8523735119)) (lf 3473749)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 13690830900) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 124803965648908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1153054011731837160) (lf 6789122476433113088020) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2885787659) (lf 12214255623) (lf 2885787659) (lf 2885787659)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 1022418281220735008) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798329) (lf 1153018271965249562) (lf 16577798329) (lf 16577798329))) (node (node (lf 83572884127876) (lf 981884783385329718) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 8043699250522946633782) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 811043) (lf 140752723574840) (lf 811043) (lf 811043)) (node (lf 1157564759124345056) (lf 846777896155938854) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12684796045) (lf 125351037140999) (lf 12684796045) (lf 12684796045)) (node (lf 127008023060679) (lf 9298185946023162839116) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 1153002877862707212) (lf 909355) (lf 909355)) (node (lf 3424567) (lf 140750240579646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 11879669901) (lf 123157516910646) (lf 11879669901) (lf 11879669901)) (node (lf 101553901283135817486237712) (lf 1022405086275698708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111830139851395718072385586) (lf 1153018271562596372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187981) (lf 14630821978) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853147) (lf 124807187562532) (lf 14832853147) (lf 14832853147)) (node (lf 1153056760108089528) (lf 1153012774809681952) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5972893719) (lf 1080966174210916410) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 9298239977124063477814) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 17181409379) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178765) (lf 990893084902883376) (lf 3178765) (lf 3178765))) (node (node (lf 123156108083344) (lf 1080981567373705302) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 1135030259721961556) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 855787292689154060) (lf 2056395) (lf 2056395)) (node (lf 3522881) (lf 1153030369009254462) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3539315) (lf 1368199) (lf 1368199)) (node (lf 1062946280492531852) (lf 139650460008506) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 46734814781461) (lf 140754333892628) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 1153006177068728342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 981896874993221684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114603735) (lf 1022424878693253158) (lf 17114603735) (lf 17114603735)) (node (lf 1711436586065756268) (lf 120958896832544) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1008918475777507404) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 9371873833230728282170) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394310) (lf 124807857963078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 7969876242132420296752) (lf 3162391) (lf 3162391))) (node (node (lf 10773348927598900822020) (lf 1144037459110920197) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6107521035) (lf 9371981937213971415130) (lf 6107521035) (lf 6107521035)) (node (lf 1941733) (lf 1153003977508569102) (lf 1941733) (lf 1941733)) (node (lf 3457357) (lf 140750776565830) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 925745) (lf 126457662455886) (lf 925745) (lf 925745)) (node (lf 14564384967) (lf 1022418280818081818) (lf 14564384967) (lf 14564384967)) (node (lf 7986798647) (lf 103364159995926) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 125353386082356) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1144034160575987764) (lf 1531963) (lf 1531963)) (node (lf 193520556703776) (lf 1022435874480783408) (lf 193520556703776) (lf 193520556703776)) (node (lf 17249067255) (lf 1153018272636338212) (lf 17249067255) (lf 17249067255))) (node (node (lf 10805797013) (lf 1026933973798649934) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115943860034904068) (lf 8265069198701746569292) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175145191) (lf 140752723837016) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 990896383974686776) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 1135033558861054054) (lf 1384489) (lf 1384489)) (node (lf 12249124496039062568972) (lf 9372081023002843512934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114734831) (lf 140750105985038) (lf 17114734831) (lf 17114734831)) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3293529) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 1144040758250029158) (lf 3288670245) (lf 3288670245)) (node (lf 990904631520952460) (lf 1022395190134030348) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 140747018469390) (lf 1974385) (lf 1974385))) (node (node (lf 1646725) (lf 112159246352389) (lf 1646725) (lf 1646725)) (node (lf 131953274978448) (lf 14630469716) (lf 131953274978448) (lf 131953274978448)) (node (lf 14430134423) (lf 1022425977399590938) (lf 14430134423) (lf 14430134423)) (node (lf 2023639) (lf 1153030366324899862) (lf 2023639) (lf 2023639))) (node (node (lf 12013723795) (lf 138547391594548) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 1144037459110920244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272225) (lf 140749300523056) (lf 15101272225) (lf 15101272225)) (node (lf 17114718399) (lf 103365099520036) (lf 17114718399) (lf 17114718399))) (node (node (lf 12684845205) (lf 1135020364721520718) (lf 12684845205) (lf 12684845205)) (node (lf 8412634141899923931268) (lf 1026932871938080844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145161) (lf 140753059471464) (lf 16175145161) (lf 16175145161)) (node (lf 3211559) (lf 140749837041720) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3424613) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 15033172020) (lf 1400875) (lf 1400875)) (node (lf 16040714383) (lf 140754333827084) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011597586608) (lf 1153009475469443092) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10403045515) (lf 12483354682) (lf 10403045515) (lf 10403045515)) (node (lf 11363716797751741530148) (lf 131956025983066) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 16443580633) (lf 1153030366593335322) (lf 16443580633) (lf 16443580633))) (node (node (lf 118209782161559) (lf 1144014369970962486) (lf 118209782161559) (lf 118209782161559)) (node (lf 2072765) (lf 1144014369366638646) (lf 2072765) (lf 2072765)) (node (lf 1876069) (lf 124807724630084) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 103365233737766) (lf 3260675) (lf 3260675))) (node (node (lf 990879889287708812) (lf 131948912214021) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486430125394151096454) (lf 1080977167783460942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 6493992581253686394892) (lf 1958125) (lf 1958125)) (node (lf 3309881) (lf 118759872987216) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1155205) (lf 3375473) (lf 1155205) (lf 1155205)) (node (lf 11879620749) (lf 139650191573046) (lf 11879620749) (lf 11879620749)) (node (lf 6107603027) (lf 103364025933844) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 972880883537870868) (lf 2007219) (lf 2007219))) (node (node (lf 113809185431691) (lf 15301910628) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 124805576261668) (lf 15101305051) (lf 15101305051)) (node (lf 1007707) (lf 990888685782564896) (lf 1007707) (lf 1007707))) (node (node (lf 5972959257) (lf 1144016568860000314) (lf 5972959257) (lf 5972959257)) (node (lf 17047216314) (lf 8043699252721969889338) (lf 17047216314) (lf 17047216314)) (node (lf 1892455) (lf 124807321092158) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 891816092124102704) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1035947767908483077) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 1144046255204073556) (lf 14564270279) (lf 14564270279)) (node (lf 8389533805) (lf 990899679556829196) (lf 8389533805) (lf 8389533805)) (node (lf 3227973) (lf 140752253861950) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335877) (lf 3219847) (lf 335877) (lf 335877)) (node (lf 3288686607) (lf 123158993305676) (lf 3288686607) (lf 3288686607)) (node (lf 12544182333624451366932) (lf 1022421579084578838) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852564565) (lf 7305658333195195957270) (lf 7852564565) (lf 7852564565))) (node (node (lf 9731956877) (lf 113258757996596) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1008919572671742004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114521807) (lf 124809335062566) (lf 17114521807) (lf 17114521807)) (node (lf 9445872513900345131228) (lf 1153025968949411872) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1270046982567772170) (lf 1080976068271767557) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 14161584323) (lf 8265123232001670463546) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 140754334302278) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 972874282441506864) (lf 3162395) (lf 3162395))) (node (node (lf 1026913085091496068) (lf 1035953267681312868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893198019) (lf 9371972933313251541088) (lf 13893198019) (lf 13893198019)) (node (lf 7584211047) (lf 1153011674090078222) (lf 7584211047) (lf 7584211047)) (node (lf 3178833) (lf 1044953867785797712) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 7046832169) (lf 1144046255808168048) (lf 7046832169) (lf 7046832169)) (node (lf 1062970472097415308) (lf 1022407284762116108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1384601) (lf 139647037456389) (lf 1384601) (lf 1384601)) (node (lf 3557187619) (lf 16107044948) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 1044959918455324698) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 140752253534230) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 139646903238708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 1144046255204073524) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345474209) (lf 1022421581366280248) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067249) (lf 1153025969217847332) (lf 17249067249) (lf 17249067249))) (node (node (lf 14832607387) (lf 117653516222469) (lf 14832607387) (lf 14832607387)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 1152999579327774732) (lf 893027) (lf 893027)) (node (lf 3359023) (lf 140752253812792) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 17046683700) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 1022424877082640398) (lf 62127843434569) (lf 62127843434569)) (node (lf 958515) (lf 1153011674492731412) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 13691314252) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1044959918857977888) (lf 1794139) (lf 1794139)) (node (lf 17248886969) (lf 1153049058291286042) (lf 17248886969) (lf 17248886969))) (node (node (lf 7896026202252887867526) (lf 927843786745823290) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341883) (lf 8486484158687564480566) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280612) (lf 15235252304) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 1153025969352065062) (lf 3383707) (lf 3383707))) (node (node (lf 990895282853150860) (lf 138547525812308) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1646665) (lf 8486511193479468286030) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 846773496364531724) (lf 1941675) (lf 1941675)) (node (lf 3440955) (lf 120960776110168) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 15906250893) (lf 117660227125306) (lf 15906250893) (lf 15906250893)) (node (lf 14698602707) (lf 1022425976996937748) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 1153025968144105492) (lf 2023603) (lf 2023603))) (node (node (lf 113259295359110) (lf 16107233392) (lf 113259295359110) (lf 113259295359110)) (node (lf 101717107859607) (lf 1080963973643681844) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 140752723410980) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 7010591498306157215776) (lf 2056411) (lf 2056411))) (node (node (lf 12416393367) (lf 927853682350473292) (lf 12416393367) (lf 12416393367)) (node (lf 4228325409) (lf 9298077849736501100602) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798886) (lf 1022425980218163268) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326223) (lf 1044938479454978096) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 1144034161046044762) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 9298194958719975735382) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 1153040261258608652) (lf 8389501005) (lf 8389501005)) (node (lf 3162439) (lf 972885277557784644) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335897) (lf 3441021) (lf 335897) (lf 335897)) (node (lf 4228259855) (lf 138552156323916) (lf 4228259855) (lf 4228259855)) (node (lf 1761367) (lf 1022435872735952918) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 7010555464011580047382) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 9060384820) (lf 11879456909) (lf 11879456909)) (node (lf 3825655849) (lf 123151745450036) (lf 3825655849) (lf 3825655849)) (node (lf 139653010899150) (lf 1022418282294476848) (lf 139653010899150) (lf 139653010899150)) (node (lf 9335178535360133824700) (lf 140748226428960) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12550627475) (lf 1135019265344110668) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227497) (lf 15235514448) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178785) (lf 1153040263674527792) (lf 3178785) (lf 3178785))) (node (node (lf 88859811120682653817520134) (lf 1135032459483644004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504331) (lf 9372081019704308629600) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 1153012773601722382) (lf 8523735143) (lf 8523735143)) (node (lf 3342673) (lf 140753059414120) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 103363489062924) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419363505) (lf 1153003977911222292) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1138699) (lf 425991) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 123159664394326) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 1022407286104293408) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249001689) (lf 846767999745835034) (lf 17249001689) (lf 17249001689))) (node (node (lf 10182836929063844724740) (lf 918834384642424837) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 9297996782744185028662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 1022435875017654328) (lf 827491) (lf 827491)) (node (lf 17249050849) (lf 846773498109362214) (lf 17249050849) (lf 17249050849))) (node (node (lf 12684894349) (lf 123154362794068) (lf 12684894349) (lf 12684894349)) (node (lf 98531217821732469624815622) (lf 9298167931624653324364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 7231790286609372577804) (lf 909411) (lf 909411)) (node (lf 3506485) (lf 972881985733853246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 12214501430) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 140752723230734) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 7231916391796985692180) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 14362386518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638441930775) (lf 131956697071716) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 1022413883442593828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153056760913526968) (lf 7231862355198526914592) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1677910037) (lf 1026922978548154426) (lf 1677910037) (lf 1677910037)) (node (lf 4228341815) (lf 8855464076158700388406) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644005) (lf 15235514556) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260681) (lf 1153040263003439142) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471455625232) (lf 139647037456468) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028807) (lf 9372081009808703979598) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 990888684440387596) (lf 1958059) (lf 1958059)) (node (lf 3375425) (lf 140753059151976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (node (lf 15906349197) (lf 126456320278586) (lf 15906349197) (lf 15906349197)) (node (lf 14698569875) (lf 124809334915092) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 140747421122580) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 100617327796375) (lf 1144016568389681204) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288655) (lf 124807187578918) (lf 15101288655) (lf 15101288655)) (node (lf 1711436586065756268) (lf 1153022670414479392) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 963882479503720524) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652512) (lf 8412643141396086767674) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108608413863) (lf 1044959921273897028) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 990896383437815856) (lf 3277077) (lf 3277077))) (node (node (lf 10773132748219717271556) (lf 1035951068658057312) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107537483) (lf 8486511200076538052698) (lf 6107537483) (lf 6107537483)) (node (lf 1974509) (lf 1153002877996924942) (lf 1974509) (lf 1974509)) (node (lf 3293511) (lf 140752253911108) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 11142328842870677880846) (lf 119860592590926) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12618104419557713788950) (lf 1022405086678351898) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 828744800177422358) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 119855827861556) (lf 1543675923) (lf 1543675923)) (node (lf 12416639145) (lf 1144031961552699444) (lf 12416639145) (lf 12416639145)) (node (lf 53332287299617) (lf 138001327194160) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141374) (lf 6789194542823244169252) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14698373275) (lf 113258623828046) (lf 14698373275) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 9372026955618059157562) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960214593576) (lf 120960775381080) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3326241) (lf 103366441697336) (lf 3326241) (lf 3326241))) (node (node (lf 8486322021408760414342) (lf 1080990361923141637) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9372081021903331885156) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040495) (lf 1153022669206519822) (lf 1040495) (lf 1040495)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 13825065012) (lf 15637749925) (lf 15637749925)) (node (lf 13893198023) (lf 1022435872064864268) (lf 13893198023) (lf 13893198023)) (node (lf 9445818464107210014896) (lf 846764700808249364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1812062219) (lf 12214919222) (lf 1812062219) (lf 1812062219)) (node (lf 837769598262853778) (lf 139652339056726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691792317210438467608) (lf 103364831240224) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577667257) (lf 1153022670011826202) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237015) (lf 1026920779524898870) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 9371864823832450269238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 140754334187576) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 7010591501604692099110) (lf 3162371) (lf 3162371))) (node (node (lf 14832279693) (lf 125353386082388) (lf 14832279693) (lf 14832279693)) (node (lf 118211393151171) (lf 9371972922318135263308) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 1153003977374351372) (lf 811083) (lf 811083)) (node (lf 3473719) (lf 120959433932868) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106501) (lf 3359083) (lf 106501) (lf 106501)) (node (lf 12684976293) (lf 125356540198966) (lf 12684976293) (lf 12684976293)) (node (lf 101553901350691461298454544) (lf 1022407285298987028) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023669) (lf 7010591491709087449108) (lf 2023669) (lf 2023669))) (node (node (lf 13758505101) (lf 14630469639) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569931) (lf 1022421580024102948) (lf 14698569931) (lf 14698569931)) (node (lf 1153055660596461752) (lf 6789194540624220913696) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 2214797333) (lf 1135009369000722437) (lf 2214797333) (lf 2214797333)) (node (lf 140200551866551) (lf 9372026953419035902006) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229092) (lf 17181728956) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195149) (lf 8560118009296671146032) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 1135024762902249558) (lf 1335331) (lf 1335331)) (node (lf 5973352521) (lf 1144039658134208596) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 120958896668684) (lf 2056363) (lf 2056363)) (node (lf 3547567) (lf 120959030394942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 1062952877965000844) (lf 113263388508236) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 48933972254741) (lf 1022405086409916438) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 6493974572352735019030) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 100064618266676) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 1008918473160097844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603727) (lf 1022425978204897318) (lf 17114603727) (lf 17114603727)) (node (lf 208915598835820) (lf 140750106132512) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 7969822190145161576596) (lf 1026932874152804428) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 981886979388637242) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394278) (lf 1022435875957178438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 990899681972748336) (lf 3211543) (lf 3211543))) (node (node (lf 10773348927599102173188) (lf 1144037459580928096) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13893214411) (lf 9372026973210245202010) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 846761401870663694) (lf 16980484301) (lf 16980484301)) (node (lf 3490125) (lf 1153040265150922822) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 7583703081) (lf 131955220676686) (lf 7583703081) (lf 7583703081)) (node (lf 16577667287) (lf 103364428587034) (lf 16577667287) (lf 16577667287)) (node (lf 7986667575) (lf 972880883672088598) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 126450682724357) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1026943867054456884) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305049) (lf 124809335144496) (lf 15101305049) (lf 15101305049)) (node (lf 17249067247) (lf 7231952429390097743908) (lf 17249067247) (lf 17249067247))) (node (node (lf 10805797005) (lf 1035941173053407310) (lf 10805797005) (lf 10805797005)) (node (lf 125907571876035) (lf 8412643151291691417676) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404873) (lf 140754334449752) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 8560145035292481929272) (lf 3195173) (lf 3195173))) (node (node (lf 2751782949) (lf 1135033558256893959) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849541) (lf 9372081028500401651824) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194319) (lf 1153025967741452302) (lf 16175194319) (lf 16175194319)) (lf 3178841))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 1135039056419192944) (lf 3825541157) (lf 3825541157)) (node (lf 1062962225558880396) (lf 1022398488668962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 1153040261392826382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1253521) (lf 9060384773) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 15033172052) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 124804905173018) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023607) (lf 120956346040342) (lf 2023607) (lf 2023607))) (node (node (lf 14161207443) (lf 138546787024903) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 1135032458745249844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821409) (lf 140754334122032) (lf 17248821409) (lf 17248821409)) (node (lf 9445881521099734106302) (lf 120958896865316) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832328853) (lf 1135020364855738446) (lf 14832328853) (lf 14832328853)) (node (lf 1026930679425286276) (lf 1144026463994544204) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145129) (lf 5903597691702104670220) (lf 16175145129) (lf 16175145129)) (node (lf 3260711) (lf 990910677626060856) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 15301640244) (lf 352291) (lf 352291)) (node (lf 1071970524325265550) (lf 1022398488803180558) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974965) (lf 846766899831537684) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 13690830853) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 138553095848026) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272265) (lf 124805307826208) (lf 15101272265) (lf 15101272265)) (node (lf 16443580601) (lf 120956614475802) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782145171) (lf 918836583665713157) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 8486466144289054965814) (lf 1564735) (lf 1564735)) (node (lf 59930430971941) (lf 108864268427334) (lf 59930430971941) (lf 59930430971941)) (node (lf 3416479) (lf 1044938478783889446) (lf 3416479) (lf 3416479))) (node (node (lf 990895282853200020) (lf 131950321729620) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8486466154191170060422) (lf 1135020364117213262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 7231862344203410636812) (lf 1941731) (lf 1941731)) (node (lf 3326265) (lf 14765490256) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (node (lf 15906250917) (lf 112162668904506) (lf 15906250917) (lf 15906250917)) (node (lf 6107619411) (lf 124807187431444) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 120958896734228) (lf 2056439) (lf 2056439))) (node (node (lf 79174434898054) (lf 15301927012) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015777091751) (lf 100061195714612) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 1022435873675477028) (lf 14832853197) (lf 14832853197)) (node (lf 1007675) (lf 8560081971703559094304) (lf 1007675) (lf 1007675))) (node (node (lf 5973155865) (lf 1144016568389681159) (lf 5973155865) (lf 5973155865)) (node (lf 17047216310) (lf 8265060181606887161914) (lf 17047216310) (lf 17047216310)) (node (lf 65428391796839) (lf 1022435875420307518) (lf 65428391796839) (lf 65428391796839)) (node (lf 3211535) (lf 103365904826416) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 1035947770123173978) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1144052852273938516) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 1153030365653811212) (lf 7584194637) (lf 7584194637)) (node (lf 3260741) (lf 1153049060707205182) (lf 3260741) (lf 3260741)))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 4228259879) (lf 125358016593996) (lf 4228259879) (lf 4228259879)) (node (lf 12544308436063486623764) (lf 1022424877619511318) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564533) (lf 747680006884605974) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 5637570565) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1035941170838618164) (lf 1515577) (lf 1515577)) (node (lf 1144037465285902542) (lf 1044959919260631078) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 9445872513900345131196) (lf 1153029267484344352) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1270064574753816586) (lf 1080976069681348684) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13624729795) (lf 8412697184591615311930) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 118753900298320) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195163) (lf 120958090870832) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 1080989262411497477) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 9298194964217533874272) (lf 14698537163) (lf 14698537163)) (node (lf 8523751535) (lf 846767998940528654) (lf 8523751535) (lf 8523751535)) (node (lf 3211601) (lf 17181671504) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 1144052852273938437) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 1022408384273760268) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 6789077440436839301140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1646745) (lf 139646903238663) (lf 1646745) (lf 1646745)) (node (lf 3557187603) (lf 16912449620) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 140747823931418) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153049058022850582) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 139646432870407) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1144052852273938484) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345441441) (lf 1022424879901212728) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 1153029267752779812) (lf 17249067233) (lf 17249067233))) (node (node (lf 10805747853) (lf 117656804573268) (lf 10805747853) (lf 10805747853)) (node (lf 56630687948871) (lf 9371927886321861476428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007725) (lf 5903624713299868942348) (lf 1007725) (lf 1007725)) (node (lf 3457327) (lf 882809993186279486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 102266795671606) (lf 1532075) (lf 1532075)) (node (lf 62128917192783) (lf 78071970005006) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 6789194534027151147028) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 13825531982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638441930803) (lf 131956428636256) (lf 34638441930803) (lf 34638441930803)) (node (lf 1558312547387064394) (lf 140752723378208) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17248755897) (lf 6493992592248802672672) (lf 17248755897) (lf 17248755897))) (node (node (lf 963870386017198214) (lf 102263507550266) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516151) (lf 9371927874227233570870) (lf 516151) (lf 516151)) (node (lf 107598678076771388835266596) (lf 118759873077336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 1153030367398641702) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 139646433132549) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9298167932724164952142) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 7231916387398939181068) (lf 1958115) (lf 1958115)) (node (lf 3473723) (lf 140751985410136) (lf 3473723) (lf 3473723)))) (node (node (node (lf 122887) (lf 3506545) (lf 122887) (lf 122887)) (node (lf 12684927117) (lf 119859250413626) (lf 12684927117) (lf 12684927117)) (node (lf 14430134467) (lf 81370504888340) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 1153029266679037972) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 16912449541) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 1144014369366392884) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 2056379) (lf 828750297735561248) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 112155823800325) (lf 14563877015) (lf 14563877015)) (node (lf 4228259873) (lf 9371864826031473524794) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563297027211302) (lf 124807723745348) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 140750106263600) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 1144034161180262490) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 9371981935014948159574) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175177957) (lf 140752253452300) (lf 16175177957) (lf 16175177957)) (node (lf 3211591) (lf 120959433048132) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598041) (lf 3473789) (lf 598041) (lf 598041)) (node (lf 4228177935) (lf 139651667968076) (lf 4228177935) (lf 4228177935)) (node (lf 48934106488855) (lf 124809334931478) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 990888685111476246) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879587985) (lf 117653515960325) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 125351037141044) (lf 3825639465) (lf 3825639465)) (node (lf 139653010866382) (lf 103365904982064) (lf 139653010866382) (lf 139653010866382)) (node (lf 2089087) (lf 1044956070567280672) (lf 2089087) (lf 2089087))) (node (node (lf 14698111123) (lf 1144026463994478597) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 127558583386192) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211553) (lf 140752253747248) (lf 3211553) (lf 3211553))) (node (node (lf 127005875298467) (lf 1144039658604183652) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 9298194966416557129828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 846773496498749454) (lf 7449927759) (lf 7449927759)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 12214255668) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1022424876948422668) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419347121) (lf 1153006176934510612) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1006739467) (lf 1105972) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 126458199326806) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1022408385615937568) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001657) (lf 1153012774407028762) (lf 17249001657) (lf 17249001657))) (node (node (lf 10182981044251920580612) (lf 927841587856785462) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029082) (lf 9371783759039157452854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 124809335210040) (lf 843875) (lf 843875)) (node (lf 141304224686305) (lf 8560081975002093977638) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14832377997) (lf 125351037140997) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821735768226848774) (lf 9371954907919625748556) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007727) (lf 666609716033650700) (lf 1007727) (lf 1007727)) (node (lf 3522869) (lf 120959031279678) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3260777) (lf 1597603) (lf 1597603)) (node (lf 11879669925) (lf 117659958689846) (lf 11879669925) (lf 11879669925)) (node (lf 62128917192721) (lf 140754333843470) (lf 62128917192721) (lf 62128917192721)) (node (lf 811059) (lf 792714903646765076) (lf 811059) (lf 811059))) (node (node (lf 1207006482650996740) (lf 14362402902) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 31339772698647) (lf 138553766936676) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853203) (lf 1022418281489170468) (lf 14832853203) (lf 14832853203)) (node (lf 1153056760913395896) (lf 1153011675298037792) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 2214797335) (lf 1035930177802911802) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 9371972910223507357750) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108474179749) (lf 127555966140515) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293449) (lf 846777896827027504) (lf 3293449) (lf 3293449))) (node (node (lf 15100813465) (lf 1026938371845161046) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 1035947767908483156) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 1153018271025725452) (lf 1859787) (lf 1859787)) (node (lf 3408193) (lf 990899682912272446) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 3473779) (lf 1171591) (lf 1171591)) (node (lf 846773498378748044) (lf 131953878499386) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 981902380672499858) (lf 1044959918052671508) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859763) (lf 140752253517844) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 17046683653) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 927853678659469364) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603739) (lf 1022421580158320678) (lf 17114603739) (lf 17114603739)) (node (lf 208915598884980) (lf 855787294031331360) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 12416458905) (lf 981896878013235276) (lf 12416458905) (lf 12416458905)) (node (lf 175926021586976) (lf 8855364999165921312826) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407143297191) (lf 140752723673156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293461) (lf 8560145030894435418160) (lf 3293461) (lf 3293461))) (node (node (lf 10773348921001831055364) (lf 1080987064931844192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107553867) (lf 9371954915616207143002) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 6124994650483552600078) (lf 16980484325) (lf 16980484325)) (node (lf 3342663) (lf 120959567265862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 11142328850567661961230) (lf 123159127523406) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14564384979) (lf 1022413882771505178) (lf 14564384979) (lf 14564384979)) (node (lf 8523800631) (lf 1153022669743390742) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 123154362794036) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 1008926169741606964) (lf 12416639129) (lf 12416639129)) (node (lf 193520556769360) (lf 1022424879364341808) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720444884832075838) (lf 846773497975144484) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 120409073868947) (lf 963883579015348302) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 9372080998813587701818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 124809335472216) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359011) (lf 140750106329144) (lf 3359011) (lf 3359011))) (node (node (lf 1035927981128999046) (lf 1080990361923141639) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12249124497688531386436) (lf 9298240003512342544486) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909391) (lf 855787292823371790) (lf 909391) (lf 909391)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 688180) (lf 12416589993) (lf 12416589993)) (node (lf 13893197967) (lf 124809334849548) (lf 13893197967) (lf 13893197967)) (node (lf 1085498367919587504) (lf 7010483405318030360596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5033385995) (lf 12482723845) (lf 5033385995) (lf 5033385995)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210304249880) (lf 124807187529760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248985321) (lf 855787293628678170) (lf 17248985321) (lf 17248985321))) (node (node (lf 10256632912558071889926) (lf 1035927978779656246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548475) (lf 927841584434233398) (lf 1548475) (lf 1548475)) (node (lf 1892579) (lf 104466221916222) (lf 1892579) (lf 1892579)) (node (lf 3187075) (lf 828753596270444582) (lf 3187075) (lf 3187075))) (node (node (lf 14832607381) (lf 126450682986501) (lf 14832607381) (lf 14832607381)) (node (lf 127007486173379) (lf 9371981929517390020684) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 6493974566855176880140) (lf 811051) (lf 811051)) (node (lf 3178809) (lf 140750643232836) (lf 3178809) (lf 3178809)))) (node (node (node (lf 172037) (lf 3391851) (lf 172037) (lf 172037)) (node (lf 11476967565) (lf 126456051843126) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461164236816) (lf 1022408384810631188) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056437) (lf 990893083023835156) (lf 2056437) (lf 2056437))) (node (node (lf 1679501) (lf 14630838362) (lf 1679501) (lf 1679501)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569883) (lf 1022424878559035428) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 846773497706709024) (lf 2056315) (lf 2056315))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 12819316918) (lf 9372080996614564446262) (lf 12819316918) (lf 12819316918)) (node (lf 8707908163813707907236) (lf 17181409403) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244301) (lf 1153022671488221232) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1080990361923141716) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 140750105968652) (lf 1663147) (lf 1663147)) (node (lf 3457347) (lf 140750239694910) (lf 3457347) (lf 3457347)))) (node (node (node (lf 204807) (lf 3277175) (lf 204807) (lf 204807)) (node (lf 1062952877562298508) (lf 13690896460) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 64327403610133) (lf 1022407285433204758) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288604689) (lf 112155286732805) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1080976068271767604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698602703) (lf 91266109538342) (lf 14698602703) (lf 14698602703)) (node (lf 141304224719069) (lf 855771895499833376) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 1035940071326973957) (lf 1269787) (lf 1269787)) (node (lf 97322144410151951708749891) (lf 1144016568389894202) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076843046387410583718) (lf 124809335324742) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227927) (lf 1153029268558086192) (lf 3227927) (lf 3227927))) (node (node (lf 11342749859) (lf 1144037459110920199) (lf 11342749859) (lf 11342749859)) (node (lf 13758980291) (lf 9372081016405773746266) (lf 13758980291) (lf 13758980291)) (node (lf 2072813) (lf 1153006176531857422) (lf 2072813) (lf 2072813)) (node (lf 3408207) (lf 140752253927494) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 7583703057) (lf 138552290541646) (lf 7583703057) (lf 7583703057)) (node (lf 14564384919) (lf 124807187480602) (lf 14564384919) (lf 14564384919)) (node (lf 13798732086115580952630) (lf 140750106050582) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12013707411) (lf 131948911951877) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 1035951066443415604) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17248821469) (lf 1044959919931719728) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887615) (lf 990893084097576996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894363) (lf 1080977167783411717) (lf 12684894363) (lf 12684894363)) (node (lf 125907840311491) (lf 9298086866831360507980) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175145189) (lf 127558584336488) (lf 16175145189) (lf 16175145189)) (node (lf 3260709) (lf 1153025970560024632) (lf 3260709) (lf 3260709))) (node (node (lf 3288670247) (lf 1135033558995271782) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629957) (lf 16845865059) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1153029266276384782) (lf 17114718439) (lf 17114718439)) (lf 3211609))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 1135039056553410672) (lf 7046766629) (lf 7046766629)) (node (lf 1062970472097464460) (lf 1022399588180606988) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454063665) (lf 140752253468686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1384593) (lf 117656804573189) (lf 1384593) (lf 1384593)) (node (lf 3691421747) (lf 15301640276) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 1022435873004388378) (lf 14430036119) (lf 14430036119)) (node (lf 17114783975) (lf 140747555340310) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 138547525812276) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 1144039658134208564) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345474265) (lf 103366441852984) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249067261) (lf 140750106165284) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684845197) (lf 1144027563976278094) (lf 12684845197) (lf 12684845197)) (node (lf 1026932878448541828) (lf 8043744298613848326220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 846754804666581004) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309863) (lf 1153040264211398712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (node (lf 483371) (lf 16107044916) (lf 483371) (lf 483371)) (node (lf 53331750412365) (lf 1022405085873045518) (lf 53331750412365) (lf 53331750412365)) (node (lf 958563) (lf 7231862348601457147924) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 13691297868) (lf 13624270987) (lf 13624270987)) (node (lf 11363716796102272647188) (lf 139652607492186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 1022435873407041568) (lf 15101272217) (lf 15101272217)) (node (lf 16443449529) (lf 140747823775770) (lf 16443449529) (lf 16443449529))) (node (node (lf 819738705199775878) (lf 918836587491065914) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228341815) (lf 8265123229802647207990) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 124807858847814) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 140750106181670) (lf 3514795) (lf 3514795))) (node (node (lf 990895282853200012) (lf 131950455947348) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8486466157489772093574) (lf 1144027563506171982) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 1153011673955860492) (lf 2056429) (lf 2056429)) (node (lf 3359035) (lf 127555966140496) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3441009) (lf 1351813) (lf 1351813)) (node (lf 12685025421) (lf 113262180548666) (lf 12685025421) (lf 12685025421)) (node (lf 6107586627) (lf 1022421578950361108) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 140750106034196) (lf 2023651) (lf 2023651))) (node (node (lf 927820697673220230) (lf 15436144742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091735) (lf 1008906378532012084) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 124809335046180) (lf 16980353243) (lf 16980353243)) (node (lf 2072827) (lf 1153018272367902752) (lf 2072827) (lf 2072827))) (node (node (lf 10268893333) (lf 1144016568994218042) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044470) (lf 8412634134196832010298) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731273252903) (lf 140752723623998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 972880885416919088) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 1080983766396960858) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 9298167937122211463254) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 120955674951692) (lf 8389501029) (lf 8389501029)) (node (lf 3293509) (lf 891820483728162884) (lf 3293509) (lf 3293509)))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 3288653839) (lf 126457528238156) (lf 3288653839) (lf 3288653839)) (node (lf 12544308434414017740820) (lf 1022425977131155478) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 6789194535126662774806) (lf 7852433461) (lf 7852433461))) (node (node (lf 11879456911) (lf 8926167092) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 1080977167783411764) (lf 3825655861) (lf 3825655861)) (node (lf 123159933796558) (lf 140752723427366) (lf 123159933796558) (lf 123159933796558)) (node (lf 9445872513900345000124) (lf 1153030366995988512) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064576834265106) (lf 1080976069815566412) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 14161600707) (lf 9298140900131284402234) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 124809065988176) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244315) (lf 140749300170800) (lf 3244315) (lf 3244315))) (node (node (lf 3691323431) (lf 1080989263955099748) (lf 3691323431) (lf 3691323431)) (node (lf 13893197963) (lf 9371981940512506298464) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 7305658328797149446158) (lf 7584211023) (lf 7584211023)) (node (lf 3244369) (lf 140753058463824) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139599) (lf 1022413881831981068) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577312605488242360368) (lf 846759203250028564) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1646761) (lf 425989) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 17046683732) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 140752723329050) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 6493974574551758274586) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122323) (lf 139647037456436) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916399648923) (lf 8043618185729653817398) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214430691488) (lf 101161714188344) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 141304358904033) (lf 1044956070835716132) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12684894357) (lf 119855693643860) (lf 12684894357) (lf 12684894357)) (node (lf 98530627489893313900199942) (lf 8412724216084984234060) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 6051198665889813790732) (lf 893003) (lf 893003)) (node (lf 3375413) (lf 891817192441036862) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 112162400469046) (lf 1400971) (lf 1400971)) (node (lf 62128917192781) (lf 124804099866638) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 846773496901402644) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 688133) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 138553498501216) (lf 31339772796951) (lf 31339772796951)) (node (lf 1558312547387064346) (lf 140754333990944) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 15638143161) (lf 846766900636844064) (lf 15638143161) (lf 15638143161))) (node (node (lf 963870385950048390) (lf 981886982274367546) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 9298167919530025418806) (lf 8523341879) (lf 8523341879)) (node (lf 130307766132901) (lf 124809066807384) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 120957419782182) (lf 3211529) (lf 3211529))) (node (node (lf 6509830169) (lf 139646903238740) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 9371954909019137376334) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 792710505600253964) (lf 2056431) (lf 2056431)) (node (lf 3522875) (lf 127558114312296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (node (lf 15906349221) (lf 123157785346106) (lf 15906349221) (lf 15906349221)) (node (lf 14430134419) (lf 124804502519828) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 1153030366190682132) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669463) (lf 918836583665713204) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520908) (lf 1022413883576811558) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072701) (lf 990893083829141536) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 112159112200268) (lf 10805780629) (lf 10805780629)) (node (lf 3825606689) (lf 927843783457488954) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 1022435875822960708) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195157) (lf 855780691592855600) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275619) (lf 1026943867054456839) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 1153049057351761932) (lf 16980517101) (lf 16980517101)) (node (lf 3227975) (lf 1044942872669454404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 7449600039) (lf 13825114190) (lf 7449600039) (lf 7449600039)) (node (lf 65426780905495) (lf 140752723296278) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1153018271696814102) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079378060) (lf 117656804573236) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825639449) (lf 139646433132596) (lf 3825639449) (lf 3825639449)) (node (lf 139652608213198) (lf 124807187660848) (lf 139652608213198) (lf 139652608213198)) (node (lf 1720444884832141422) (lf 140752253616160) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12550627467) (lf 1144026464464650316) (lf 12550627467) (lf 12550627467)) (node (lf 55530505150531) (lf 9298167921729048674362) (lf 55530505150531) (lf 55530505150531)) (node (lf 13282128667113555558440) (lf 17181728848) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244321) (lf 1153049059767681072) (lf 3244321) (lf 3244321))) (node (node (lf 819747502366670982) (lf 1144039658134208519) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1679437) (lf 9371981942711529554020) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 990888684574605326) (lf 909415) (lf 909415)) (lf 3424597)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 12482723892) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 1022425976460066828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419314353) (lf 6493974571253223391252) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1812045835) (lf 12214255621) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1022413883174158368) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577798361) (lf 846773497304055834) (lf 16577798361) (lf 16577798361))) (node (node (lf 83418980840614172431630340) (lf 100061195714565) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150619963546) (lf 918834385179476022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 1044959920468590648) (lf 811075) (lf 811075)) (node (lf 17248952545) (lf 1153018272770555942) (lf 17248952545) (lf 17248952545))) (node (node (lf 14832607393) (lf 125353251864660) (lf 14832607393) (lf 14832607393)) (node (lf 118210990497987) (lf 8486529206778466173004) (lf 118210990497987) (lf 118210990497987)) (node (lf 909387) (lf 990873291277369356) (lf 909387) (lf 909387)) (node (lf 3408183) (lf 1044939579771912254) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025451) (lf 119858981978166) (lf 12685025451) (lf 12685025451)) (node (lf 101553310987325458780586000) (lf 1022401787740766228) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 990888684977258516) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 14630469637) (lf 1155211) (lf 1155211)) (node (lf 65424767508503) (lf 139653278580836) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832853195) (lf 103365099675684) (lf 14832853195) (lf 14832853195)) (node (lf 1108019664322756792) (lf 6494001599448057430048) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410071) (lf 1080966172666970117) (lf 3825410071) (lf 3825410071)) (node (lf 8523341883) (lf 9371981917422762115126) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 127558584074344) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326217) (lf 828759093828583472) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 1144034160575987796) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 1153022669072302092) (lf 1859755) (lf 1859755)) (node (lf 3473729) (lf 1153029269497610302) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000868) (lf 138550948364346) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 48933972369429) (lf 140752723279892) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 1153049057888632852) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 17046741118) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 112155823800372) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101255887) (lf 1130507971215212582) (lf 15101255887) (lf 15101255887)) (node (lf 208915598884972) (lf 103364831084576) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14563942553) (lf 1008918475643289676) (lf 14563942553) (lf 14563942553)) (node (lf 175925618933792) (lf 9298086856935755857978) (lf 175925618933792) (lf 175925618933792)) (node (lf 135805189808295) (lf 140754334285892) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 1153025970023153712) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 1135030260460388448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 9371972930014716657754) (lf 6107521091) (lf 6107521091)) (node (lf 15906676941) (lf 7305586271203111387150) (lf 15906676941) (lf 15906676941)) (node (lf 3375437) (lf 1044943972181082182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 125358150811726) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 828747000475746330) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 855787293360242710) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 125351036878855) (lf 1812127763) (lf 1812127763)) (node (lf 101717040758936) (lf 1026940568519524404) (lf 101717040758936) (lf 101717040758936)) (node (lf 193520556769312) (lf 124806381568048) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 8560081973902582349860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983751221386) (lf 1008919575154917454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97926681115941660810297348) (lf 8043708269816829296716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257893) (lf 1044959922616074328) (lf 15638257893) (lf 15638257893)) (node (lf 3457315) (lf 855785089639366712) (lf 3457315) (lf 3457315))) (node (node (lf 1035927981061849222) (lf 1135033558256893957) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386380) (lf 9372026979807314968678) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194343) (lf 103363623125006) (lf 16175194343) (lf 16175194343)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 14362001460) (lf 15637815465) (lf 15637815465)) (node (lf 16040714439) (lf 1044959917515800588) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731837104) (lf 720657309608706068) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 9597722763) (lf 12483338298) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 125358956118106) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1022421579755667488) (lf 15101272279) (lf 15101272279)) (node (lf 17248985305) (lf 140750106083354) (lf 17248985305) (lf 17248985305))) (node (node (lf 10256777027746147745798) (lf 1135007170716205110) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16980091067) (lf 9371873831031705026614) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 124807321976894) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 8560118003799113007142) (lf 3195139) (lf 3195139))) (node (node (lf 14832607373) (lf 126452763508820) (lf 14832607373) (lf 14832607373)) (node (lf 127008023109831) (lf 9372026965513663807564) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 720652911562194956) (lf 614443) (lf 614443)) (node (lf 3211577) (lf 108864268271686) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (node (lf 12684976269) (lf 131953610063926) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 855787293226024980) (lf 2007267) (lf 2007267))) (node (node (lf 1171471) (lf 15033171975) (lf 1171471) (lf 1171471)) (node (lf 105015777091763) (lf 139654083887216) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698504347) (lf 1022425978070679588) (lf 14698504347) (lf 14698504347)) (node (lf 1024123) (lf 7305703374689027883040) (lf 1024123) (lf 1024123))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 139650796044470) (lf 7600977394952135344186) (lf 139650796044470) (lf 139650796044470)) (node (lf 9003056068993060733092) (lf 17181925564) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260685) (lf 855787295105073200) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1026940570734198874) (lf 2885984291) (lf 2885984291)) (node (lf 7047159881) (lf 1135033558256894036) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 855760900383555596) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3178821) (lf 990910678028714046) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335879) (lf 3449251) (lf 335879) (lf 335879)) (node (lf 1062952877964951692) (lf 117661435084876) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 64327135043605) (lf 1022408384944848918) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1153009475603660822) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436088337) (lf 112155286732807) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 1144026463994478644) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114554583) (lf 124805710479398) (lf 17114554583) (lf 17114554583)) (node (lf 141304224653533) (lf 990896382364074016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 50031738707987) (lf 1035940073407561804) (lf 50031738707987) (lf 50031738707987)) (node (lf 13356277955) (lf 8265105217603160948794) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1044959921408114758) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277079) (lf 990900781484392496) (lf 3277079) (lf 3277079))) (node (node (lf 15369281699) (lf 1144037459715145824) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 8486529217773582450784) (lf 14698520779) (lf 14698520779)) (node (lf 1941709) (lf 720654011073822734) (lf 1941709) (lf 1941709)) (node (lf 3440975) (lf 1153049061244076102) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 139651802185806) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 1022421579353014298) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089207) (lf 855766397941694486) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 131950455947316) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 1080987063388209204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304993) (lf 140749300326448) (lf 15101304993) (lf 15101304993)) (node (lf 17249067199) (lf 8560118002699601379364) (lf 17249067199) (lf 17249067199))) (node (node (lf 14832378011) (lf 1080977169192976462) (lf 14832378011) (lf 14832378011)) (node (lf 125907840344261) (lf 9371873843126332932172) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 17181728988) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309861) (lf 1153029269094957112) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 1144040758115811430) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 124807724097604) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 1153030365788028942) (lf 16040911055) (lf 16040911055)) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p30952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c406f8d81225e1034272512f9ae21b2c2dc84cf03160fbc0cf8c911846101404b838501660d7c39d8d6310c60ebc3f28438a25b0db423049bf938226fc048512b80e20754894c77b0e5d414e02c904303e20bd400f9052968f44942bc858322422d1c8948d05224e0a041208ccd03f633a482982f5208544a60fe820319d241cc6664b478b5e2d1c30f47338e6604544208752a0ef1274038907710012d1e5a3819f1b012d1e8909125224e1abc6bd8d71077609dc2bc858305ca2ad435e85b90c06308c01d80db168e0e241f784072252197c1c286d506be219c6b1886900a61ed41ab814309e601c421e8b97972e1cc2894c3ef2252065c65751298776050c279849d087a1ffc5cbc85b0fcd2d1e6118d710d9216e436684051aae0fcc5cb8b4717360cac7fa90d4a24f35c42dc8049008610146ab8c2307e6256a892c5af0c31448e4f689f10121448632685af0c7a15f430d82410a75447e14080909feb3fd41a8511d82b20242368cffb0cbe163c368511b88960d9c1d0511985c60b6c080814b0251445e87d84c10b7e114c228822f045600da7ffc31d1ffd445614c82972179444e3d787bb1021444636486870bfa1c1237ac6c30de9443e07681b88fef217c3fb510d8f761eba3cdc79b2217212c41646f586561bd2884c39f0ab11bc643987a70d821bc431882fca20f40bc432508b8d8a0c9c8455105888a12b2881c38d1ac144064348816a127145484950ff8ce217ac37750fd81ce031a87dc5b50ca61302859c38d0a911cae39590b2a1f3158c30550f787b6100287ac3c9012142fe3668fef06323fc414b8299217d1d8e4308762a1e71dc4878d07700e13fbe36685bd046208cc7f747a390261e8a877c5d10c3120fe2f286ee8b4320fc2d050ed8ba643661f290d88e4b1c9443350a38d860f4c2e590a2a1d3177c87450eb845a0c74874c0bd04b5439e43a8806a1671b0c25884af0b2e42ca872c6c10de9438e2f886f4a0371b3480d481b8bf64152395c6bf10e621dc395872510ca202487147278e4e206a871c4b1095e163c31486d0a1c3040409750df8bca0ce2239c48f08e51e2e83f878aa1bb201c39588430c19436e2f983398d8219d419c86f0a1b317ec2df43e787ce0f8c01b50d78d821b4484d90d58d8219c42f586f08a9b14542a650d38a3a17fc1cf868b0abd43461ed90a6a19f172c36dc65f0db5433610a820f0a7520ee395883b0b41432e2d0886510ea20ea864c51d0a4207c2407c727101d429636690a4a18f172c862c6c121861b443dcc8650e56201c43987b8a1870f542f886c10c4a18a4377902b095943064348808a17f0fac1f48036a17b0f841ee8036a1771bbc815d02b101142e60558369021200da85bc5df063a423285ad09910f142ce31786eea163147c2908036a15f19cc37747d990961f62856c60b2157219c43488448e3b1c743a180c0a1533fcc42150a78bbe4152852c3210dd5428e43b8725101221cc39588650da218a425650a18bca427e36086f0a13b146c2ec9054a13741fc439509990be20aa84bc22704e1425618e8312907b20f42d05093871a1532848c0eb0505423e2d0880d109620fa846c0bd04b9422e14782fca113110423846ef8d821bba842d085100d421e439908590ea1f5a841c22704f209c2840c80720ff21d4432507d90961e3283dc0f9023141e602c81eea0ef2104399507586be0e8a2a7c0590a9e07c2839c047041e070c0f15071858e0bda837c059042207ba836c74f02d3218c3b6416782d200340b3506b81fe03f432c406380ce018c04b80b0a0d3049c3478128a0cf141430f447b88ea11ec32c5065a0ca3aec1068ec4a0cb08241058ed0a0c7042425e8454a0c301140a88090a09f154c1e2904ea0bf14742aa85bea0bb016411581f0a0b741542df86cb02ed4166108820f04ad106e20d83650741415e20d8feca0ab1b3411685be80030044000845b06e5413e02c904ea0a701641098090a0a30f7c2df504f83e600d41d2504d80b60f140484ef19de2181c775504b8dfe388a824c51d0d921a1c32c477b90c61dea822c20f2089411e0aa81b8a08b01640e181f2a087016410881f4a0830044002800100e20e3c39687cb90c21f2a81fc72b207b219436c503b845a09740c48318a0731b1c2ea866d0dc940de2c586d910ca1cac3d3884f05fa167431c458b8b16164431c82fd206b214c42f87aaa067021425450318882123c238502f90ea1e9a816d01109e940ae3928876a0531b0419b85f3044e1bd48068300a04f0b9c1a950258a2617241b88469053e14b2811c80708860dc439587ed08c1408636385dd064619a4372501f891e13d280ec51b0a71406e18a83170c8616ac37550198eba216c3a350178d1e196280ac6cb07be13023dcc6c10be20f54377862f09591ca639487b8a0270f1c35850119fe62052807c6d70b220bf2804c6c1201d400e36090090e56219480187a90e4a21dc807c6f30dea18942c486d2a0070bfc3159002a01b21dc805c8690f51402636087a710e60bfc31886f2a00f0a2417e5005884e13d2801c3010b221b4a800c6c1100e2024395872510ca21dc36885890ddd3ffe11683169ffb0a441a2483d90d220f27fdc6c31ff3110c2564ff786be0f0433583849feb1ecc7f9c87510e53fc6260865706313fbe260845108a600da7f6c3650751) (ReplayFast.packedGroup 6 0x39342bc86d90d7a44a449a46d99c9a0c9446785c70cc206ec86b86bd1cae17e489386d9046e187a36cc01b00fa01cc06285f90ac20c940e885c70a26198435f8045008600e402382590b7e09dc89781a30db221b44328867109621d443488250f4e1ed4294913f228624c46cc8dd32096394c06b83f3009a06bc1da8b46926344e41448930a2870a7c1a8513f896e006c01084db09920fb289cc931044e0bf2897c01d003612fc0bb5127808a010c00e801b0356068425c81769caf171c33086bf2252250a726c8cf1c9a149c48a8277064a171c02286610d7e449c72b5129844e0a2417e903fa07e1e9a726c91504ee0c942e380450092198435f8e4d224f1b4c14f912590e21ca41a85035905627fa78dc45b227d360614d86589ae307a41738f1a9ac70a1c17382ba9aaf1b1411382fd04ea41f43d64ce9a06a18e2666c1fb19c92e5e89c8070968f01c489c80b492bf0c7449e46bd8086011c11686bc924f17e438249158086011c30d85b304b120ae2fb8618901317dc2ad47b3a05e1eca403c5fb0c311f7e4038875102a13d23b9d08507e91d0e341849f0d6114e628d85388e6320ac42f87de8a7319ac2be85388d7b0c7412e41bb83761af402180490b72101439889688d7b06ec0218049224a15e42b08b470d921af42dc86cd0b8e197420287430e62257c493832b21ad1d0e32e85c70a2625bc4d783710db23524294473b90962092398cd711aae0fcc611471d809a1c72328c85b0e6201c2327c7eb03661ec43b94645887618f65cb80708377193c31e8645224e44942c285af0c3e2d1c4048915228215e43018d71195e1cec35787430122128c0a6815318b233a46b183af007a31c40278d1b028235c406f85af0c3e19440dd8d81199a081414f8ff980e244a40e94d81848234fa6bdc52b0da63526411885f10d533a61d280350ca3346c36486510c8a1b340f882df067e1ffe1a58d488e87346c0a08d7101be021407580e7184630d404a804d01821d0c430876b225e06ca39dcd710c7a19148a08caf01be1ad46bd83bb028613cc21d87e70fc61f9442d886110c61ffc3a1873b093a126c2358ce9074a0d7c6ab804106e2116c62c8d8120c2066c0738c23186a02540594ce99ac6014c2368c710296024407580e7184630d404a80c08c9f18f43229127224a16142d7861f168e202448a91410af2180c2068d71195e037c8a186b51af60eec0a184f30c9e0e9c6748d6301ce014c0489061029631647fc8c708c9f35c46bd83bb081a193c322846b09361ffc42d87e7087a4514674848b01ce451e0a58090a28b41d46ab83f3184636040cf8d3ea287450c251809101ce11e46745143881a1b2c36483a719d2039c04884a709c92cbe597849aa28344d448c86b49ff303cc236849b023e1fee3fd875990c21d624bac4a7012124660aa8ff8922b16bc2e385b900aa016c21289150d5e2464674897490a321a4428863899d335c46b18411186925d6327805700b6191424589751af611b46b1491980ae31c248ac5b900aa16bc02d842500b2015c36586c90ca2191416f891518e2246415a8d1a9233016467449159232245486289228e671ccc0384b1383662c4c3ae513fa27e04543fe874f90c61d3a89fc3b7093944f603880b1227320b4397513781e6047a404c5af1012187a85ac14d024d05a60b4873aa0a719c433c8b3c857b0af443c8cd790be1e625e3c66510a7217c42986389773216c3ff4b6790c21d0a597c7ff1627216c3b74809a24a15e42c28b47224e1b2432286cd0c7a202435a8b2f16ce0bd4589833f1a912c4e195832f16251bde33885eb09160e2c37b90b50a912d9e2c285790c8a18f435a8b2f0ac2144c35e864f0c8a16e42d786cd05020244826805700aa24fc4fe8907091610942f586710662089c14489bb130a0bf4859910b0f592cbe3648a13223e1b245fc86cd16ea021417a9053167a0cfc1948cd692771b2436584e89013202436486cd16ea0ca489e4809a2722022416c8630e75202636586cd101244fc5b34809a24a1abc2bc85850ac22d1c28991270d7a194432286cd10122dbc5f285eb0ce224ec251814d178e2ee4222866306561bdc43d88791096217c41688530a9618e40f2828f05be2cba49dc9d7223d202689286af0af2161489386bd0ca219142dc85af0d9a202489a893b195e44be89b8d3e927744942bc86cd0b5e16e432286510d7a2d1c3578809227e24ec8938585226a148c36586c90c06128c272840d1ae232bc6c080df225e34fa89fc6c90d9a0cac89ec3431a9144d60ab8ff981da0242404c05700aa016402d893f13fa0b7c21285eb0ce2247c4c2833507aa1bdc43b886910123fe44d54cd783d2335a898c57d0c31449e2d785830c312d1e5a38d3ea24305643594b478c8a18f45a386b5226244840ab8caea24344c431e8645168e1acc2c18585224232bc2dc85af0c3e35c489380ed0122413402a8d63084a30d42088978a26318f43228b470d66160c35a8d1b028244c46b880df227a127c89a513da27212a289dc38d12f144e627d8d80a26f35c406f8d1b028218f432286b30b061ad427891359b021b2c26784a907de067c0ce818b08d611f46118c59192231c401d809701ea013c059811f22671cec431875aa26318f43228b470d66160c35a91210c0601fc25384a302a6316401e86cb0d92)) (q (ReplayFast.packedGroup 6 0x1cd200cc84100311f1642087c48f0b21043c2477d90821df239fc8410e7d1fa642088348e9321043a447d190821fa23e7c8410fa11c8642d87208f87216c3e1475d90b61d723a8c85b0ea11eee42d87ce8f2b1eec3ca47f9903a1fe23f9c81d0fe51f6e40e87da8b43212c2d0435d90960d720e0c84b0381208e42588488f23217c3c847ef90be1fba3e4c85f10451ec63d887c890271ec441c48058f6220123f5c7b10fd51f563d887d48f83204c41b478790261e1a3bfc8130efd1c7e431871e8f7b218c3e0476590c61d9238dc8610e351e0643087808cfb217433e463990b218e23bbc8570c711dd642a86388e6f213c31c435d8f7a0d720e0c77703811cd63ba81c080e31cdc038472f8e6a01c2396c72f00e11c8e396807080331c8c00c47218e42006238fc71f003145261b885c90cc60fe4057825d039a14b2871c6c121c50bf636282fc860b1b1418242ff8d8a0bfa181c6c506051b5e35f86d689631b0c25844ad8d8612b2257c6c3095d12ce36184b28a57144c295452d8a2614b283fc05b20fd42d602b90b48f4f1b243d349278d92249a87ec05521f9202628e8808922b174448a50eb8bbe43aa0ddc6c70375446e02d911a9fff1b347ff506980ae41a22a7c2110a9d45161079078a19b146c866507b808a41ea83ac05b20e9438602b90e0a0af016c82b441b80b6106a827c215209d07c602c81f083e701640f941f780b207da1d2c05b07490ea602d83a88747016c1d143a180b60e821d3c05b074d3fb602d8fec8e0b1b2438241f580b207d218dc6cd0635130636584c08dcf1b1c37341cb8a42072a1b5c51f06d5032e02a80ca8abf14742af412980ae04a2095c057025504be02b812e825b015c09640c980aa0322062c0550189031e02a80c68233011408c412780ae049a29dc51b0a7514fe28d853e8abb14742ae455b8a3a156a2acc51d0ab1078e02381e2870701241c1438180920e021c3c049070d0e160248384871301241c443138d9a0c4a18ac6cd06290c5e366831686331b3418c453d8a3614f22a0c51b0a811bae36386ea8dd31b1c37446e58d8e1b92371c6c70dc535c60238d708a73173429c50fb8d9643ea864c05921913fde0248ff68e371c6c00c51438a0612a221dc40d087544fe06280a52273029c2df4367874a147c1b38658a25f16dc11982310cb244a6226844f006d449e76d8fa909e63eb278dc13f00823c6a884cf131e6a0ad473451019db63dd41a78f4ca12b00cc01583ec8a9717ac2a5507f86ca0e8a833c63f0c8e1ac272bc66b0a3614ec35982191cad412e335857d0d6140fe34185fb0a3a15e4884503d8a4216dc0f182589bf70f442138416979719c43398bca9b4f37ec1338f2a8d770bd46d346b98d7218ec35d50358a1e25d62528974a00f05340a586b49e1b192c3218e578d621acc715c15905ed369e17980909af71a142c282f30d6535c603c802703c5278602b805905c524d635f903e926714542f78679126524762e3865d044e0cdc48e4867a202219a499c1e90a9524762f9891b8d7e41fa439c87510e64352488c65d0b8e20ce35f903c8f6b19743d4c5c70da71afc36946d98a3a1b623d3c67f124d1af67838e47053e3dd2010c891119e1af40108647009214e40dd87a7124e1ea44a183291cae27b23d4c3311a8d1e9e01085b7008e010c35e88cf04b209dc33086bf009214e4022832518ae332c14f83510f6a21a443387a90da61e342e389328f330f547fd41ef8086011c12e402180422242039c67b206d008646780490a7201cc00f8081004207bc36c879910661bb403f808105ee0cfc33083310f4e0b9c7be483380fe020417b866106621e9c173831d1ee91e9e48d891d0b8e435a3ccc0730102007c01081ef0db201fc17b88cf03761af43cc8921067e27fc1968d708f3319fc49383250cc21afc36a88650f3221d448e89350f4e1ebe113908a8dab1afc36a479990d6219442f88750f321e9c3c689110cf207a46b1478d844e401a36cc5790d022022010c8cf0d7e012429c86850db2008435e87af12660cc43c647af835a233c2e386610d7e010c0238331212a1b4c432886710ea21a43d387b506aa09dc12c88330446401c49a402183761a1436c8021009214e43d789ec8043209401047af83761b6435e87af004301fc03e80450086007400d8021009217e40dc84d520ce13fc26d8177081606a41f688c3846e16fa3d7c8cf0d7a412a36cc0490a721b64461478d8be6012429c822705120bf43d687af10961eec3c6887f21aa27842bc8809106624c60f2827704e124562fd861e906715e42fb861a904b0cec49346d9919e1b6449883310b8e144c33086bf008a010c01c80470092180c84a8eb51e1a38ac6d386d30276035c4368867109621a441287b50a5615841dc891504ee0d441768571106620dc42d88130e7a1cd4058800500e124c60dd88cf0d7a1a144988927209524c619288cf0db21af472b85c70a26198435f89310ac235ea498c5f90c311b6646781bb0db21a1449385c70cc21afc8938931206a15e44ff8935066217cc113907f8da61bc683f86f0a06b012481a8331225140d649390349c9b39347cb51299f8a149c7db47e190961f82893c685124e171c33089312096425619890d6a097250c1948e569c9b149c7c64931852208b484a46d9919e171c33086bf064a) (ReplayFast.packedGroup 6 0x101a959c7d50ec14ac622d835b06e54abe1988329065a2c52956c37325571ec43a052a9a42a12a2953c2831ecd4a96047808b095148560459214a5374a6c08a47458e8a20b405852a38506087410f86b8a543087414151bb898a46ea94fc3c5074d4a762d185b1080d4a6e3d88756a4b703d492d529984ae4a5e0c982588e3b026c38e5295833a066c12e50ad8b8642b2949c3b30ca14a460478282a51f170c946c6610da54a2e2d485bd04ad0b86102803f009e04dc87842d985c2192c16c5289827e03cc2368120a50f11e425444098bbe1022942d10b0ee94a0e0838658a50303cc08a527f838e078a93ec53303c549ee93281d2a4f319ac29d42c3859e0b0c32c527785a6196293ac535070949ce07a8114814b029406352718eb649be3a78114a4db0034059526b81e649a608a874d24cf1d6442452658efe1d52931c35f123215dc1c2525d812a4972930c5d90b7e08f429d521f8226487c08f525d818249743a2476781ee059408f875d0ecd497e2988384a4bb20b4059525b812e02c40b287630e71496604f925781c6031a92ac6550c8e0b7a929c62d0c6a494684f900da01a0bf2927c21703c542b685686d2a49b0a1c17382a2a4971a1416d524981da411a923c135247e03dc3a3875d023d43d602490f48c8b0eec27980df0c8949161ed924389924692674cce90f1918c631882fca48303dc08e523f8136030291ec03d008200fc713523b877635b291cc2c7025948de39787c10ae548d604280c4a467089c13a491987822462918c1bd03a548be1c28400a45b197486b522b8092010c2025229a1ca404427c5227845a0c5a912c44108c9488e0a4812c8193039406452218226487e3a7875aa43b0a1c8ef521b840e43c290cc315062e192c2d98704a3eb17248fa52178e7e1d4a90ac0850505484e1e983f88ff71fec24c52118cd21ac2897d12f0625483e2ee831f0dc948360808128a41718bc2cb84aca41308b418e831296ab21f4437900896932d542138b48a40f1a2419d8704a40b0cf438252038bba1b92900c2910cb14676246919ca3ff17fc345839f0ab147f62f990e4a3f7197c36a51f9852607c28f3c33b05221a248f38704a3ef110c25751f586e214b2573cadd084e2b9a8f9c31d045a177c82a8655063147c610b828288330f542fa8418a3df0f9c2df51ed8da6426c37951eb8d1619628ccc66b233147a62cd84aca3cf16cc18d818b0625479604f8036a3c71a042af51e1828e049a3cdc79b0575477e28a867910a547761198316a3b715842ad51d987fa16fa8ebc6610da94756328874688e7110423951d38b7a096a8e8c14d0259473e3ca8638a39b0f6c27351cb842607d28e4c63b0c861c142d98312a2df0c748b751c7849e16fa8e2c149024d470e2ec8540a383175c1c251bf8cbe452c8408868a37b05cc85f51bb87be46928dcc173235d46de2ee83230dd546d62208460a36719cc24786f3202213da8d8c22d062546be1ef84c5098146b632f848f0daa219c27b463d8c7a10e28d5c65d0da546a626686eaa34f02940655001888640028ccc681233146962ef80bd080d468e369909b0ddd467e3338852a003197c2c69001095a21dc8cf51a18da61624377519f8b2e1bba8cec5610d61466e2b0838b0ab146662bb9190a32f203c25751918ab215742d190cd232241e28cad09b0da5464e3f9886ea323070c29d518f86be0e8288bd14b084e445c43742ffa20e0bfa8c6c5c9091e198c220918b86e211841fa87d90fe11fe63fc8776a31317f434383c307961562371c4cb0dc5461e10a9078a30b054417b5183a18212b28c0c3730f6201c28bfc5d50cda1b8a8bec85708490dfe2eb837f203945ee4288876a2ab17548aa517986e240ea8bbc0a3018945d608091738296049a882c669220945c61108586a2df08b418c516d843a0bda8b5c4710fee202a8b4c2010ca1459e88c84b0a2cb028c065500f8b92403a81dd03b10d1458e43b90c110d14586740846d1f81457e264850e8b1b4304392858ca2bb0dc424784410cc611828adc71f0e89456609091578eb21c8a8aac66d2039454e26586e6a2a3028c063514f8a5211843f98826a29b131c371514b8b961b4a89fd0810da944de2e590b32233420436951178e4e13d2882c5db099a1b8a859c445211b0f4c25650718cd21aca831c21f0b0d40f61ea84aca07711843f7880aa06f439c7fd50258b96435a807c3710a513fc607380c892330d7c1d24875901e12b2434c3d31ff51bde36086f690c700ec5a348618d96445a42fc6cd2075217635f903690b71afc80748598cca409242bc055227d215628d903c8da3278488c458d8d7e1b422c5c58d0b15213e33b90b290971b347f8454b8a2a152a412c6c910491e36362878c9093013c89b4841843a246241cc6c3220920de0a59070906b177c8464001876e0002410c47520c50c0636283008a53144c2944113807a044a2a4c5150a91076601f81d883ab00fc0ea41d7807e075a0e9c03f03a50dd6020837486e701041b9437780820dda058c03b016102ce01d80b2816b00ec05a4121809e048208fc04f023d0476027811c822f00f408b40c1809a03020f5c05103d50de6020837883b700fc0ed4115807a04521c8c05307210e4e0298392871f014c1c7439580a60e52379c6c10de5207643488208e6f21d439b473590ea))) (q (q (ReplayFast.packedGroup 6 0xb406352f78696347a82cd05903e1491e677834f1a1148c660c84f31835350e6a284f31a8545ee05190b0a25703449234cb9990e13cc6424acb8b6e4e1a288d3890bba18fc19186e50e0e1c4438985b70dd61334263938f0a224dc412e4ac980ae016492a4ac3884e23d622192f68a23146c28f8387271e16dc0f786530caa062405b819b048645bc895939111ea42c40858511043a052c9b282f691eb146c28f838711d623e447f88f526862382288cc450276015c85880f102261d4c3be93950a223334669923119711446288851b0a3a1aa4561936b15a22bec5818afd15d62bd43628335051e435433a8663088645ea561c51b0a3e0e1c5648ac515962b0c9a18ac6a72b1954323939386860b6a9c8c6550b6e07bc329851d0a42016482c81f32162042c9b2c12509d144ae12185b703de194c32a851d0a424db410e86ab225601640f982cb26c94db69b68d08a257090c895538f8b6e07bc32386530caa146c290863f04b6095c0c480b703364d4c9a281e31ae21adc047808b216212a423e810aa7134e242ee83230c7e1bac2db8195270d4e363038ca4a71730e409f8ca6a7130c8c64e538784ba4dc412d538581c232929c1c3f301b602d29c0c13326ff03cc08e537d8e7a06bc32853698a4e32e29b2c10b21614d769b28d53076a35b2666d369199a3322895d35d1a6e32e46228d2319a634ac9b493650276149c02881bd01be44aa9bdc143027631429bcc0e326ef027c062537581ae4dce04b80b0a6e3146c290924e81a703840698c2ea6df0ad4562536d988a0a7c65c536b9a5613cc6975369840e08046585367808200fc65e5365877a0ee46a65363837a3fe29b0c0d701be30629afc3ff070d4d7601e804118914d6e073828299fb35b42798d76999f333c67e81fd19c9333e1058201199d4cce1e19332a6b331442798c4ea6af03d478d4cfb9ad6181c67d4c3580fa30d29aac0d7012e02c40b4c16903654d4e28d852126494d466888d0d07e630429a7c52719414d3609a811ea6971f143af4c6780a6013c633534999524d1e6b584f31ae94d1628d85210436078a8a7c5c906e2453a9a1c42f06e235329a0cd5508b635e299fcca108b6329a99ec445095d4cee140861ea673146c28f8384a66f146c28e917120c64c6a99ac7c10e5d4cce28e851f08f20e92998cd791ade13cc656532f8ac6360a68bccc918aa0a7c68b532d8a3614745dd8bc30ac62f02995c51b0a3a01ec03c8586a65332d42938d0ca64f32a468a834f19f54c9610c81e2a63b3264649829f18714c6e6568d19069e340298cc21103e14c4e28d851d011a022c2c34c35810e03b4074885498670c8c47bc66d0dd505b60b8816d006d1fee17b82ab0ff60482244c04f09123762474d0730aab176480e448980a237ac2aa82cb1be612240298dff20f6374c4748e051fee19ac3518dfd20e623dc70448e9a0f6374c0288deb0aaa0b2c6f9848911d2116c6198dfc91d301446f588e9053e378c3359072986712240298ff71bfd15560298dff090e15524ccc35f0709155624480511bd6014c6ff904f1c1230cc7028999011a023c095803101f215540f94999986638140298dff00a237ac8278e0913324c7409549998912014c6ff8033006203e41d285559ba6014c6ff80511bd6155431d8ff70cd64c4c6fe8de308b6149c4cc4c3380a637fc0288deb209e3824244814d025603e47fb86a70cd6374c6fe8df320e623de6f1829f0a4e23da244c0511bd6014c6ff8c35186612240a6848107864c640958033259a155c1d2531980ae0b5c16982cb0d66154c1b34489a63237840288deb00a637fc98d927700a237ac0298dff186a30cc8e280330062040c0f98489011e0e9298dc051263637aa991c5fb05054c660298dff186a30cc99184892632014c6ff805124ee37aa244c48509121962991c0511bd64c8c0298dff05a6072493b81f2a647084410993219be20d3c6f9531f8eda1d3c089531980a237ac0298dff2636413c98c931d82961ae298dc2d705961ad298cc12b209e00c435c9317842607ca93bc5530aae1ac2834d06924ee049a83dc14720f54c561368f12a627078c839821b0ab54c4614b823106254c3e2af91870ab14c362ef825ca61703ac20253098d2a1a8432c50bf82e6131485f530781ca45da982c03103c54c0e334920ea60317dc2bc8618a5ff1d243b446238d0a0b72310c6230b461882427c515109d4bf60a48128a5f7195c25a84bd1fde0c6a97cc6d3210240f297bc7df20794bd6143867b0e6d4bce0189078a5e33b0476e83491d994bbe0a5812ca5db12f485f52018d0a4802975c3d1082548063669200a5d3427c2cc82fc90570a4418945758aea20aa973c5a10ee9473e9268287239d4b9639d880ca0270e241e49012a5c70f241c452e1901e21bc36b52df8f660d4296ec68d0cb14b6e0e19078a5b30f7c1f48382903b207442252d782e646be22591aea5ab16140108090a5a7040c08286978d461a5c32c52d1853e074a967c12b259b041408186588e971f543a552cb805a4b2607280c4a58f4adc39152c5829a120409452c388b603cc08b52c18b4616c4202440ba3c6161a201c40b0b52100a327c0df0c9e10da95fc29305ed4af614b823106314aee2ec853aa5731dbc0d952b78eb204722a8c03b01b61c8a23fc55108fe0e9295ac5ab0b7a) (ReplayFast.packedGroup 6 0x9400e93ff1e860f0c2408091036e12a29ffc1011d2e1d547a58f4502ae4ff4717803d059a009400e803327fe3d041e393ad012236ac06680972526505639e80b307de0e029ffc05302023a5c1de803d059a50646d58b97812e036c5cb93b0a7fb38bc099813f027a39a47a38f3527e733bc679934b8d364ff23d1c40d0822031c6f647559c5e00943aa87a3027604fc75e934b1e8d4f660a4815522114c7e23693651e851e8e3aa8e2f00661e8c98f8f4727af116c7a08f4907924f1298fc025263d1e8e3aa80250f463d1c98fd34b27b11e8e0788e2f022a1d5c40287a3093a0eec7a247a38f4638bc16680f1263e1d547a481b1032a3af23aace2f283e36aca0b8e2f1b561d549ff83ef0f4603c41668733075600cc9eb93f2a7ff1e8c07881150ea61cfc6778cf30166025c74b8109020e4ffca05c6971e8d4ffe07882cd263f4ed47a247558f4638bc16680330eaa3d1c09f845b1e820f241c083ef1e8a036c1dd88628f47013ca0e8e688eab4c7c77a8e2f19de33cc3aa92d31cd11d561e582cd01e200c408d81330d5e3cd414f81130ea61d543d182f10556505488487fb05c23d0c1d78f44a6970f2c96e425f88b64fd41ff8f4084ab09542d5825ea63f38bc98f8e69269600cc6778cf324ea4ffc7a0534b9c5e4c7c734941f283a502c75e934b059a03c4a0d542381b65086a0c8daaa83f04fc09e8f470d5e3cd2a0ec0310066014c028941f1e863c4c09283c50aa60e92a05c033281650747a2541f80a601447a187fb1e25507671793fb283a3d1a9fdc0df027603c422d93faa83b4c7ca09ce6919de33cc96953ff88b64b4c7a3534ba6964f5c7a0531fa6963d0498f93d7876a3d1211ec23d0b7d4c7e98f8f4326963d041e28e2f0266013c01e82cd004a4f5ca098085019a1c8c32887590e7a1abc9ff8ebd275a03946d58f45276637b2a09c133009e00f4166801d209a50743af941321e150760ab8ebd02b24ffe078811b269a047423582ab209e44229ebd31f1e864d2c7a08e2f0266013c08d82cd01e200747a3845b27ae4ffc826815b28371ccca089419832a3d22a08d4171b554ffe22d8133009e0b3407880cd0e654f5e099804f059a03c4399801d019a41340aa9410a63f38bc01993d7263e3d1c9ff940aa82f036c7a253ff826603c4018835b08b6078c29183770f7e1d649d2531fa7ae4c7c155811b00621abc9ff54158556046c012801d00620334048815927ff41e488453d7875a4d2c7a0531f9c5e04cc01e931f1e8e0f2c35793ff1e9213ec254815727ad504e0ab94119d7a500606f8f44a7ff0f2c02782cd01e2009400e846b02421d7c87880cd09460242959d2b307254d2e0199274a63f00c4019940b2696148c0f142cd859a3cd40ff8f1303f200c498f81f0a697116c1ad928926960dda98fc2cd1e6a081477a820d1e9600c40fc857703c54b760ab93aca4fb00c483c81f1052a4b72937c49924de1ff2166c2cd0d563d323fdc55303e50b3616681f900623d2c10094008a634c7c0d942cd8056009400e8031006633bc679829527fe3bd40fd82071e263d2c16685310aa6502489486a50cb114c69ff8ef503f63c4c16682071e960a54155927d1cd201bc03581f901e233bc6798f4305ea1a94357906b1e8e38bc23687fb2512116c3ad8f41105a019c0198cef19e60f241c283810a620fbc32c81091d2e3d24a07c3ff27d236aaa06c3c907094ffe34293fea81749d47a05409878a0e929ffccf319de0a549ff8659006207e433581e2a7ff0aac0848e9727fe500ea018f46a80f15540f154038d5a3d329ffc06b24fa39a4078811d0eb21dac3ad882d00ce3d249ff8ebd036613cc7a253ff80c606546d5527d83f233bc679940327fe3cd416582cf1e2608040fd8f4b24fa3bd29ffd40319de33cc0ff8205041a3c4c77a8f4b05ae4ffaa01c1f928063cd4a02c14b05ed500e0fc803103fe500683c8f12a7ff14cc96653fd8d4e4b329fdc4f320d949f6018927d25994fe60f98f12a7ef025405853f588b64fce1c08f40a7e30d7c1e08380a7df0f1c25453ed83223d229d8c0db27614fae2828f4ca7d3025c05953d382764f4a9f3c3af071d2c4e09a8b13023d4f960ab93e381ca06e29bfc4ab09cd49c6099927126fd4f8610982f6a7bf0f1c04853dd812a033c06053dba59a04a23d3c70b0f4d4f6635793d78d5244029eac3c307414f4e079906c85930b2415f8658a7a3086c82648d791b2235c048529380a64a4a9e7c01d004a02429e6c1c705354f2e00d802301214f261b08382a78f2144414854ca78b0ffc1c053c38d061a041d253c18bfe156a9dfc13b24e54ef623e93aea77714d41c15275879249d29dcc41101814ede16a906e8e6700f439953b5807a04fc1dd8732a76702549d8c3f301654cee2e9933aa75f053490653ad808603a404853ab8ed21cfc05953a986521e327fac675065e0b9c7fa909ea74f0d8c1c348078b9a201a9d2c46d023d4e8e07a829f022514ce2999072a743053423e8128a73f01441d985470e5e1e1c0f5539d806a00c41c2808d02314e6e0448087070a4e6601a81e2a72f00fc09c804f077e486a241c483020a04a29cac10121694e461d383a9011200bc063538f88420e82819c08920654e260fd81bd03ad4e1e2109150a4d704cc935506d836641b408a5365878210848c7534383e2)) (q (ReplayFast.packedGroup 6 0x4f041d2410982124a0a083c75508d6000c047803308da3d0c1d0841f074a041c10982212786156a2abc09524cd041e79a875508da3d0c0198003011e11ac7a283bb059a013c15b931f1d2e03ec717803d21e21d7c3a9810702120e9408d80f119de33cc08e9109041e155c77a8659053e4b0c7fb8f40a63f1d542368f430066000c047846b07423d141dd938f1bda103415b804f02360b34078923f0e8e1d74328811d007e3bd410c820f2211499e06780b28eab3d143aa8133026e04e47178f351e8e33cc6778cf08ff3175c29d47558ff238bc3aa93ed1d791fe601e804f00060b3401987f90efa499c2a190f11e820ef47a58215043608847898ef51e6a06f414f81d70a465032933c0db1b561d54a0c8ebc8eab013c1668033026a1d5474b8109020e03ec717803d1e8a037c23f92668ff31d7c42447bb9e8e1a5c7a547559e8a013c09a80f1269a1d7c3ad882d0006023c166803301be3d242a18f41278a36aca0883808a8701041da90f08007000c7a242af881a0e8200ec40d247d000e3fc8ebd055e03e473480fb1d2e03fc07e82cd01e200cc06f847f251236ac2a180411e82000c071801d1e8e13cc589846b263d0076012801d02a64f7a001c54300064fec7a58033055e03f407f847f0ff23af406f80f91cd204d407d8e9701e200c46f6940b1e864ee420887470f761d741c887550239502e2a180411e8200cc1e083810a8601047a082cd055e03ec74b80f91cd21fe475e803301fa03fc23f92891b560ffc7a4454380660abc07e80ff08fe1fe475e80df01f239a409a80fb1d2e013c16680f10e4643c45b387590ee2047c23585431e8650746f6923f081a0e841e1940b1e8d507615780f91cd21fe475e8135009e00cc07e80ff08fe037c16687230a863d0c07d8e97251236ac012801d01c650747a38153283f0f0c048541d859a0abc07c8e690ff23af401980fd01fe11fc09a804f01be43c43b8940b89e606ca2a1c2af01f239a407887f91d7a04d407d8e970eb204741558b670f964fec7a582cd006603f407f847f251236ac06f8025003a00c49d285431e8e054c9dc8ded01c602441e38f4106b64ff61c8840d24b14ee604d93b8a7f700cc15780fd01fe11fc3fc8ebd01be03e47348135009e0b340788cef19e64ff4391875927f63d0c9d2940aa7fb00cc020803f1e8249d477a53fb878a03c416682af01f63a5c07c8e690ff23af401980fd01fe11fc9448dab01be04d4012803116ce1d6408e811f055611ac3fd83a122121034830923f01c637b223fc3ab077a0ebc7a5847f1e854a2601d80df026a013c934c72d24bf20b49ba447f99de33cc1da83bb1e823d1c92f847f0cb133c634d86a720d51fe69f682ae8eab0aac2a142af9e8a0abc93481490ff23d1c717928908b63d043aa8053009a3d0c6f683c101ca4f3a3aace2f055e040474b92690ff23d1c9448cf10eaa3d2c1df93fd007a0b34019872d105a4fec04480e927ea36aca08c3ef27d14fee717802b055e040474b92690ff23d1c944845b1e823d249fe87551e960efc1668cf1007a1c8c5b38149004a00740488195078236ac7a1809727724f660628deca5130abc934814919e21d547a587f91e8e0efc9fe8e2f059a03c4012801d0e660454029804d000a1d4c7a18ded0e7e039404883c11e824ec4a10526999e20abc3aa8f4b0ff23d1c9fe8e2f1d7a3d1493493fb1e8149a627980f120da13cc01e82cd24d20f047a19293257149a67a484f302023a5c01993f504be0fbc6d5809702d305a40594e2b8a0a06e2678cf4501be036ca108ebc88bb116c7a08f490782097ca0842af8eaa3d2c3fc8f47077e4ff471782cd01e239a402782af1e82116c399926908da3d0c15bcf4501b603546d58ded08424962157ce690eaa3d2c3fc8f47077e4ff471782b7055e3af41df82b7009e00f41668f4501be13cc22bd0f11002126a15bc04f007a0b34078803308d611b47a183c1074238ac20686510e663d143f3848f27ea0fbc21b42afa8424a247a183c11cd2013c3aa8f4b0ff23d1c1df93fd1c5e00f416680f100660abc79a8155279e0334072872d0e6637b4416941c855f3d0c1e083bf007a0b34078803319e233b4937845d08ae0e142918f45009e036c2a8872f0eb21f04090856f0ae60abc15a82b70bc64f1a944ce69009e1d547a587f91e8e0efc9fe8e2f059a4f6494487591e9206546d585511e894fe63ea8070a7b300c4155907927b1499e9338722a7b30aac88493d905ed150e2a1854727f150769fa8095275b0fbc0594e2ba71e3d1406a8dec8ff31d547a58f45077a4eb475e80df1c563d0c1e1848d27fa38bc01e82cd006611e41d0840d0ff239a40808e97084237b402691d5247d1fe606f803d059a03c46788ced009e1c8c87887330eb21d4c0898667023e0474220867b08e20a1c3fc541ba1e21dc40d94e2b9e8a33bc6798e2b1cd2505e7a693ff8d3e1a4c9664e2b80a61d547a583b31c5e00f49fe82cd275a3af406f87230eb203c408e82ab00a60b343aa8f4b07664ff4717803d21e21d4c078811305ce38ac79a53ada7fa1d547a58e2f059a009400e81571e8a0ef49ff8e69009e450c7a19417275a02446d580cd01ca15446f68b67082202540605417878e3d04a11803d059a4a4c39e8f49032a05fc6d58e97012e4ec28a1c3c302ae11e48a153ff82ae) (ReplayFast.packedGroup 6 0xef4941543f82a60462a1ec21303e150ee2b18bf8a2fb16cc2db85bd22f950e60a68128a86f110c259543586d21152a19c32d148550c60178454a85f1c345605183a15e11148c18876a85b174c30f49318bee18744988808a85703e409454298cea3fcc817909f0b32422a295c5c70cba14aa47bc5e911ed10261ef80bd0811509e1ef90a6a84b174ca11c22d04ad5086386941d8cfe1c12a0cc6d310ca40bc1958675211616648ca457f90ca16642bf5417845a20aaa09c3c5074143e613c90f8a82317bc2b188f6a81f130c8de481b8ba60f9440d540b82e64c361488318a49f177c986924f04b5500e90a8283023206dc0d5516787a6459a8cad195213d500694691070f194fee148916ea78f14549e352d58b064b52897c6cd225d1bde28a86f6a7af16e49eb526f827e49ba9cfc201273d41b609d906ca4c3146c9304645828619121b3c05b06cd0de61da8378a19b0efc86651b58cbe46d247bc5c311ed2c4e07b8b12a4fb432493e53f5826a06ca976c4b525d9494e2c99252a077110c81d51798cc645e242ac5a510a94e8e09e93a2a77303549dc53f381b202ca9d2c13927494ece06a93b2a7db04d49aa534381ce4d0a9f5c13b02294976067925ca5630ec495852d1840a4b42931c3c924c5070628c81c08e6b146439a435d8a2e0d7298fc5d7263d442610d9108a7770f249dd47fb842a1fea9e2c3c7278930d62d28c34986717546194acb8b4a2b2a9efc1510231213e2f6884e8aeb17342ba5239829648e22a5c6710a952126099884890430d8c41048258d122092244c04d091126661e08998a7b30f1c99c518f8782463a0ddc5a7037545160e19144a0eb0f0483a53d7821202ac0bb53c384f24b7a9a5c279224a4a3a991c33b1055445685e911502d60c6298fc4cd18654b7e19492df27514c0e19186e8a587443443886d48aff40bc17e437f8afe0dfa95bc71126054aae8898302a50316242c89250a23b189436a4797843a447215dc8510f2e0aea3fcc3810ff20e121bcc0db07e60de495580b4a4f71a2c2ae5271811e023483c80310255499e02781390ca107560de81d4a273023c0449322814b039c06380a5227147063408558a21314d40f150cd841a3d2e0a286509e93174c30e4f4780821f0c328800b06e53d0e07391769e8320b42ab4f358b4616cc12b4f13815602a42df4ef587de4fc275ed0cd03e13a5e2fd83db0ba216fa0bac175006d39a62e583d307e938be8b790551b5705bc0b590b099e7039c42b4cef87a20fd2578d0ab0c1923de13c860a8f47190432486b48f3b17a413a47558baa23da23fc87f21c911760ef81ca872b470420342cd81ca454215bc5f70c390abe079927084bf04cc9404251890e04a2083c14b058e049a001ccef19e6041c7348003282e3d1a001c2b708d61d540838e6901f238bc01e81011d2e000c04782cd006611fc12893f5091e3d141f78f4904be36ac06d93e90e7a1d0432887eb00a610dc1578f4284a31d540838e6901f238bc001808b010e0b3407882511e86014c39994011d7a06e40838e6904a23d0c3aa805301f238bc07882cd0e6650049f58ebc84a31d540838e6901f238bc16680f104a20e546f6804d0e650e560198003011e0adc235938e84a3000c043802b1e8a03549ec423d84a208f215bc755020e39a407c8e2f007a000c16680f1072a3d0c23f87a31e96085410d82211e263bd479a8051053e117408b8753056e43c222ec0030f463d2c10a8f1300a20e547a1879d1e8e11fc3aa81071cd203e4717803d02023a5c04782cd006611749eb93f50e5a36ac1f787bb905a4fa23d1c3951e8611fc3aa81071cd203e4717803d02023a5c001808f059a03c401987a31e8e2bc47a087bb041e3c4c028926f08ba4fd439683ef1e9220b4a0747bb95e23d043d18f47072a3d0c23f8755020e39a407c8e2f007a040474b8003011e0b340198ef50f7611749fa83ef1e920ffc6d593e90e7a1d4432893a300a23cd41098f128f771e8c7a3847f0eaa041c73480f90f7638ba578c1071cd21e8c7a380f91c5e116c23f87550f7703c493747a38ac20e547a181071cd203e47178003011e00cc6778cf327e6120479a83a1074a4f0c2ff92cd0ab63fdc335820f1e823bd4293829f15e111fe0838e6902060414019847f1e891e760839412872b041c7348103020a33bc679839507620ecc3dd4395820e39a407c8e2f0eaa000c1ca8f13041e3bd41098f3502023a5c9d1808700561e740838e6901f238bc3a687cb00060e5478982131e6a083c77a829f071e005c93343958006021c01593d90006021c01583950f3b1e8c7a24395820e39a4029875501f238bc01e82cd072a005c3ce838e872b041c73480f91c5e000c88483950a8e3d2c10d82211dea3cd414f92678eaa041c73480f91c5e0b34078927b022544260838e6900a61d5407c8e2f007a0b343cec7cb0e4603547a24755820e39a407c8e2f19de33cc09f813d1e8e4d2c79a410799de33cc0838133026e04e47178f3519e23d1a083c1071e8e1d543498f4c8eab499c79a8003020e3d1c08d82cd01e233bc6798755042a086c35191091dea41ac717829f05e24adc3ce5283a66a15ba3aad2670eaa11ac001808f0116041c7a392830eaa499c2358003011e022c0838f470d3e12a42819100a5071acc28084a8a4cf041ca01441f8742)))) (q (q (q (ReplayFast.packedGroup 6 0x171430654f58bca1822975c42725d547be2fd91eea8331f541c84b7b885a10bc5bd4ad5885e2b528b1d163213d494e929941882d30fcc0b454198be2427a19ac28f066a5062a79c235048a16fa942c0fb287d24ce28a9285126515ee2bd868b0bee0e642ac47778a260dc43bb54f1948e47fc52954ef828e04aa8cad281232953b61138934a3d7089c2e3893497bf14748f54b9197be0dc45c854e9804a53a249ac93505f953ae2e186d2a9d301dc08c54e7843a41828d4c5db235153961cd836aa32340749f89190a3d7112c8f553e7a7f24f9a8cdc3d10c12466c20954e3844e537280dc321203553862f290aea3d31b0c377887923d221daa57c68d295d537e14482a6a4a30cdc2f9822724a1214e429880b095933ce6798424a9bb17d41e8883aa94f0f54a5354db8d125366382860109cd535e2d9825a8a9b17ac2a64409898a1022840d08123ed53562e085a0a9a706940d580a102ed4d0e1089342a9a303940634ae395c62b6aa3fc29102e645ba149c29328fd400e195900287d316f41f483eb03de00da571caff08522b8a80dc173098e406c37f86e70c82190c0b984c7063216f4260542b828e50aa1cfc39f0d1617fc98754cf86621bcaa66d1630de542ee85d8868a997203c43451e990a643048f454c98bf6187231cc6c10c7150669409418a5d317942e19194a4a740ac81e4639a4a618e4429910d10f24ba2929c59d24a5531e194833116e14b0e961878ca98b3eb47ce845b1c8d530e1e49338a98309740e19058a97f3bbc7c5834f1ed94a4604492909fdf05cc7f74073888201caa5ec3db080952ee1ed91a496d70dc45b554b98b962e3aa4bc0f30266525a8abd157023d52de18f91b0a96b055c0dc5323845a4c8aa59c5fd0ab1512e13c944aa9630f1c1c4549d84f217a430654558ac247fa8bcc44322f1500e1c693c6a1e702e40d550dd84f217a486e41118e2e044285bc3df080d409e36a879510e107760d9805121e504460ee870d28aa04445b98b0b0cbe2fde36a8bdb90ca40bc9d440738d7e0c9c14780728a7740bca19411182221c340ee8a0914165272088c1dd28aa1c3432f8b0b0daa2194817853b28aa197c38681dd16161b544358111173e2f6c14884c9045a0c74875916f106a085c0b5940297b71e4459d924d039a08b485b4111a8aa1c340ee865f0b961b4c432902f1616044429dd3a916e50446a2a81dd0e1a2f6c32f85cb0da62194873945302ba04441928ffe822351540ee870d16162f6c32f85cb0da62194873945302ba13c49fd865f0b961b4c43290e728a621c4394886b0f2221b43ec83d308861afc59d9027050e0b9c92691df06a20a940e68bf701ba044429d81b317e21db41b8882d26ea0fe2a57c5ff0ab152ae0a19354a953197c35f94a5888251eaa19c59d0c6a0bf20eec1dd065251542e181dd0e1a5004515471da49a0d440e6827704b107760ee870d14b1077638e81dc9e733d4c79c47e38a4e0dd238ec70d064a0c74a0b943283bb1c340ee945509fa170c38e8b6909a652a45ac834329491c7632f86d310ca439c4348ffb169a0f3c8d241dd8fc6141427e870d03ba08b418e817310964af40d3916f07be0fac1f48043053225c401b41dd8fc6141427e870d045a0c7438e89cd13962e348d290eb017a516c41a9115034e03ec0ee94028e3b5154278871c8fc7515438687e30522197c2e186d310ca439c43494ab22dd1f8ea2a865f0b861b4c43290e710d2141427e94550e1a0c743f1817322de069414c8045023201dca0747e38cbe170c36988710e521f8aa56c37119dd52ae0b98aa68fc72cb413c835105ce2be238ec65f0b861b4c436907d10ca439c13c85e9104623dc30691f7077a1e647fd859f04ea035421b871d0fc552a6a468b4ca94f17d42d054a588523eeaa48d23f02825242a51c05900b6157aa50c5bd04b1527e17c833ca90f0f4c1fb4f53a90e3d4aa4ec31d281d526e0e181f08a7b176429e54998ed606ca0b4c09701ae05a276fc349069e3b7aa4bd2210239525607a81128a6303d409d8530a92700f40208466a9230ef48ea548f843e0a0aa46c3df248551ee28a947a9b0300cc01a8d808f271fcc3c9548b885233ba40ec6630b8a2074807460586e2198c28983d30b8a1cec3ec85a1201e18141fa548984b20f7493a548786963b0a180c329044e0c02a42d10b109d520e2fb8f488eef11843f98776a903112c32c547f852a00daa3ec38508054aae9559452a8f719dc42951dba0fa208c138860b03ca476aa3cc4c928c702f494e4305888617a411386c50b8a514ca31862d0c6a0c12a3bc5fd0d0e156aa3ac0fb023151ce9e18a28860b1b14405881110a644342ce8304a8e30f1c1c0546387a6518aa37c5a90b7a0972a18d43102ed51b6023804304a92e662e285c1173151ae1ed8406a8d30ca452b5467806605daa32c10902ed41462e89050a8c7423ca2954558e1a5152a30c101020d517e13c8abca8bb0a44904545b899202f40d55459957607a452054578a2a19e40f482baa8a3198c1b8945128a7110ca2954558e262b028a4c73b0fb24522a29c3d30965500e8489402903b20743055451a5ca14b2a27c361070d51361e38384a89717a430554498aee511e340855aa88b0d841c05443868a0c52a20c0710fd610da29dc66b0aee466429d853f07820d7c2eb8380a507) (ReplayFast.packedGroup 6 0x2e9c3588713022214745e28aef17824a3c436882328212e9e3568ba71b051aee17986470caa193428d851d0c7e2fbc5dd81111b06419c252849f06ce35842a390c919cd159e14482a2817356c405c4457987e116c67a40b98f9202e498986af2b5a115c0dc933088af1f2428e851b01724d4c8b883c926ce0f141d586af0ac22afc2db85a517c627745f38b030b82178c6bc8ccb1ac207442888beb251e34ec43688230c1609dc13e825908ae064c656445782860d3422b8d4708da0b1c63740b9957e146c28e80b917c64cbc5f340b98f92360c8338abf0a3a146c5d38bef0ace2c1c4f889ed26a6332c103848d0a222fcc947866110d61fbc05c86bb09422f24996844129520a7423240b98a3627bc0668c35195a35bc0d7842f10c602e46104ba7a6a6332c29393d91aa91f26323863f2b524c4c5d395ad0f921ad41e595b303724cdaad9c6470c7e1ad4281931a8f931f2427e95b18a221c623e4c5110f9156b628d851d26b7022404385868f931c649ad87190a3656a45d38111177615842db85a52b5a1f2429581cd04ae0964ad7c193264d56b643587b4a6b704445e24ba78a3a146cad48abf0c8e16b42da85a50c7e087c831935b078a0f241e584250d6a144438c84fd080204445c28ba7085235aa87dc16d21f556ae3038d00ab53191c31f85110d661adc2808718a48f491c64e4cfb99f635f29c6ccab271a325a5e1c1111785569e66385271aa156962da851b0b4a147c2038386a4d3328460a8c8101ae04ec93455a38b6e16949a98256ab431ad41e59062a2f704048bd559f8796161aacec1112659566e0888718a423127c90855998b8643127f4ceef1fd213cc7f255979eda3f0c1a68eeeab2b09e47b650178526405aac9c5830b0a0242ac8c07b00ee12a2ac7c5fb00b601541ed8424aa13171c87f85632a1221eaac6c5fd0d0e528aac5c5fb0b5218628e0c57923814f4602393d0ab13084c83c4d638cea0cbc6b15587930225fc01b515ba2b603028f0c0f923c1507e02d941eab0b05cc7ff47778cc61ddaab4c14b241939167cd8e4508b63eaaa0cd41900e1246e2f9891aa3bb03148bb91dca9ab55a443d519f8512198449a50938cee424a31cc4410ce618e2865c443233d217628994d48a771b14369886d10ca14ecaaf46358a26171c86587b48c5b18cc313862d0c6a2172ab5d3a92a3e512a806d56b10c9246e48d95850c564032ac2d09f0c4a246a8d5c5c92355504e407887d10224434ab143658abe156c1b29412ab07439c7f984b1095e165c317909ea12717b48495581842a0b62abfc2e71ee955f6196934a8143028401b522d8b8e48b2a40c6cb29011536885854ca32b18dc31786290aff0cac94091950afe1b4aabdc42f0b8a52729b1c05126c555462e382272aa1249e3878926aaf317e4877530f8bee4c3aabbc5ef0a91538e36294e2aae755cc20055758b8e4be2ab9c19f080955b6ab6900e84eb17a42b4804d04e955c67ae85271df155be1088282a36b0dc48679193236955360f2954caadb3524867556b9fe6436aaa4c2050a5540ae3cc902b2a9155a639d900eaacf2194ab2d02f1fe6558e1958630aac317cc19890e4aab7426c87245298bf6174c30c89150ac208e4aad85288db7171c36d5225891e4892318d0e50de61664318555f844e529aaaec08d0371556e1b69516aab31104aac4f0188860dc42334e4d9c9a3c02910c0f302664882aacc48f08c1555e1e984430b920dc436085132a8a21a48bc880d10161cec3ec85a10fde403c1fc83f50bd6119c10383bd01b604fc2b847738b820dc41e98869085e1dcaaaac67320011e2e2f290e484eb089c13c87b50f1609d2aa9c42d0db6219c80f5505a42a443a855d0ab229548ce2b195048ad309e42f486bf0b82144c19482270f6a21b4432887120fa208c2d0902f0e52425c919949d28960c041a88355040203542078569247e05048ea55518d7e144ca53886d0f694be622192f8866b19d419a554f8b861b6aaa6c277212d552e26480bd2a1f177ca8755498be21bbaaa3c86d104623da8c6c42707a2463299ac5f9226115c699a8570aa8b21a497291f4aa870f0c1d255418b9618bc3129119211954fe8518b550de6203c317908ca2631734898553d9e265192855d0ab293945362e787110cd24532a9dc427203d0f661eb83d92a4d54e621685c309ea219c3694e578afa395aa9bc717209554d63cc880f2a6721f4a98c33121c554be872858d10ed4d8e0fd9362aa5b04b40938683259954ae1e3804900aa039c3cb55299ed638e422d8f5c9efb0d347be41178ea6045a907d20f0c8648227f7d50b098e3fbaa93c0190ed2058aa92c5e7215948261a29208aa47111481e55218a5635243da551f90461eb2a8ec0f30e65546e1e985a0aa330ee43f150518d9641425efc6cb17bd47d633191f48a9b19c42a655178ba252f2807c663201d2e662e18b98aa2b071c992550b898e0c840b983190c86542c42552c780a24b1aa89c5c92a1954462ee9302a9671a1ca59550f880e100c94e83dd281a43baa86c37119df109c677550b8b521baaa84c8232a0d1ebe88387aeaa0f179c2168608aa0b178c304550386da15848aa5501a1ce1e6290fc13301e6487aa7fc22705f90bfe17f86d48dd3132c374435f86be0e0aa7ec5fb084953ee319908ca9f310b430654f7885e)) (q (ReplayFast.packedGroup 6 0x318a4ffc51d0a4200e40fb89ff067e33540f480b91a160b9c58449ff8caa45bc28e8521007207dc4ff8cd50616334a4ffc0390a3a322c0f489ff1b5502e601c932d017119163228d588ae715cc65140b9a67202e24f7c9ef077e0ef46b349efa47635da322cd6d0a8e337a2b9cc950a8e32aa1d1c3ef070d0a96046933881734d4c5f880b905ca00e42d6851b0b4a0e8c59a8573021a4614583821d050e186c3888bf30cc2409c152457398aa1ab462a80390a360e8c59a851d17de27bc83080b9199a4d9c672864517e2180c5dd811117c630ec65f92431802314422f84591aea1b845f991fb0ae621ac41891df0ef60a1c5e6524388b6125c62992370362065c61c4cbf987631246a7813f1aa248dc0d88197194130ee1dc83bf1a9d2f365e68c3b2712338422d8c3c979b32f49c48cd88747315428e8645007241841ab9243230a0e8c65f85470c8e194c3568bc102224cbc5f38d4f091e2f34a02848aa48716b42d280b917e2087430e50618a3a148498b43a397e2315438b8c5500723394322929520c2490c1d1932d811a023c17b43a38a3a147c1d284dd0745490e26795a6a0c316d42d29572997f352c2938cbe99cb4d4c830924319ca191428d910303360634ad38ca9268e2f8a830cce50c8a4d4c830932ca65f149c61dccc508b630ea996c51b17764da469152d5982a306c22d8c04a4872fc438b8c5499cb1ab462acbf10172490a322c0b91b061ab496a85b70b4a086410e8257017235dc6a985b70b4a087410c8259017219140cc8c548c8b02e41098ce50072147432252d58172354c6bb80390a3a14840f98ce505ee02e401c851d02a23154322c45b0c894a563888bf09917248c0f48a0297e34d4c5f88c8b2b3a56c2645cc8b017234da645cbf101724a54370818b033a1c6435684f12b3a354c6bb8c8b26ae315294acbf10172144438c959d1af9355699f8c389a03360c6aa852719952fc65f8851d0072148410e81f30172146c6c18d551996339c2938bef03d22cd25f8c0b90a36360c6aa8ccb1a02149c13c8bf0817300e411080b926260bda881c5b70b4a0972830cd2f1a46116c622445788ae33e2717cc5726ae323a664d35718e926f62db8655252902e635586af0172191c2d685b50ca6147402b805500b6280c212848b1312440c4de40b98d56147401c8521044207cc6738221007202e44a3c08505ed02e628e80390b06088483080b90c8b2f040f48b2281731aac357851b0a3e503466440398a22251c05c85ad0b4a191401c82470c3900e601c8d368c8b251c32280b90b5a1694355861f0172160c17a822101d6235a664d34118ad251e05c86451c5e4d4c99782e50b6e169412c8277128e33245ba92df1619251e32280390172191c2d685b50ca6169428e86af25aa015c02a805b121e280c4a3842509164ea44c489bd290a1eb2664ce2f0c8a16942db9353017200e412e8259186a307c6648ccd24861ab46bb932d028604fc655818f18a94cb601c8d771ada0eec06d8ce500a200ec32282e526c6218c33085cb26594cbe2db85a50502096296ac2f50d564b52717c31d0b6e19142d2935304b932ce63a8c79069e31ca322ccb31c5e491c322819f264d19163228e2f223f16dc2d282589c5f00e405c8e2f223d4a5e05b825c9c5f0c7432a8647017219141238c35272532ce28e852119664c64717511f9a6e185c69d4e2f9592191c2d685b50b6e19542d282db223e0d0c0f78e2ea23f05f49fd83429967191465990fb8b4a16dc12b4cb38c8a046a658c21503e12f26043808b037127b60ab86b4911b08141048cb28c8b191c31f8645268a1ada322c0b90b5a169432293710c3919160238ac90c8e16b42d2863f0b061614354933b0c3e02448039170823716dc2d292968073046c05c86470c7e158401c86b30e2e1adc56485ad0b4a18748b8814d111a27844f693d90c8927b60238217223d19162d685a50ac202e430e86030a3a148498c93290ac24d74155910f0c89278628e851f09020e92446c6470ac200e431f86b70b5a169405c861d22e2053408d86b30e2e180c155851d0a4202241d583c707864c640dc937126521916106936721f605041ab80510c8a330c65f80df0a8e15c2322c527037a35346a580df273d0d5e658852719b1046e05c86470c7e158401c86b30e2e1adc560851b06ae12845dd8bc90b5a16942b080b90c3a45c408d851d0a362fbc33b8be323f621ac3fb847286af00e428d80b90c8e18fc2b086b70b5a169430e9171029a0d5a2b2c51d0a424c621abc27f0502448a01cc5610b4a02e42d6861d04ee0b9456080b90c0616d428d85a50a3a278499780490072223401089ed13fe1c5c35685650f6a276c915886d10e226bc4b787d90e520dc4a8983571a9e19146a649e18c8e195428d89f113c20c94892d1250f694cbe28d8ab715820b942d685b50caa16942e3865d1c5e4cb652c82770da621c4394832906a14a566d58318a48716b42d28618a2e31474290931924a943ee9a78c929ac34dac64e4c6f833e56ba61ac5b70b4a096413f90c8974f50ec5f947c984364f441e5840a8d77148428f90fa8173146c28e87c901721aec8b886af0d564d4c1e48d791aaa35bc2da8ba724862e1469d83f31afe067c6104ba78b6e169422d8d7f252a315a371c5a50c7e1b8a35dc7c901722afc323863f0d76) (ReplayFast.packedGroup 6 0x300c60780e72541348e0d98012997f319c009814305ca001c024851b0a3e4ce41c3807b07fe4d8465e872d00e220b43f584371ab230649f48c850166155c8208c2f08da45ec6344cbd807e00ec65e4c67990232fc6334cfda6be4d8260fc0070a3626640098d6d01be33f40a189ef1abe014c68f8c1f0076506a68fc007054a345e28d851f26bd343607a87329a13313c0c28c84985730ac00346458026001c06b8cb90c8a025c01d851b0a3e4a4c39e8d1e99eb088487a4cbd98164d4c608426980ae09a2655c34f1a2532860a1813518d53206029805119b5319601580c495cb32846ae450b98ca001a152cc81000d034e0a08d128027001c572801301a603941528e2a81a7004c57280d3000e30c42858cbc8027034c003851b0a3e309ca06801293ff146c28e89fe802732ac67a8c93040e00fc65283bd1a124f646538d17192e038400992671a19004e0098c730e7a32a428d851f26be0e1c60483ef012e4fca68bc51f194a345c06d8c090a364d7c6544d1799ea324c2b28c951a124f646538013195632941de8207007e015402485210a3e345c604809f006e03c407c8c5b02724b1c15582b5193208748c24d17992a01446398cab194a0ef46498207007e146c28f80971a2e1cb44168d1fa75a0e1a68bd3d9194e04e4686d07b18b534266558ca5077a30e49bc8c0901b63424686813d027e3264a958ca69a1b33d46498565192a01446558207007e146c28f872d105a3d0c63983a327d134269bc911f19eb4d4c67a4c818b6a3202572c00727b2001ca61906681a7001c28d851f01a62b94a0693d91a1214148334d09800e32f699c851f0a36503404493d90c8e18fc82386b69917140ca5a4ae58a3a103483a8ca308223292069c0070a36034c64589991945191628d89991ab1034e0038cbd194a034c0c681912b49034ea618d6d07660e2c62785b50b5a02fc212851d0a42034c98c86451a1234449b88cc3053e2b92684c0ed0a36147c1c38d6b0992411a069c03d1ada013405f8cf701a6082c9ec8d67027e194439e851b0a3e0e1c6b583ef07fe155c60c4cf5a7b23396323863f0d6d3366099951c99a70ec47a54cbf8596418265ec007075e322c65494c301aa146c28f9339070e0fbc1ff8c09012a02cc3a087eb0872180c948938c9917322c0034ca19aea11b46364c9f8882119a645c51b0a3e322c1c395a5032e132499c808d0b6e443c8744c8b8b6a0654640d1a518cb146c28f838698c71bfc2754c5596ce4ee2624cd832b5635ba615c51b133130562828d6e97ff05249064be380ae04040504b39823e1d8459ac80509352cce06b8b129647191c32989e180ae016c2454007800e35421d2c05523c9001e0038c49033a348a134c0f9216103ee07c93a08027015407d4009905a4dca003c00716463434104820519ea4dc465e40079646343409e800718ca03cc0098c1504d2044c631800884d32c8c686829f197a09346914013800e3194079804f1a9a2c8c686813d17fe16b428d85a501b60024089829f197a4dc4839934519ea336492a8d5326ba187428882b50c0e218c5998b3907e209a41308634801303cc0278d4d1646343409e803d0a3a147c3a687530eb243c41d5935d075e352c1d2846b02420aac15a8be319b1001e6a68b231a1a04f401e89e100121d4c62a800718560134396877b166a32f414f81130026074a050c5210a3e010c0504b35800e30ac9b88cf50a3641cc1338cd8800f353462a80090ea6278402b8b231a1a04f401e851b191633d40038cbd008e45ec6409073268a348c66c8d53049a2b3460a882d1669001e00487531a9a31544f08b231a1a04f401e829f0226001c0098ff899172c8c6869371197a4e8c7a18c808013318c01e8d4d13c22c8c686813d21e20024002877d0e7e354496880b1197a30549b88195033e491a4f0c3ab07760ebc4f08d4e98df05f412d4c3b881a0e3a59ac0d926e52c8e61d8cd9166a33d41338c2b26f22c8a491c0f512452cd659182471a452c8e01e8c3b19b24d4c65e81fb166a01445918d2324d2062c6a84c639a9a315606d80df182a32840c98d229877084c8644bbb85564e0259bc46b10912cd66a683bb26ba1abc6a74b239a46065c6a84acd80a20804396400f801e02c24f0c9e11a9527fe10f86170b0d248e09d811290b316dc2d2929681734bdc684403980720cb405c452b864e296201cc039148502e605c8d3b017200e46a3831d067d02e601c851d13fe2cdc28d8b3510b215842888b3d0b8e1ed44368823017209dc30b8bbb167502e62db85a50072146c4ff8b350a222cf442c856112461ed4436873b0a56073412c80b918dd248e42c803913fe31542b080390a3a2cdc28d8b350cba54840e690fb04ee185c59d89218bc642b242cc859007227fc4908923137a00e419f8d1e90b300e44ff8acd0a3a2cdc28d8b351876158c59d8711167a00e44ff851d166e146c59a85631676191c05c863f0d6e12343da886b0fde21b439d85ad0b6a169430e8277224a4f64ab98b1b10b22c8a61dc03913fe30ec62ac511167930ee01c89ff0a362cd469b87b510da1cec29581cd187600e405c8d17159930ee0ce8d7c9803350c64f4bf18c8e146c28e863f2b421aca5f7d29120c503ee02285210a3e028c07d803697c714742908bcd842a07ca5ddc5e30c152c266858cd5056a))) (q (q (ReplayFast.packedGroup 6 0x20443688650fc2208c30686090ac2011420a8c2d07165374a59826103e237a2022c4290b8a011400f8047010209ac131826729ba33746a08c4d198241e4162829f1a1d22e62de8404913f227c453c1ef00422824448807d01020a0c45348b383163db2453c1ef1256283c9478865205e4ea46278942913f24ac467808309c61384448928f10ca40bc8738021116622e49d490b3113e265c45340838042232203fc29f1d5900860f78021129e242a010c92b03de008449e8a0e8043012429c81ef00fe01f40218081010619844a79123135e171c010896f0ba2545c4c392f91396206e1ef8404804307bc040807f00fa020c02485392246171c01c866112561b4c2e9886d10ca00843ec902f0e2e4ea44ed89432a2646fc4c3881b1395253e495893d8e16321a495c07d01020c8ca36892d0505240ea8990850f31239e26587132a2114fe1648f0d0cb107be03e808103de0a0c495853e8f6f19a438991528a7f1edc0f7807d0086011c04088e705063be429f8da291cf239c0f7827914091ede47381ef140a09e449e88e703de281403e8045008e01240408283066238e4481829f06a2303c3db89e910461704ab88c3a927b24f429fc8e703de2814376807d01020a0c38c82790a7e01240228e331c6e38d41f984c912d114fe47381ef140a09e4376871900fa020414188e7009226a429f894f08b613f47ad495f965e06ca4a7c0491eb23da4264896907e63d8a29fc043008e012435485070d3e14fc20189e912d20dc47ad493d91ce07bc50286ed00fa0114021804901020a0c38c82791b2236b44d4845b1b62141c6d94931851249420f7c94f11ce24b4a3685d3004207bc30b8931045a24f2498c92d11ce240c11383370be6239c14493a924a21eb4337867120fa24c44fc492d8b9e19a4496494f8be6239c1918331129e240c3c6847fa21a11fa4a7c8e712bd24be14f8e38925b1c44372492b864651b2473c94f0c06239c4cb88e7129e170c48d892d133e0f7c1ed892f190624aa4cfc8e70bbe48aa4cbc07d0086011c04085df045a0a0c12c48e78662239a4c7d4eb10ca3fcc3c548e7914e253c4c788770e4a433c94788e6931f1e2c4a7491b866e246a4a7cc75131e253c2e58c6b0da5263e33088e6929f31d44d2894f066201244c785c70a72265a4c7c8e70cc247b402180492a2e19c44b9899f2802431428e85f7125a509c4c74c978bee4702643c5d30041246e113891a934b31d44d24c838cbe4be263ad1fb18d72194634cff32ac131460f48d62989f0c74a364bc7850e2f1a625c87b104653d261dc5e50c15300e2e78c02986f1b8428387189863504c8464c2f9eba0fcc6da4c0f808e01246074c2b851e24d2612c6632aad307e0278cd89837013c8ac462f8c5e20fa5e3c513178d30662e186d6982f172c8b340738cbe01ca60ac65f0b864be2608c5c32aa5303e33591c29817177c12c4c07871a4222602c663229d300e3889302968f170c86b4ac58e2648424f7c215078a154c2c3435f87820d7a499d2d110b349949d146dba1fe426c36d43a58cf224ca0a7c14f0a160e940c6819b19510e960a783a502f6142c42c89ee874b053c28586530caa042c1d289ef0ca61954085814f032a2b141d2819518612b1606a8d6a93df309c06a8ca490b3053c06686530caa0e948bb810a8fd74e1464b43a58086148428f83a4829f21644f787eb01b2036c28580cd000e32946348cf71ace159466f90471a2245c415a81b9029e313c9b8845b19860a7c56248598fd6036c2858ca502ae27bc42c4357800e0db4293835726520ad462e49ef8fd6036c2858c1519491fae3f5850b181230640708c0f0aca30345a389ef09fe30725a3cc05180e001c1b6815502ae4dc4608917125aa302c14f936e93df142c6048859819a06e23f5c50b1812064460e450b8a164d823ddd2b31091142e06f850b048e34aa034c06900ce1f042b7464586b60e3a285c0dd01be33da1d1d21727d10a961d790f080270ecc8784007800e4f6400394c3002509a666782431999004e0098ce504d2004c0fc90c884d34d4c666401399ca001c15289ef0026012428d851f0746359c285935f26a6306c0c28c87251231ac134819d10b1142e1d18c2b1ab6142c0098d6701be35dc9bd8c51007a4a4c60b450b800e146c4cc8ce505ca347c65e83a31836004c6b380df13de319c28583ef0c8a321c9be93e88c8b0a944f783a31a3e306c67282e5197a319c28583ef0026359c06f818526f62d1a1d1c013074606c400983a319ca001c4f78c2b18ce307c0a1851b0a3e1eec01e872d00e220b43a787d5070e001c1528c2b002613cc6ac84f102860124323865307de0ffc60c86450166155c25c800d002230bc9f5805522f6123c2458c3b09cd1eee00983a309e6339400382a513de30ac633814305ca146c28f935f070e342465e8c1907de10f63dd872c8747001c28d851f0746001c15280130a36147c67e82a5000e27bc6728c1f185632fc633801302860b946918d17197a300c3968071105a1fac9f4843d18960614641443d984a4ce468481850112023c21e86030c0e0a0c63a4c25881a313c61b843d0822181c6128c3f01ce4542601cc670026050c1728cbd00e21fac6014d179a2e001a691c9ef19ca30ac6338013028600f43288c178ede348a601cc19182e10f420886030c0e) (ReplayFast.packedGroup 6 0xe848778217253a02ec0484883929a258c44184430e2e07bc2be89131aa607844ba42a985521e4a2f1c67f0d690aa647885c30bc600fc01e88e50cc24a3c6a4886d10d621944ca88230f223fcc33582a9249a0b9448b89490ac2512a4a4c6850a921acc24f870d131642bc4d648e591ca23c632f8d59232653aa473c21905ed216e195909f10ee402c39286d50c56216a457c8af119a252447348ed88522cba473c65f008200f44768c9f0fde239a476c8f109a223b24a4c65f11ce00fc01e8d5091cf21ac8fd40218b9600844ae48cd91ce2332489d04b100e4cd43378685129225b4489832f24a5356e2658c029aa70a0431049f7a0d650fa4e1c5351d69201e2be8806933b0b9435c495d8076010490948fb807e00f4a6f479391f61e4c4e18d5313ee131c2ee86ea91f7354c19189f68f27257452988fb051200fc01e899d0886199ca498793054d27ce873886892bb354c4fb822d064200ec020803d11f627cc4ae80bd099a4c7c6cb8dc3273a493a4f9cd5313ee2674221866729261fc43ec803b00820f4c1fc85c5256e27ca6acc4432925354e01f803d133a197c47d91fb10d635463f78791292618dc1534d498b8e1ed46a48d4e80431f640104d4f807e010432e852c8037006c6d549bd803626f235dc01b0d75353600d95929a97006ca0f4d478036405a6a1c01b2379350600d8fee9a57006c8f7429380360a4a691c01b281d347e00d91148f2f006c3cb4d17803642fa0b6c01b02d9344600d92fa9a1f006c9764d09803644ba67ec01b2251215600d885499ef006c85c4cdd803640d24bac01b12e9336600d914099a7006c89a484180362102430c01b10c10f9e00d83e6999f006c85e4cc18036413201bc01b006d024600d8090997f36cc7b283f31eb532f65ee8bf32a8a2f12643c5f9068902ae05583ec989f07d48e582150d7131362898665050e2142617c5910b32556c3694c2d88a2112c1d44c0f8bfa07c213ac32904e92cbe2e590aa854b014c1524a0f8d86432a504c05319a518d635f8634940b00fc9b149f98b9252b24d7c6632ae926a6361955e8b7716ec4d741758b8226a2054c0a902e910f6029843c917310a445c45678cc2159a295c32f0a550d962d8836493d3198c78049db8b925142008c133002119161d686449397039c062444d889a53924d7c5ab22f926a62f190f8934b198496143e98b520fa24cfc6c3294d18163618604932f3b7c7a94987865e50a24c1c5b527ad044e2e2948a808f006c1e5821f226900460798112800b0fcc7a3873d01660014008804692ff154c1b34483890641a246cc2cb22e50a9606f82a490970fcc49547559db60d2c7ba45db8e4a402c144928d0b220bf22bfd00d2295102e339857e87070e0c46c840b0bb613a2345c1731095176e46088b500b601541f284250bf6232ca70887b104655ec3aa440b91b2015402d83830baa103426e85db118222ac45e840b11a65504345440b88d601dc03a80250046015402b86cf0dd6102c0dc842f1d0a3804774912b1d4a0c840bb468ba14643fc37788c70bc21a2a44ac66921491bae33486ea8d171a2ca5145dba9760e0a2eac5a30b5210921c1c38311b1102e4698c0311950e0e2ea88c1005201ec45688c5081622ac1c1842711620dc47e6440b8baa231445688c109d6176c46985c7112a232ca8488c7081622d4aa988b088170f7c02d8059005201e403d927b0816168c91748958baa13ac1ef802900f61744917463b8c76190424545db89d600a403d83df0bb648ba2eac8ad12fe23042ea84eb09da22543309117091a19b24bfc4eb0eab46ec45545d589d6234c276917f00b6015c225868309161aa42ea466d80b6015c225897e8bab1d542ea866d005201ec8aa87f90702093485b497f8d06122a4bbc07700ea06e2499c86925ca403a0bac01b046205d20dec1bd126525ce211841d0b7d25be23e91d092d31a8434a92cc92cb0394823495b8296120c161952c92af1744980443d876622421c7c03b087903063a487cf018200441c7494f8076036c397494b84324c149ef4943876a010406f81410e591cc60298497091e4f9a2a4c6850d6d104e2a48731082524f616c91f905b924ae06b93e892170ed41de8fc8919f00f401d8d8c9193179c41187e10852466a45cc3d10bce104a453c89f1dc60d24769489f869e3df2448c03f243514f609c811e88d310bc2148b5088c711a43148462882b163c36b43a18e2e1882130c01b01221e5c10f86b283df17342be927881074c6416f40818036015c8a3407d9c0209b479740498cbe4464a1b404780820fcc1da91808087136c1d0402190da1b5a00dc92b0036020c0f785610036011c0248043004214f44ad40218036010c44f894b004225942e18891251e21b4411949d085a255c13c81ef00fa020414188a7008e0124386957083df008400d81ef008625920f7c01b112224ac022808392d2010e03e808100420a0c02180470092177c45c8258808b551c947401f8882500a00dc01f113e006c010897f0bd224ac4c185cb112207bc947827910da208c306842f12ee04444b9401f804201f402180490102007c0228283185d011644f801b004209e44bf401f913e006c010897f04f201f40108081254d006e041892b119e171444886bf0cc21b4c21485c50bea0f4403e889f114e006c0638891003e)) (q (ReplayFast.packedGroup 6 0x4bc47578f369d6f181c7704eaf869e0d347bb4e1b9d5e386a756cf731c820a7c7814e8f8346091c0d24e3b9d1e385c75d8ead037a3ada716ce3b1c5901fe70b807f1d75379e0298051009a379a6c9c03d008200ec6c94d9fa80e49fc7c14d899b12367a72ecfd7075a3f3a70cc34b1f21375e0298dd69c17397470581371c313bde7188a6295ab180c571842d15a939ae7358ee1869a0d3c7bd4edd9dfe3bda6c4c0dd1b11367e6c480e101b2367a168c02f28cd07260e482d1053539fe77086071db9003e14f800e9ce73bf4102820d1e1d39967328f771cfe0ad47944e659e3a39cc1588e649e3b0acc15c8f1c9f133e245318a23149e2abc2e294009f1310bc5228a19134a29aa776c6891279360628f8d809d873b0c3038eec9bab013c6ea4f7d9efa3dca485c0df03661dbc3b88651054a242a731c04f1cc538ae06f8e2a9c770d3c1a68e3a9c1b04ec7064eff8416080c10488e91dfd3e1e04a803b22793bde4748ef69f07148432c48e991d23aaa77bc205041a3bda768cebb0c0e3b427bec34f1e89368e6d181769ed305bc01b4f6387662cda731c05300a2398a6eac051009a375277ecefd040e3e227adc77b03ad3b2602c821101213abe764829f1d5d3d66072814903713d5605181769e8f037c7a34e5d827a04ec0998e5c9ea737249fb8e029b4b01546d24f4f819a361402a80909d833a646da884b1eb9106e20d94b29bbf0ad41784daf9b5e3f9c1d98fd89b5f0ef41d78fde9b3b37c492e8db49b13362406b80df1b5d36266ce80db1d8136166c48d851bbd38c6217842d14b5361606d80d51b09377e6cf80cf1bbd362606b80df01a23622716ce311c593cde79b834b1e9d396672c8e871bb24ee47414e6b9e760d2c7aa4e679cce0d2c7354e31869638c2706c141026a38327a3c0d11c0518467a384e68c1f06d40db80908b1318442c4860e9e973cf4763834b1ead169e2d385b9080d3d1e30092049e3f3e0c1a78eea9e2b016c1e080909e23052c165812a9baf01346eb412181e60482009c05300253c36080812a92871d3c4a1412f890e04ba780c5d121ed34362ec83738cd64072005c13b277e34343a9800b0f8a0dca59bc04f007a1c8c3ac8b3709513b7e30187189d97055c9f745af8d9216bc2d386c70e321aa430e4b97876a2e5a4a6c3b506b625323a5c3c30951191620893b90e961912758c0db0e4619445b3873d27ba109c0594eab9d563ac410581fd1e3d3ac67558f1104023cea755c1ff041a082478a4917838641ba00ac443122d003678d845b001a00544a649eda08e27b40dc4e359fca37341f98fd2800b0ed40024e338b2647a2423c8472a0d38ae0688df69c5311148b595228c13171441187d907ea540c3044ccf8e164cd241ecccf214d076e330902483b30ca488694fe80cf1b0c21783d30c1a211486094fb1079003e00887530e7e1df40ed81d900ce003a713c20d007a04f49494e1f8b6a16b42124e1d88224ee43a583909bd313cca554741875a0d6c20893b307221f543a04dc38386153c02c83c90a6a53cc66793c89b774b3497e4db188da03cc9374dad82ae12a2205c2890cc2102a3d9c3290f6536ae247902d29c1368e0168da2964b19d4338867316492c461448b109b4b039c0484d959da63e1c2798f829b1b36946ca80df1b19369606d80d71c3d0b6602b805905b1368e015829a96230a1c5884d9780b2085404843a5850e0e926c8c6632046514a5b6d02d0f152c1e3318667160d2d262348b4916d911a62348b45085a2cfa6c7ce991d4e181c7554d83808200fc01d8da4933b15844ce4d77841a4a226b6cecb1d620a7c70e4d518a4e0ee491b4d4f86421eda314c58f0c5212b264fca0f10152ce614482fc93cb0cec3d349a3a0f2084c10a86b2930f0cbc33a828f130e4a0443286d68c73199c1448638802f005c0f549958b964b84859445d845611724c5c36307090e6626080ff0231020610882cb0102410c1cc927092fb00ec06c90f092db03949c3496382722ce24aec0db27d1214e18c92bd0caa0a646954597898e46da2c9c5970b26214a4a6d3b107e64ab24a4c0f702c924de28d866b0cb1245e8cb888a8c4b4fec338833102e62a84544862515760c8448b462582ba189436a958310c9245e33491a914ce244ea65888a91fb222c37990e5101e482a47dc933233a45e2478c20d2a9123962ec9278919b054c9f748af8d0215dc33586b2911721f48fe453b865214ea207c329081d2226191892c910f083ca4d4745a7ba02543a24885a0324f72441c5d326011ece1aa87b30f19103e31682270d7e170c2f482790dae21b4432887120fa208c2d0902f0e521e74138949d28960c041aa835101aa103c10094908177133405d92b4904f17342be861c8feb1b0ca8d47958d2627da1bfc03b007e010401e8e291b1e0ffc7134021919a008445742a98d06127ca9b402185520dfc3ca87170042552c452479585520dfc4f285c70cba353c41387f31ab2268a231d47921dd0dfe010866b1106132423188850f2a0dfc2be88868f2b00ec4d1865f1ab21fd405e879511fa36ec47d831d126d221e38b915f0742210435c488580f201dc44487170afa412c35c868505ed118e246849f08c61c5c0f7857d11ca55e4442888b2aaa221a231c041007a268c23187ed248a439c3cc897c91cb129425384c90e2e) (q (ReplayFast.packedGroup 6 0x3b4c72f82b51d713c4e2018385006650fa787c66b1ca53c36774808309f6518ca104f09918e07a444d4f05810602f477484fb0a06068a778c3df23993ba681994b501063bc40ac84a9078e02f477484c509ce0f6c77fc5df08093bc604180bd1de13bde173875112453bc681994b501063ba4262807f01064a94301903305063bc433f86c909ce180477b85df10ad3bde1ed84250bbe10149318ff70d653ade1a78eee9d373adc13d834f1b6e3dfc5cb8e9a9d6f3adc78b4ee9880623340d1425b8bbe096a73ac135028239d2746ce8d1cde181c7434edd9ece3cc41338e029d4b07fc7924dcf894e129433f86a304c1020e6e7808309f601fc7d84e538d6641ac9ef4dcf810601fc6e3807f0106373c27088551f5138061e38389095219ac8904dcf80fe133c7d84dc78cd2480a6c1c4cf1d651b9e17392de8a7f14fc35946e39c0e49746e6426181d6424403c82608d0f19a437343079c023d9211bc0eb04c107266da8dcf0c0e372207ec6c922221a1c824855f060e49f40e4408380fe1b2433f8e531d4a1b8c72986c900fe19fc0a9819d1b8e3a940cc84a51df650ac28184db09aa13c408c8033005603fc07e909527aa43f449b80830e062d246c286030492090411b8d830b7e14742b290630ae733349ae8573283604d463640838d92054c08c80ff0cfe03f449b8b99005643f401881991df6508488885ad19e2020c75dd04300fb38d475d807d1f753a96729819d1b8e054c30192910951371e729942b1dee13c426a84db0a063b740cc8dc71dd23a149f68ea49dbb19fc03f86c91dfe1b8e3718edc9dff01fc0cc8efb1c6a054c33f86c9023203fc07e893717323aee75d8a5b14d6320c5304efb82a651c401981189def394c0a9807f09520f2c759ceb31fc93b7633489f69d673db43038fea9ca7394c27d85031d66091c0d14eb39ca613ec7594ebb94de10a452e4e53a066394c2708ebb296a0c8c2678e8e9d77394c2708eba8c2319fc3084e53a0664a9430182831dba065c0cf885509ce12ac03f8d891ca63a9c92d8dc88f3b09e43ce4ef18c06147428d959f18913b8642a8e3a9dbb01fc761c8551fc93aee7558eb29d6f01446c98db51eba3cf474c81ff172d3ace03f95949d570c8c2674cbf9b6637bc65f925c9ccb039c1304e3b9e3e3d9a70dcef11d8d38663038eae9c033cbc1338e009b034f648ec4821a7b210021cac403005e0f841ca46f98972133a349ce65147229045188a35182228ca200c5a50b6a100203fc6f9017a01fa125c0f929dd01fe37c870d0e0e1a4c0cd818d0d5a1aa403f86c90dfe3604270893d0472092c70c882112e5386634f8e1f0f29360603f86f90d261bfc386819b031a1ab442a8f088d271c34383869f0d261ab435486f900fe1bfc37d8d809baf08e4125905e9b034a943018d81031205ec848883c9b0340cc6c084e1099e52d40d24d818d92360468692a51c1a375c0d284b51b3e386c42a8e189baf133c41e8f090486375a706d0332969375e5bd8f9b1f5e149c7824d81a9621a2493048559c623bdc2148a748df301fc301850120664a9437c82831c19208605c8ca88df31a7c36487950a021c1c34f92a520661bec37c807f0c06215460784cf0bbe375c0d08d810c06133c2ef86c91e2604249529033078e0fec41084a90b7e196403b82830456095401b837d24fd375e2ef92a520663b2c6c0c4050506382a607c855097252d40d04855a96a06aa03fc07f0d522154123819f19f5215638692a5206601fc301828310a92d260278dd69037242c75d941a8d130f1ca22407f8e1a01fa20dceab1cc619420fac14d1e1901fe819807f02fa1ab435492a50c060a0c37f818b107901fe37d869f00fe0534344407f8dfe01fc11f86c904a616fc0c9881b0d52093447292a50e0e1ab420d81f4917f3ce44cb834d1ef107d677681f5048e22fc27083db127b133c41ec93d107922fe1238eab049a3acc82b84e707be066471d8c27117e39947708f3690371aa403f824d11ca02f4a5843618386303a03fc6fb06c201fc30190330bbe206c3548d0d254a1a7c34986c9080a2d241418efa969336046cf407f8dfe0d8438386c91d6e06742678197063a12d427084b700fe230e12488c280ff1ab495286c90d52343434f86931b3e1c1c03f8b4904f23cda5a4c6031f120ca45a44d6d9dba3bfc77982071e7522fe7618e31117d01fe9788ed115aa35b41a4807e9dc33c3c7704ec39c62242a71dc2791c753ade819869f0d921e54a5a81a28837462420d4d81a86a00c4a03493d932e3adc7c0483d9d863ba21b1c42b086629d21b0c6a90d5a1a4c34f8ecb119a0f1c3648361095201dc0a68f7111ca2664a5987f9006a4a941b18033107a1bfc49e8d809ee31b2411d83fb03450d861e394b1070223941b0823a9c37386c56a8ed69e53087c6d24e1fa666387a78ecf7d1dad3c6670c8ed69e1f28f42b18a3a9e1338647744b8f8472092c2df4b7b96f62ea45bd8429171d38362d285b704b51a26364812923a21a249664e0b8b52474a651c5a329ad309e7068e0a8e830f0c1d3423b8476471a2b9c0070ae6309c6528ca30e82302277ec5df080d39c69e793cb02ed0ae67388f7105723c6277dc5a929411ece13c87b29d770ee41d98fc69c3338647b94eb3808200fc77d8f0906963aca75bceb71e7139fe1a48e7e9d5f) (ReplayFast.packedGroup 6 0x208626e8eaa900f386c2358d8f1d1a1e5609a80f70ecf047c380d25f0eb51a7e5998849085e24aa1b1c07d032e0d8a349c84922664fa22b9c0f726990d8e23e86930d9201f40cf8d89033a1a7c35686e10946128423c86ff0df6137c2718eaf099e0d8c2b98c271cd638b43808e67166e23a4106820707f608ec779469380fa1b8476f4689812e1d9a2f6c44b2029001606d8004824304cc09041d583f607522d7c717100d11360a4910e86c31a0c56241e18b020782107c20f06c10f8e1f1844c8b4f17a48ed44138bda104a1c7c0d7071d0e562de8d1e82ef2ebc2148b9480fb01f40bb8395031e52fa1cac1770b5e1a7c3548cfb0f2905de1ca8177032652fa1cac1770326221430187190d521bfc26f80bd127905de0bb8f8b072a05f45cc43959eda3e2c1048e55027a37347548f6d01b23f9423c847d1fba3a2c02983af1f0e4a2470393e51ddd0b4633890ba82ef05dc2d786030d3e1aa41918cfb0e321bec16886ff08f20e540be883c872b1a2413c869282ef05dc2ef90b6861f4804a964177894605dc0dc8403256a0c3c335939b18150c3e341830f0d66100c95a8efd0bbe5222187c69f02ee4f9441085a709420e5477e83dd17e20fbc2358279129105de2d384a1072a20840d1830f02ee1a8c7594177904212841ca85a703461a0c084831d02ed0c3e341869f021205dc187847a914f229c497cef9130624bc79e4bf18946015ca9684771a8d01f6356807c97333adc7b64a8786461c62495d1331255221634f91b68da3373472a8e07110a3a2a34bc6d10d2d2216442884893df229c7a549839cde487c71c4573930639fc2b948e991d235b24c1cc2720ca3b1472d8e171ec63afa4a4cdb31cda37bc71b88491e821d6a380ce191cd51b9604d89488da34c841a7925d1b6d1a5e6f0925d1b410e8e06d83a28d2732fc7af8def08223d92344c1a302ae14349f14687a14242a461d45739da23b322b4d30d0689129e09d8e3c83c30784472441b81aa03846f842d1a9621a2411d92ba84c30f4c02440ab827604d47094083950e29242b48a8c80ff16cc2d18c6e80fb1abc7594021a066031200dc01b250a020a00dc07d0d4e1abc03f801b0042129c25284fb0cfe180c1308eb280fb020c00d802100fa061c281945a80fb180c03f807d003600842818083030e373c880407d80fe020c00d8021030e140c9de84db24b2129c25284f10cfe180c359866b07124404848824303f203ac764923d28ee1d0473a8eda8043006c25284fb09aa19fc04186c901561a9c20d802110420e54a3240218036129c03f8083277a140c27d84a501561abc353841b09aa136c16893d528e201f4278867f130652cc010870303561b248b2833d1b0a2d2416282f31ce203bc1208573118501f626d84d50cfe1b24a1085a30b5a4c0c1b9810922ca2e6434986591b460b0403e40ab803613ec055929d0106135420d82d128e2136c8b285fd0e0616b42d1867f277a01fc36486d10d461a1c0848da30d261a5a368d3030d660dcc3218b9905ba3aec759441b803613ec281831d035502ae00d850309f606ac041801b09b61354a10830b05a213ec368866b289a100c0558d9327aa1a8c31f8503277a309c03f86c9118638d46c481c9016a1cf46d7841b00b245945a480ef10c607e44ba46d1803613ec28181ab00fe006c28186030da22fc498d46d18d9201fc33f80830036508418584d509f654f412495948d770564254430781a2035c6c5401b860e020c00d8603079612a46d686af00fe061c90a91008d2712f4a18430781060c1c25c84bf1dfa1a4a219c42d08665062349c01b079612a4183807f0d5e36b42708603242a3b82183c67f00361a8c04186c90c060f2c254931309ce180418386930bbe54f2349c60121a10c1e03f801b0d46020c183818b2406133a183c67f00fe536419284e70c02006c35180830d92180c1e584a9262604246d686bb13061a4ca9e8f5529a610944f7951104923e2418346bb861606aa349c6a30a3615dc0848f5509ce0b44a9e95430ba91a1e88895811dd914fe7638de104ce3ae200dc53f017a006a29fc0830036383433f807f0d92180c0c39591254a40cc0c486930d0e14fc3538283220114fe35d84bd0a7d1a1e00d807f010640cc0c381890d0e4a943018d828d2701fc33f8e01010634340c381890d0e4a949de86c90c06536438284bd09c2424479a836124fe367c36886a70d25006e706867f010601fc36486e51de21c043819591254a40cc60781ab0972139c00d8ee922ee10947fb8efe8037006c8684c0f83163bf2372d0331e0a303c7829033254a39743818e0d0cfe020c03f84e70356133c33486e520e216a40ac8d4b22ee1092782ce5d0e06020c3648f05097a12e425f8f0d0c7e230c0418f05097201fc7594f0da54a564433f807f0d921aec29f4f059cba020c185807f0cfe40cc95287030d92180c2738ee90cd2360e1418d829dd31acc4c181591a9610947a18f551892042272ece0d0cfe020c03f86c90c064444a6c8705097a138425f85ad0e82564495290331c020a0c1b5816d1cba1a9c42a8eae9cbb1acc32c8159257d1c06a6c870509724a72349c8550d25020e0418ee909f63c1478687010d92208472e86a313ed39763648821094a01fc78780bd1e25206e485941b1036397273acb491b5e39d47a3941a9e4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92417d82d106422a0c54683fd14de40fc2c08a890d2e2972168c24906420f7412482fb05a22a948fd88651fe654c4539903f21fe2a82168c3dd04920beca9a858d207e16041689001237e19c453342d195760b44535458d8b1a29f217dca8f06421b8a15bc36d0a710926381824906462a0c52484151519092638183dd0646092454e86c1091a0adc34982fa856f0ff45574249856e09245528a73149a47ec81f832b10ca21cc55042498be22a941248a4c856f123415b85b908861a2420a91bf14891a2652b8c3114d516e624685810d110ade15b85d10b711c0e54783230e051dde2668c028e070f74371c6e3154e2b0453f85810de346fc53646e3954e1e64407886f23f62b02314c6d70c521b52368c66720750b462f582d08d472d3c4c38b1c8d3f172c48d4415a32a0cac47e941310ee12b439284148d2f428c87f45878cc22fda15bc5870af20ada17dc44305f6197c8fd886b10ca1fbc7f9846106da14e434b832b21aa1a7c81f8b908d3f2de41b88ba88d2f2dac5a242fb97262dbc5d685fb207e2f9428a85eb0ce20bec4138be085f7110c33183710b9236443bb846105f61fd43f846938ba216045d68b5123f60cac4328ff321aa1a4c5d5458d8b1a21dc19888fc8d1317443448b57200219c452986938bee15e430e468988860caca09888b11fa12b43f988770b3e0f3c80582fd2ae618ac8964581922a1aa42c042498cbe47ec19582488b731e6456183fd28262d2a15bc2b70b0f1e6481594130ce2294a2c0c5d129911506432902f083b0ca4a7f43fda1861ee436a43dd863a0c321bfc661222d0c361bf800f091a0c8c18684dd15162ab455e8a6914f6197c88b437f950e0c74882800f06fe46bc0ae8abd157e400c52a437fa20a003c186ca8b157a2a8c55f8a55065605da124cc2f0de105de2c6887711f903f65248a1d14ba02d62e59400810746fc52d89af14c901f6534842714f5003e03e8511001e01f412085b50b4a001c1b695730106146c28e86030942418c05a8d7d1ad6569c2718b7a816b137c26740838c061c646b7800706da191c28d851d0c7e180c25084a30106418c70f8d0116f501f6191807c815702d4203408380aa399203ec08301fa138c3018719001e09240558423083a039c02a8603252201f446140ab810611e423e84e30c061c64007846b0156091c0c581830a8102ae04184dd0c06138c38c847d001e092423c840d08d6091c055817703461b8c77d8e348157067426783ef015503f604184e306c5020e30180fd0106137c38c408381fa020c1864363863a0d0a186c4ab001e092423588551dd611f474381351d86062c0cf8ea70d12372207ec083001e123413b85e910aa03f2041d1bb010605da124c157221d05de0078603242a443c12491a5048e0c7434185b90b620f74201944d0cd654f44fb8e8e81fb10ac1868a8c810703f435484c5033a003c13b848d04823fc41bf831d11ca11f423c8b490bd2020c1868177155e293c13a8aa8861b10ac53e8aa511ea2aba0bbc42d14fa103c52340fd833e06740c5819707de003c7f8846b08fa11e4055cd85015503be1fe8177085a2dfa05ac3dd28f902ae07e830d01561dac39c81b301de3d4c05a83af085a36646cd83631b1515067038fdd1fca1044368442b8b862bc460c407d8f2e32bc3ff8d1a801f180c03e800f0b4a16d49ec842b0dc21c6426f853faae6133a215c00f189201f40c5860300fa003c98983cb2b5a365c28d85ad0f921abc0ce8d1919ce332c64781bd18ad003e03e8197001d0ff6217817687f7369c132826b1bd50f861d787ba868f0ebc70e430d81562d9c3ac8e59023e212407b8e1483930d6c1d6839281df3a8c9f48dc481870ed4a20400f80fa062c23e807d001e0724354819f08d6030c4108854818737247438eeb0f2a3a9a007c47d0392030c007807d033e36240c5819d07de1aa423580ef01fb388c6d08e910d26397a077c3cb0c06161c03e84c5033a1a8c35786a908ea11e407784eb0bfa03f2077c46b09c6434c839892f063a0d0c44f40c388fa01f40ce81c904360dfc10a81f9033e0fbc35786a9184e030c6ea8d891dba14fc34b842b085a506a061c1c90d5201f40cf821503161abc71d821b033a11ac0778347018503be7118ed31cbe3ad4792829f292d030e0e4821508f2021c03e819d0d521abc10d819f03160dfc262830d0186108c077430d9cc638ec6138e9a81df0ff442b400f80fa13140c5819f033a0724007847d0b020fbc35786a909460f2c1f0830d01de1a5c6cb80911dba10b446043e1984e233c7758ec71c463b4c6d08e911cbe2574104804f0e7a2e5c3a88ee52746270a186c0550bae15dc35183cb061a150420285b907ba0f8483f8d930d5e309c35186a908ea11ec6a381c7179a398c74d8e3a861b1abc354853501870fec23584eb0d92229c8d387031b01003e03e819f0bae07242c0852307de0f6c202853506fa11f4206807d033e06740e486af0d521a5c0618e231da6368475a800f1cbd030e0e483cb0946015404880c300fa067c0c5819d0d461abc354868308d624bc78f8475061a0d1e6118c9118b21a7c638430d80aa138c4b986591a8e0c341a3889e8d2f1a5c6ce41c980fa065c0e44363909203043af41c988fa01f40c583630391201e3b5876d0eb220b4936811e839301f4403819f0391) (ReplayFast.packedGroup 6 0x2fc4607906709fa06aa607c4f117e21aac6074bf1a6a62fc48338717030e43ec622c21d212130fe78d8c529873329c61c935718e52fc6355850f03122fc2613c0071a5e3c6c6224bf189e21aac0038e2f1af122360038d2f188a4d5c63e437f99f2332461f4187830e060c0c38c2719ca4d140ce907b06fd080e5f8888d040632d2613c187184e3124278851d0a421aac9a9819d20f650f4584814f199a30f61998bf6961332845844bf7800e0104a0d8ca881a72fdc0698ca6830f061c61e8c270e2e312a006cc49000e329c652800d1871312e67295ad291e33949a2911e830f13c40c34c49800e0ed41db8d66830f061c0cf8baa987b309c27886ab187a3124003836d26ba30ba624cc3d09e2061c5d54c3d89fa309a61dd37b271530c6003850b1b1a329c652800d801a302244fc039000e146c195889e981b001c6068ce119be003461e4c2f800e35d46b58c53001a3072613c50f033a143c2788c23833e303e0038d79076e001c6bc8d6f18ae00346104c0b800e0db46aa4c07800e3514623935718fd300e10d959e86ff053c003851d0a3e35d46448cc71a2a31b41db820505c203dc3af837f274a11aca048d5c97ef05140a18c9897e322346754b09994e04e462d433380a2013c62f41f7947e147429081f706662c22543c33106522d3231ec4110c7921567de84f31f8101f603e8854927724ec5434333947e0ccc52a45ed89d617b42764be999460954705909d03c52a1e27490d909d90b7654382dc97cb1b3411686150b7d2f860168023005608bc69545558c861554a8a485590aa2ab2007c00f00352f364cc94bc95cf328c705842495ab2b9c56a42b98402004a158c2b1057239dc15a8f2087f70fec7ab8f1704da37c24acc9591b951e8e34187a309150ace1068ea485630ae415982b11cc12f1e2a98cb0894f2f1c0a084a6978f3b3c09e8e209787461ca4181f6977313cc76a4ae784ca2b9a129cf211e7e099c6fa423f847e094c2df410b8532042a5d8cfe11ca2116c7e64bab800e314c64493571ae92ea65d58ba91fc60ee47e54baf81e6306a5d5c3bb17552eb601e803f1c492eae1da83bd1fa12ea61db83bf1f9d128625184a101210dce2bb837286730df496042bd865e19d415e833895cf09ac6f24ae38d564554a8a48738a222b9a077c0ef10e5251e4a38ae295cf08b42ee8ca31c1616fa56ad3151bd9251e2788ad515cd021e0438946973f04fc707479b850e0b9c3cd4b998cee301a423d0990b1e211a23fcc9f0f310cde19b847f29fd18f61d7863c8d1b14542f787f48577145414381e905ce0cb415d439d8cf62f1a17dc68d295e4f041ce82fa97271ed45cd4b918ac2011245fc673117d2dfe1ea83d3167d1c5638a8bc296f7547ca4e4b798cee55da3cec22706521e725b7c14b259d2dae5dc849a883309b420c4b578d8a0a243338ce8969f1eb420e4b4b8cd61ac25a4d02f065250cca714b37a226548a3cdc67b03d20cb43cd9092964b0b9cabe4af187ae549a576c5ff288d2b1e32586b4958b0f5484795229513198460b4a87a87a0b8a464c5c51191104e1c68412933b2674a2b49f7851e2b1a4e8c2e7050e0cb4a2b49c3863e489a4cbc7551f3116a62d485b10c31264eac594fc93070c1c0678de08da304cc93986d12929215e04d80d510ae1b9421393aa92e730648fd8a8a80fb38c403e49599b4213cc6e449498b5216c430e493d827204fc70849318dd61c6234cc6a50d321962497c5ab0b661872495c6950d42052c9ed4857819e1b9497f923e8847108c073861510ad24762e394b8921f0e241c3808f273123f607b93a491d334340f146918d3a1a4432c458d98961e2a077c0ef0b191bce59286f2919f197c32e866115d922fe2f290ba914f19a4900489f949229441b88a44910b26642dd487381de2fa2413c4e91a86209a41ec1df03dd209e3498a4f06860ca47ca48218c82192435847ff9a9a1ac23f9c2071aa11f2611580368f73082c87847958d9643b2381d21522d91b8e1af8e348d2f1a1482546939f563b642798fa48d1319cc49845b98bf633cc48a458d973e109c5d84587932e22fc7674581888638ca1fec00707720eb46af43dd932627441b8895886ff001c020814f18da013c09b80f722ad0c3687f956314a50bee0f6803684930c74191830d05f6092425184e309be1284120827f03de228c46988c5115a554445e42fb8646003c17d8a8a861b0c8c1868249094612841bf824104fe07bc45188d3123a23121bfc4a109460924186827f1146284c2c3890e84ff09fc140809084930c8c124800f07fa0dfc1ee8a8a87fb137c124437f84920dfc1eec5f90e1650b21bfc24907ba47ec432800f06fe2a8a1eec00f15790bee55e91fb10ca40bc17d8a5486ff439c3cc84e314f50bee9d48a2685a34ea4889879884930f74124914d05a2092424682fb150a4b5c26e8a8d14de28741bf8a5c85f7092426e82d1151e29245468a6f0656438c43b85db14390b4612483dd229a0bec1688aaf23f621947f98331049213748718a7485f72ac4168c24905a2137417d848d063a0ff432f91fb10ca3fcc8179563148e445c52243fd94ae29ac53e832b200a404487142fb87ba092456091fb10da1f641688a6d0b960bec26e8a7e85f733bca89836d0a722ada168c24907ba17441ef84c5235e061c203424987ba)) (q (ReplayFast.packedGroup 6 0x284003836d0802003402b805b16462b9413440a18142002c2d2863f001a191c358932b0d6a16b4924861e814313fc005400d8142003469940a1801a002c0ca8aca801b003401c800b02ae191c31f80a101721acc2869033037102e600686ad017235fa050c00d00161abc354804702d2046a006c00b031e0034050800b032e001c1b684010482146c0c98d751afa35ac60e8c532b4e0fcc22d8b828143003431f864701421ad44ff861725210286006800b108218fc35580ed0c8e05543ff9290801b16dc2d280a10c8e18fc35b83dd001902e60cb800a81434d142db85a5001b09640c9800b801a034c0c3800b01421aa405c94e91592016402b851b26e24db446d88f906ae34da05cc00d1a6602e400682028173061c0699371001a4db400580a10d52001c1b685b70b4a1474290935d017206940d58be320b2331c2538ce3029e281205cc0b901a600349b885b7106902e6288818b099e034c00689bd0142061c9b8936d031606f43858343017232720dec7190dfe13844a38f188317002c28080a0830f034c00693712206002c35786ad0b5a169430c8c4501a505a632385ad0a36169428e863f0c3e300c35940d38016028400686ad248d028669d800d8a3a147c00580392a86028435483fd01a61ab40b4819903ba09040068183000e32a46b58d151ce63074644814107e60e3a0b4c00d0a3a147c00580392a86034c0ee8241000e010405086ad0d5205a42888ca9198e129c6be850b0fe6180c007871882d3034c050800b0d521ab4006851d0a3e00e4aa181dd048213c4003804106da32a46b584a71ce6242a069c00b01421ab40069326814335fc006c19d001900e624f8248801b001c1b685b50b4a003400586470c7e034c35985070072092400d870b2ae6001c28d8a8b14d20dc4559403981a60284323863f001a1acc00585070dc200e438c818b033e0d8c9b88c350662311c66a8cbb18fe06f468540a18016191c31f80d3001a1acc28382490b5a146c2d2861d031605a405090730016006c2db86550dfe0c6c92591d103ed02862d2819f014105a62d285ad001a187400586470c7e034c61b86b2801b002c3548169031600320b4c5ad0a36169428e93710436187cacf400d81a6002c35481690a3a147c00682492a8607740038cad1ade332c62b8c8f1a3208144a193a282d3034c00586a92635034e0c5800b0d5e0f74356851d0a3e0034124954318ce067c88f8565199a001c0208cad1ade315c6478c2102762e5a050c5b704b1003627d800b814234cc0068185001502860068183001500360509349001a034c67293450016062488140d38142002c0c5934881430034672818701424d149b68a228143002c0c3818b000e0db462484010141002e0058d33001a0ccc005934901a6091c0b44333801a491c0068ce50b6e16949a2825900164d240cc8baa83bb1594640400b80160774101c19b159507760ce800b80160034923863f0c8e003435a8ce50c2e09dc9a2936d0ac2061c2888d610a36147457d8afd15d62bfc58086631241002e31f8647001a1ad43708ce5030e001c1b685b50b4a14fc255819f080a4d1400586170c9a1bfc270820303ba0ccc652931d128d0cce285935924b632e2101c00d000e0ccc603834b18b1002e00680d3000e1fac101800b03ba0dfc6528c0b00090dfe003836d08ae4d6465c865326a24e8c3a9873f26e9002e006833306fe1fac624800706da32cc1a78c411a264d4422d800a8c9b185c38c445784063124003836d26b232e4005845b1956115a006c00d02a251d4006864d0df24d2483d8b0902d3001c6548d6b191205a460e46f98c9a312c0ce800c8c9b193437c8ca88c9b31249a98187000e010428d850b0c9a1aac37c93491aea331c6be8143040e149c4e7941a8df3066c0064653998a13cc661464d801a066c6bf43dd800e0db432386530c9a146c31f82191b3d0dfe1bf8006866730e4003400d830e001c1b68c49001a10049a48333014330bc003851b07ba02840788c3f1ae90cce5d5800d801a061c003836d0b6a16940c484050a221be2006c00d1ac2003499886ab12a608740c3800706da16d42d282410dc214fc0cf8565199a07744468332913f121c096488d82960774003836d0b6a1694ab98c3b0caa147428f916f106e300444684870752138444f488d9892001c020836d079a319c7a7888c866709043558565199a312461d80070082053c199888d8e5a20b40039373270632120eed23118110036446898d0d56254c6248c3b000e0104120819f186200342b28c0d199a07724c6cc231119254ead1819f12a51fae28587ea92a716dc2d2935304b109a6003851b12a626341b889b4830f191c31f82690d6a339438b931317e251d45f8863f0c8e09a435a871719ca061c27893452206339499580a101e2309a5f8c26919ca061c9a2910304d233949a28c5b0b6e061c31f86470d6a1c5c98980d3189213c42d2851d0a42066c83d8119029e03c492389ff20b20f146408bf7181e2fc469381b30ed61d6461e93a503f6331262dc1870c7e191c13486b509fa069262ccc411a264d5c63c4269830e4d4c134910298974d4c8814c3d99b64e946704bf198ba07ec62f4269830e2fc462484f10336143c355935320f616dc2d282690aca095a134cb09029e09a461e4c0f992607ec64a4bf1830e) (ReplayFast.packedGroup 6 0x186e38390208bdb19a4383867f0642406c8829039153a298c47d8aa88b5745bc7fe8ffe8b2324c4a8844198cee10622c7c4c50bd914ee113853b0c4e18ac4cf8b4e8b030a141f686cd162227dc5684473899a46da1ebc289040509c63cc8c8310221644886908a813b027419087b704e10beea57805b05f509c6531809d031e13c437684e8831f542c26385ab1129027604e833114be19cc239888915ba428443d887710464304334818f0b2e2b6441c858f2895063e2398a5f0662222456e86690ce6428443b90c110f21fdc43d907d0bca237446f83230b2e2b5c3db8ad915b620e41eb91b3035e36ac818859f0c0e09c41008547031d11ce3448a5e813b297c5678669013a2d1426591b6813b19a433994cf10f221dc3fb90c1236e249449486730d82131c5a08b430882199c23991f70b0212b404e80f705162bc200ac15d0029029e8d380a701950c3e187848a8b1717dc404954d0c3510661c685150d8a11141ea8851278e4b9c3ee84190b1516be89f84ac845f08bc3e440c181aa10440604599a85606821d2c35501fa0d1638b888281fb13ec38b81770d0a1324261904b119e0e9426c882509b61e9c19280fd0f4e0c9441285f90d0a412c04183450ba618642b086d310da442c2cc956d15ee50045b2459996ee2e2c4278b86874b1c5c0bb84c309921a1482588cf074a1664547830d05220c748b791b102ba0c945aa880f0e550c36467830c8b332edc5da8b810bd619c42e591a2874b1a1482588cf09920e942cc82910b5e45bc0ae91f7101e21bc8df8b928b5f18948004599861a46fc56f8b4d17360a2454391ea861b0c3436a43a58d0a412c46784c309920d8c14885d3063a45bc42f8185121e53121b1caa706c6559c36a436394a62d94198922c857729ac47d8ab482ef05dc1aa80d30e1e220c26c84c309962a345528a4108861b0c54c8a29157619ec33382ba82ef0d54069870f09b2130c26484db199e233c0bb8a5d1506233c89b8a8082ef020c2fc817716322ca4ab685610493174c30c41778f4e0c9433f85f9067a092435f8a9114422a8422083a481a7132c0bb8ac102ee132c546817709962904265817706aa1324351832f0c060d8c2d78a6b0cea458c0698599120a24046128b048d4705dc2bfc4c306cb132c5524363888619d4197925316fa17cc33a916283e700d40f943458b96171c5c4417786aa130c264834502ee174c95783630e8a197c1b2865f0e2e4c044c38b19204a2caa1b2cb430afe2c3a1b1cb8d176e2cb43f58b6882ef0d141aa871709924abc2e9930106ca05dc1b186f309ae431c35143658de22a3a1a2c3550e2e0d1490483650fe51bce85186f28fe7174c116831d2412489c1ab9515031209723f5c5cb0cbe089c6154795881e01343ce45a78bfe169a3a2cb21130e2d6a37cd3a916151b8633585770bb24642214c29724110d8e58b898716810d5626184cb06c62a941b1835509862a8a1aac36306aa130c541865f0992298447684db14e50d8e1aa842909960d8c376942f09b629f48f38a5709b228a454c8b3727510d8e2658abd0992132c37c84d9153229ac26d8a7d06c61e6440687d90fc227e437088b88df3132c546442986aa10a42648a8b237e29a2214c4c909b2136c2e18429237e320c52d442994ba170c5378a8108524374a9144318cd62fba1aac4cb09861be455286f909862a8c3a286f9098613242788a831176298445b865f219e21b443888230e52288413c8331165e23dc9a58355077a10c410682ef28351d1637c84c3154d0e96143899d07491c563a288688df3132426586f90e2a29ac52e8a690cbe55542f29599066209e45a38a5f14b642b4a2a8a668e2b132c38a8a8d157a21a41988745901e21f43c547318cc2287238ad1bf037a2a2a37cc4c90df229b2384c93317e51be654784cb237e2b02053c0a707f9034e333832f050e110c06991628dc32ad41c5838d23322aea209c6770825001e0038be08d33001c49d4691800e2f9211fc007047d198e0038b6e8cb3001c34c4423800e108a32ac0071255194e00386908b73001c2dc464d800e2e3a323c0070f2918fe00393088c3f001c453430f800e0c3a30bc00727b516fe00388c28b6f001c729423d800e08f211dc007047516d60038dba8b5b001c6e14483800e120a2d2c00712b5165600389688b27001ca7942c3800e0b0a2b2c007290114fe003952c8a43001c695451f800e434228ec00720a1029600380a48a37001c74b4109800e0422288c00727fd0b2600382c88a17001c6784507800e4b32253c007240111ee00392d288af001c8354433800e429a202c00708f51006003905a87fb001c2df43ed800e19621eeca8d0f3229f21c7c35b07250d96325904a8493001c2e9905506ca092401a802d07d90c364328ff3205e0c3208dc5d3045a046a1bfcbbf201e2fb21b1ca7d085229aa1abc643158d0cde3398a94866704445474269800e1a944ad4249a0de2f0a101c5f3066d07de384871483bb02bc4c140cf819e1d1205cc1370171002e2f4800a837b428caa0883e83270134758418f886a10ca0c5c3af0e61019e2e28066830f050c4af4169807a2e5a0a7c03f0fe5046e366885281a716542c940b983fe377a006c3b11b61002e1949082800f001c00680751916002a050c5031b59001e006800b12ee001c282800a800f))) (q (q (ReplayFast.packedGroup 6 0xb6c7b583cb07863d9c7b78f611d82389c39e42c3829a1a6c35386170a7e11dc16141f39b6a057416d8f6b035a00741e381f31cde053483d8039895200e40d041f381ee0b6c7b583c706da09a40be801d061a4a9435d88cd1e7a38e418d811d058a0aac78b833927d20fbca588381115e07ca19ccef70e790c6e07b80970eb620b43a7876527d21b440b2430d81ee05f4235876685030bac1938f3d1eae0a043578f6e85b73d340cf8db511663a6416d817d26a9067e0cf8f6c85c3056499684a885b713cc7b342c5856a0aea0a8c15111cd0aee09a9240803b3db400e82a985523b1a14cc73d26e50076278817d05763a640c48db501ae06cc3b6882d05320aec74c801d1cde028c91a920d09ae032a15dc17d09e24d546da819f1e9900767b3801d1eda066c6da801d05763b1c06f813509e206cc3b5876d0eb220b416293b101663d741f793f11ec23db40c284fb1d3223f47b542c59eda025c0c28e98803b0aec76380df1eda04d42788d0319fe38e4079801d1b6a06cc836876b0eda1d64416874f269a4e040088441055619ec14386670e6e1fb40bb848d2706118200ecf6d003a13ec7b5401d85763b1c7b684f1003a062474c401d891a38e407980df27ea1dac589906d16ce11ac2369529003a3d8215dc4ff1ed90aa60cb8f4c803b4d948c78df10836007214cd3f71be10a0610382011df23c5c162914484d3037c7b3417d828204d409d8f3d1cde38e40adc0f927bd001e2e98006822f03cc170829f022d02ae1108cc080930a640be802d045a0c7495e816b0bbe09a420083cf0a3e4c44875815d106a077c68b80bd055202ac22681ab099a318c9de9127009102ae18e817d045a177c14c82a9106a077c87580bd02b606ac055808d221d056e2ef831d02fa4af401690eb045a20d468b82690a3e05ac20082990552057498881df038e085c266817f0576318c1e7851f009213ac28f82770d9a4c8c778828102b6178c3d186b90cb60f142b0827f086628c45209525147d0aee2ef831d02fa4af4016817f045a05ac1348401099a345c28f8299079e0574988883503be071c01a804918c61b34893869b0d4e0fb423a845480932a145578a9d1552171c0244281891a1014250865b050210cc5188a412a7228fa154c31d257a08b441a81df017a0614154429982fa08b418e883503be02f4264829928b60aa69ce84028533118c0db831d045a20d48f890ea84d302f42ef85b104d213242034269863a05f4875822d106a077c01a82171a2e02f4960939b070a09a489c84ea84d317e4141417d82fa05ae14c816b22dd05f605e831d045a493c1ca909d106a43ac10b85df04d245bc325829102fa184c72b4269817a0c74116924f072a42740b5816f067200da0bec395242a0a0c08c80ed261606841be8f68802b0c9400a40fd8b9a15f429c866b08c61c5c8258e5728e235ec0148d5312e9034e2318717093e1a0c15480fd06c21d0c35c86410c86196c13480d30576278426c84d109fe1884420857b02fa2b0416d8a8e82fb05548b689e110820874116817d106e4fec162848b02ba05e4185816b02de0d7c1cb80370396073465e8e45182e2eda15dc49f0d061c5c07e87430c82278406986b902aa09a432182a908c60aec27f8621043a21048b6857b061a08b40be883727f6122c0bd86e285b746fc1b142bb893e1c5c07e87430d060aa41b086b904d2034c27884d1156a2a9432089e10c4221042bd83ab0cb611ac546837106ca014c16d40d3893e1c5c07e86b90d061d0c32089e109b2143c06982f50c420e941b082bb09a2135c134865b0552118c546831b04fe2ea423584f10af60f341c58ab506cb0dc4552886905b62034028854d13f50c6e32d846b09e20db41c4838707820eac01780330c7643f446c8de7154a0b6e1e9844310d240ec406880b0fb21fbc233813f0936200455a85c9126655141fa83f901b6224215dc49f0e2e03f41b084d90a1e0e94560426981fa134426b83610552118c5358a61010629720bec31b02fa20aa07ec4d101fa118c5308d5b01fa0aa423184d714ca29ac52d89af14b903f66ad8717093e13642c280d30af203f426883650ac20aa434184630376135c38487dd057609a41ab82db06fe0f7216dc32505b607942a5882921820f7215dc5610d060aec32086430d4a1bdc19286228fbb2efc4998bec85771a0c15d8a8c8e131c245e2437f901a1cec1bf880f10fa1faa2c2c5850fba160c307849f0e2e143a3f5c7eb21aa1c223f9c5cb119e1b4a3f5cbc521aa2efa1b2c5830fba16143078579093e1c5c28780fd06c91f762b082a9093e118c33687448f9327044e2899129aa43523a2c8ab116222f449988c48e5727ac4d589c9126625aa387c9711366273449989f08de722c464188bc88c702f4231857d0e2e1324a8744638e2e118a219c2ab086600e4251916d0de655fc51346f389c61bccabf8a1a8de71bccabf8a228de710b47d44433aa0a1cac155949f0e1e0aac381866b0cb6138c13b86b90ac2087c3a292a321224d6c2fe84df0de610cc18e946f039a1f243ee95252a4229da3eed12715591f265148aaf05ce36523a2ca4714aa549452b472b855619a4387c7030bc51bce03e84cf1fc91bc66f582b51bb11a8e24f801a808713640214617a00e185a344c45727bd19de1e9860504464522312c3291aad) (ReplayFast.packedGroup 6 0x15403c807b070214e41b08383096e53f4276866d091a235c458865f1156409488b897a86c3277c4e98a85123a197c86b42d9837a008c01386cf0e32016c64b807700ea016402b807900f6235c46386710bd643fc42d887711461c943da88c503de0c74a0b88e70562226a013c023037a009c27084df0e16232c00f88ad116a304445840278df6008c0de870b004e016c02a88bd115a22c42718425237e3bc445540279196170c3794025899e0e0a011c36111a61c1c16c866908e606f40148027004600941b195870cd246dc4b38a0b13aa00a403d84c70dbe271c4d38381120640ac4f3867106e62ae21b1ca0b06fe271c1b18967134e0e56198891286c7015402d85d5099a225447f83d712710b660de801f0e0e0d8c334836508e60b621bfc4c707050d9603b807500f201ec46b42d985b219a419185971156179445e83d30372171402d80550fb2208c1fb94f7015e09dc57342d9837a0b621b1c42f115619a42394361837a1c44385835f9356284c02d8c9713fa19c44eb835f13760d8cac7898520560d844e4436380b6325c4fe90ff10f61f642f58671005201ec4b58381217614e44e489eb09ba544c4c2435fa1fe21e43fb85eb00b601542478b99130a53f41e783e52306272216cc383098e13aa0dec2d906be1c4c38b88cb11a643fc43b8725251e0d8c1ca84d311e606f492288e086c743fc43b8725251e170c1b2837f09a20d8c0de88f2872b4a3c471437fa51e23ba1b2d0ff10ee1c9494785c310f61f841c688b906c723844758c83237623ca1afc70d06bd0b6638b82d90e1a1c4c1b1836512f627f426984d7138a26dcaaa89a086cb016c02c86810abe15742ff85611302261419888f721521e2a1b1c05b00b2262450185ff23c50b6646385012b1a016c02c87130e2e1a042ae85610aee1aac1af82d906c60cc4871887b10ee208c39288f70f6a279a1b1ca0713d6247c19785c10cea09e434342d980b6016402b82d905be0c9432b829121c6122c43d88771046402c1b1893f2752241a1b1c8f7137224e420588fe86c313141c1435f822226ca19cc4eb21a613a2154c60300ea01e413c82a88643179ca7c431b87aa18ac31b85ae834f069c94281aa861b1ebc36a430787b6177c1fe42f78b8a10bc16dcb7b27510b1633394a4858717e428e4281898a52ea134c53307d909863a0929f0d61093611384188483110c1e9918a83e70e347dc41b9901a21ec31784ac802f0ecc2a380170725067ea218340833321547714183834a06a409bc0e90371007e09b801f11122ab200fc137003e186c558401f826e007c33483230b2e2a148d48a9d0e2a298a00fc01f0652293a09bc01f149e0ca45118aaf003e2694527401f91822a1409b85ed0cfe2abc18e81830d7e197c55689e50e1628e40cc92bd03e6268c0cf86d9153a2aac26f84e11a1e19e40f485ef152629d42c0801e83e70664321916e833f2a1409b85ed063a066495e88c103062ab46678aa90e1617e433f88fb14c60e548f94199950a04dc2f68aaf03062ab46678aa90b8e197c88c8198826f2a144608ab1033e2ab40c183211a8219a454e91a914c622fc54986830b5604dc407887d21be28e41488d09064a1e2a0cfc5ab063a067a0eec5cb04c1067e4968aaf150a47ec43290e7033305740b991f71539060e4608a23063a08b40248a63155e2a14947886521ce04dc18c8291164a28e209bc15d02e6514c54e41218202471206cc3c309f64a1a05cc0b91bf2065c70340b99bf2378406c80b90585036618380dd048e007205cc0571bb203cc01e813501720aac157811d01b21d7a05cc0b91be601dc03c82f681b3015c6ec8133017237cc02d8dff00b237ac01382b91c12036435781fb1c0a378c22d82da81b301646f5805b1bfe015c6ec81330572382405c8df3091243c41d8819e8173016402b8dd90de202e406c812104d2374a090c1211b1600ec05c805b1bfe00a40cc81dd026e0ecc1d68e091bfa49d41408de2826f02e402c80571bd6376409b81f301ee37740c18df8833306447034121833237e206cc2c51bc603641268df881b3009c1628de30172016402b86f11bd607fc6ec813700b637fc2448d8b007653a46e981210ebe37e4120801d01b225f400983ad1c120b6e8848dfc858b0a7c6e98df9033a381a05cc0b900ae376402d8dff08da381423582e500ee01ec25494e90a06374c6f0829f2642378c1208df88173380c02d8dff00ae01646ec846d1c0a37ac0ff813701721e8444082a51bc2140c4bb428180b2015c6ec86f105020b0ea748dd285530a0c00e4281853e09a6910812083e707fc15a8c1a833f1abc702414f86b60104029820700e21ec4a8c842f029d05f60289168803b3db400e82a8807303a4a5a401d9e9a00744598e98803b3d340cf82db1ed600746da803902a641ec737817d1e7a07cc18684a883e70b6c7b583ab07963d9c6bb8f6e82fb0b6c7b5803920f639bc07b8db502fa0b0c04783ab07961c047b38f6f023a4a24103820105563be496d8f16807307cc6da809702ba0b6c7b5817d1c7203d401c8e6f04d20b0c1d58f671d824a2439e87390eba1d8c08e828102c50b0e16d8f6b003a0c3435d42699e7a38e401c8e6f03e609a40ae8ec11ecd09a639e83390eba0aea01cce3903e6057416d8f6b035a0074682814d05863cf401c826902ba)) (q (ReplayFast.packedGroup 6 0x734839887304ee085c0f1803508aa01542f481b915062e345eb881d0ac62f620dcca8f14da276c55b41118012063c19185dd1866132c088861f052216ac42f816f03be06c612084e8822304443618009004610040dc81b114ba2c6c56f8b9d0886199c4e841b98012008c08886c31866132c5428b031662110c333828705ce2cc4904864b065a1b84a2b8be683630e540048323207204441e9842f0c0648242e281e1045a05ac2ee86c70362521c1fa80af06da21cc12e8ae3242a0a0c08c80ed03420c4478c41b18fb62134a4e41118012063c553406784aa4a2c0bd84c080130c8c1f3800900ce027626583332a21019e0338009072a180c20384cd098e2e345b48af905ee2f52033c0090646019c04e83e7064617741ee87b7172902760338009072a180c278861b080e1334536406780120e5404e81110c3625044a285c5085e527442290c104f217a41e98067211a12c41128229088e1124a934111864617741f38b5d16e20444374409d80120e541918dc70e260f9c04e85e904f2089c033409d8b8a0f4c3618a85298e2c0c4ec89dd0cce0a249d493c30f6655ac2f48279044e0c1431287ad05da0bbc9aa868d10ba03443ec928307ed00261ca8323080a19a46e38713235202740dc832b051606c40048715150900262e285e5230610bc489800883630cac52e844303610a2e191866923520e542f2859f07a61bd4195887720162ce450c400991162db491480090b1906c643a888a8013203c3ed8143077e12640d884b1290e00243fe41b98646371c33491a90e260e5414581b9085e0f5c57a428b87ae2b620dcc3231b8e1c4c1ca85c503720b6c57a41b9872a0bdc510409d8646371c33491a90e2610141ca809d16862d8c2e2842f293a31a4421409d8646371c33491a90e260e5404e8a5d150a0f4c2e2842f0372208ca4e409d8646371c33491a90e260e54146809d0646371c33491a90e260e542f283d90516294a1ecd1ff0aee007c522877314a1027619185dd1b8e19a48d48713072a179404e83d310d2460c4068b5f0cee0fa45b0428d88862dfc256880f2a6611a45bf85e5167e2d440dc87730c122d4a145c4430a2a19c487f90bb10f221dc4928929159e283c860828b051a47dc1ec84ac88674174a60439591120e5220dcaf915d22b7c5618aee8833090449b4407864617742c84395872a2a8c202c6690b2d0e5654583230cd20f9c8d48a69072a2afa201c4570231100634086e087d30f4c217860887cf1c1c6e343dd899a1baa1b3c653078a1a742a9848506cd0c7e116831f0ad2270a024c2790039008e0118048845f008c117411b8046046a1cbc02309410e0e01194e68703008c413427f804609fa11bc023046d0dfe011860e86cb008c67a40a9804602a21b1c02325b9011e011804686c3008c6a6435f8046350a19cc0230a410a4e011829285bf008c1f442d98046348a154c0230f2d05b6011816c84cf008c6884247804643d2120c02319f908e60118cf683f7008c66e41db804633620dec02319a502e601188408123008c430407b80460f9a01bc023006d01e6011809080ef3a2472f84f31d0d01d62cf85ae80b3016452084db003e1c1c27184e1146a28dc519848f220a28bc859842f0fbd016e24981af09ed016626d801f0c02016c02c8a2e80b710bc597865f1465016644b8899081e147c51640578bf20ff202acbdf0671012e300851e80533c9c15a8f74804f172412040258d021572011c023004a0aa44654025804a01dc01287a700ea008c013805500b62624a7e83e52b1e264c2b085fb22621c3a013c02500463ef402d8fb9075e015405c80d500b23cac02b8e81004e01d4301804b005215d4a748e4b007a04cc03c84390c7a1f940fe81fb105a007478585570486370203cc05b1f720ebc02a80b901aa180c01480790e8e48fc750953f1f8612e40ed89c480f3015c7408133007a0164795817d0afa3f12014c02900f635c47858079070a3eda03cc0591e5607ec01f805b1f72015405c80571d02012c1ad807929d2392a03cc3af01aa04cc60f80710c7a197c3ea9025072101de3d3833106c901d602d8023004a015405c807504da06f203acfbd08223ee2012c025004f22244694025804a01dc03a807900f6235c013802300aa02e419285f90cfe44c445681bd047223142e3865d04ce449417282f9064a016402b833d05be0a14a764239837a016c64b88a3104a3c220dec0550172016c02c8f2d08223cc2013c02300aa016ca7e83e5132615842be958f0e8900963768023004a4414231835f0dda118c1bf402580b6325c192802300aa00944c994fd0ac215f41f288890e56009c4b0895512a217aca9740278f92428c8df90ff134100963768025004e22241af4027804a356c4c280d3004a016c64b8d5b179626ec4b589fd064a0d8c43d910b00461bb4014807b109e158431081bd0b52130c01383811c6906f62f889c922c626aa012c05b192e0c941b188770e4a4304011807700ea00a403c807b004a06f43da83810a7226fc4bc8799133506f6069805b192e0c941b188770e4a00a403d84c3070214e43da8fdd136a44ec4f14027848e08e43458342804b1bb41b084ea804706f401186cf004e1c6416c836106fe00920edc1db11e50dfe1b0958f09d50d8e87f90e312f50d868dd832500b6325c03b80750052) (ReplayFast.packedGroup 6 0x148c01380990162042c36384cd0a363c0405d8884821712ac2918027013202c4085810f0a462c1c56085c70da621948178a2b27522962085c5fb07b61744366851b046608c42748241021616e4a7e85bb0846021430e86a90d061a74187410b8d9a146c1198231048217444cc839b090e43dca8b80370336062408540b18132009c3bb810f0a462c1c01380b102221ea45d94111804e043c05887b5021e110c013903d10224434586802327522dd2058c44310ca439c058902f0222008c9d48b588223540443240b1a07a2ba204cc0b1004e002404c802316e502660118b750b8202640588523021e009c947886d1046008c592804502ea158458a8a530bbe02f40888c8316b104465e694ae813302c404c8ad28163148c0878b070162171c3698d4910ca40bc13a86f8816300245fd85c1161a009c05e810f0a462c1c28980b1248a2ecc4d48009161a1eb49d440b197f617041448a0d02c2177c22185230a261b0c2558beb02222ecc27283d50f32179c216847f08d62034405881121ce23d43f088230b421e443948815092a125c20b83212466088c05884f901a209ec878867c82230a241948227083a09e45ab956b0f5a19bc2d38ba6821f070404c8b5d15de19942e38289065253b2058c32705ce1c7204cc023004f2a3c0888a6d004e0f4c004822d063a21a41b8880d01621f648a481130ba62fea013c11102d60c74116800914da0f4c0bb85610a46009c148916f02ba05bca29880d016245245d985d305f62e9c5fd40278236009c2218a6d0cca0dc40bb81110232119c0878d59001217241e980990ac2144c361815f03562ecc0b08b3d0bfe47fc14386810ab22f3c1c592f5073a19ec40f87d710161dd48fa921328a60d740e780972a4d06ae53680b110d1057e013866514da05dc08881191ab200245fc8a010361046e2218a6d004e19941b8817702220464233831d045a00241e985130d86158c08d815f0e7645248fa85d3053a2fec507886b2355057e33285230a2621b43ba87f3050e2cf208dc1770ac6044418e800914da414c33c80b1163e2ceca29815d0235046618e822d00120dc42e483d30886158433285130d861fc43f687ef0e761f648a490e710d647d490985a30ba6514c0e680af02ba09548b792bd050a192c148873720de156c08c85630cf22cea08cd0cf17f104465368027001202645ba8177128225140d840b18a46203c43787f2813305dc0138665022214940af8865013200243698ba08133057c43287ed0fae05dc0888527004e0744292803f0512199429183d30fe607042219213023211841fa80db077e0584396882d26e602c404c92aa82c30024508415f82ee04442938027039e149401f852321ce06ac1e981b9136207043f98a89211a21b40af8161088e1f6439083f507f21cf406d80b08373009c0bb811113e606ae0048b850a4a0be45d090370b3e06aa088c2270a4604442218a5d037221940df41b98222110c52e85c907a626b44d88449088e009c14486650a261b0c817883b0382467c369830310d605843c88567054e04f408a874d0e3609bc39a4111804e0a2433285130d8604440dc87368223148c40f8865022247d40dfc7f30381044648881108373009c144902f037e06e417e41bf8cde05dc28986c307a6172441d8545037e55140e0c009178906fe2e486c30a260f4c41d85e1004e439c14481770ac2199429187f309663524436886b02be058439d879123ea14b415382a313622f041b7813d022a156c3a681e503821c6a0dcc2f9150d06c61b885c907a6199436981dd10da21ac39d87d90fde47d41fc8e690232074404b83bd01b644f20d5ca87233d05de0bb8a8e831f0c74a124177926629b2088c0091741009e56f8111004d0466221837113d204fc23041118b922bbc1b883d3121224342898869126645e4aa2880d1016203c2b08207077e1f643f7886f07ea484c4f480db027e1cb43bd81110fea18142f08b0b02321ed4586411983ee173c30c4111837e074a013caef15be2c0c013848d091e2bcc34189330ee6158458591bf161a19a438886b0804f2b7c581890315d2110c2918b07004e30140888561237e2c2c58685cf0bf61c4430c4111960610bc56f40ef94ae51cc55e409d89f605da02ad1bf1491002619183e706461774375800900aa062418f405580aa0024011822d02d6063c1ca860306461774363887304ba4a4490a8217023201e407681ab0342132c0ae816f013a077c0d8861f080209dc2f280ef10f621e443b882319ae430408881b929ee29820dccb2717a6314457a4111a3ee12c41e98a5c81df179437790ff0cea28f204ec323001205ac1ca86030d8e21cc90a8119252208b42ee825d042e01e407681a102ba06ac265827700aa008c0c7927f296e4824192861f087e07342f2878b10f621dc39d8823218212bc5418a6123ea53dc5e8405580120154907800900aa48240888009004606e448783950c06027420386dd02d60c8c363864b052e49fca8a8217043621cc35b80b7032a4a9401b83e301de3c720dcc3950c06027400484070dba01540888023045a05ac0c783230bba508c42f825d0c960a5c05b819b006e4a4438190910712087c35b848d254a0f8c0778ead08362c0a02ac0090b5605741488111004605ac0c783950646177436386691a9e1bac30f885f0312)))) (q (q (q (ReplayFast.packedGroup 6 0xf401f8ced1a52038402e812122ea4e548708c9b1a0e34b423584f304120eec026880310021dfc3e082a521e204440828d2500a232dc69a8cd103861fea032c5111a71013602e849a807f019401f804d08d6326c6948d2d09e60eec06f8d2d030e326a026c065193634a401f8d2d09e6037c035805d0a32145c1258c43007a027c614804d00da03c40808c7b01360332036c09f18520134035824b188600f40328c9b1a5200fc69684f30776037c0368d0700ba4ae402e8bfd219a194469a820503fe32dc2d68cd0813f02bc609809f139502be035824b00ca02bc87081a0819b1c6ca4c403f80ca326c0368d071a5201ac5fe814d078e00fc69a847d08f604aa01fc14d01be01ac02e85190a2e08341de803f196e085c03c8da501d630a4609804d0076154404a810b0e3603c4095403f841a01ac01f810b03ea092c63d8c4310b20442032c06d1a0e01ac0668d2d078e011c0de810f1a6a0acc10b8cb723a200fc28a851300ca042c03487d2819b03b40a4806d1a0e34a402e83bb019a3b2403c8cd103f2087c10b80511a6a32dc082803f10261f04038894f01aa304c9bb8c28819b0eec0a4806b0a2e14541e483c11a6a3494082882f0f960e4c235812c818b090c65b406d829645b4035c06d19a2048c0a582c71a3a01ac69080c503f208040fe8d3519da091c073826d1851031683d8c43007a01ac6908123029601b46688051018a34b4155805d0a32145c28a81eb0f121e043c387d502b6086469483bb0aa21cbc60980cd01aa3c5461493fd1a49056e15585190a2a01b466881eb0f061dec28981d5196d01ae091806b02b6310a035c0c51a5a0edc09182c71a3a01b466882ab00ba146428a845b014a1f1c3d887870eae07ac0fe826d19da30a4073917700d5048e0368cd1018a34b415585190a2a341c0ff81eb0f061ef483d8c4302463484092c3b70149048e683806d19a207fc15585190a2a07ac3c1877b20f6310c0888cb7018a34b43c48813020a34d41e48535221200d41c241118a32144c14f81d6820b1454289820d077e15ba036c2d51a3a0b2c68380c51a5a0aac02e85150a2601b469a820d077e15bc41888130f821ef43d282f106960d2464d8ced20f605240768211188601e414f8cb70486304c0528d21078234946948053129d029628b851308b60dda036c2d51a3a0b2c6838111020a0494694806d090a349405280d501b606aa036c0c51a5a04140918d29077611ac036821505aa34741658d0705ae0b4c5fe85190a2e145428983ed20f614cc6218cb7053e075c3bc87cb072634941a58cc101da326a082c06d0596341c16b82d3055601745fe85190a2604141f6853320f632dc621829f03ae1dec3cf82f0820b0b5c1698bfd0c8204140d880a51a4a0f144bf41b185ae2ff469480df0b6a326a0d5cc1326f230a2052c0c51a5a0ec4029806d0596341c02e8bfd0a32144c0528d210b5a32dc83d803f18861cb414f8f5a814b031469683b100a6017428b8513008201c43d8837708b601ee83d8c4280db0b2c6838205196e01b40828bfd041233b42d68d210386153c32082d705a6031435a83671a4a09142c981ab047201ec2358c7b014a34a43228c288357164c16f9434818b2ff406281ab19a20b2c683806d041a08141048641020a34d465b8ced20e6070c2d6852f06e63af20d5c0c503fe08040bbcd0702df1abc69a40c588fa05bc15585190a2a031466881eb0f021e0c028907b188600f428b93af18f603d438f809718264ebc64d8c43007a0174a1c8033034a4f146908d2901be0ed4391416f88fa0aac28c8515018a33440f5878300a241ec621803d0a2e2ffc63d80f502c31c7c049809b259230a2062c2cb05aa341c68e80c5193605845ff8c7b029a145c28a834919da34e407682110a1a352c7ac8d251a520d1c6144161818a326c16a8d1d0596341c83d8c43007a017428b851508d61204692805302c234841d683930f961c8c0668d310a1252d20b0c3c7021e04461a48cec821f08440de410b89023494029805d00ca0ecc9fc40c585aa347416580bb8696341a058c0df1a5101b65fe81ff041a08146688d35196e0b4c16b826880d749cc63d40658a2e145423584811a4a0ecc1c94061878e011c884821b006a07141b1825b2775017602e8c9b026a318409d8c430282056c683405d80ca01740908c61026605e4621405d822231ec0858c430266318409f8d2d01ea018402e806b0a32145c0628c1301d201b441787810e36026c61480b101763342036c6af1a6a01b403585150a2615ba062cc7b0216310c09f8d2d0d5e34d407a806100ba01b403585190a2e145428980970e3e20c42b7406580ca34b409f810e80cb0314630813318860194030805d0a32145c0bc818d18f6304c07b80970e361ce49b9415f812e046e0c68c128233026c089c17918f50446683813d021f310c085c1911a610316155806100ba01ac28c85170a2a042c61480c501e2040407c8c7b1886026c09e871f1a0e1e0c16581eb19a10316155806d00d6146428b851525fa4b142358d2507261f4c3c381eb0189042e036806b0a2e14540728c6525fa4b142358d2507261f4c3c380bb018b33441658d0720f604f462140bb8a3214540f582ab018a00ac85a40b185964b2cac4409987a2179c2e287e1104616846fd82630641009e013809908c6) (ReplayFast.packedGroup 6 0x85ca6282431f5236f40e181e30a460de2026c3a324e5010610b81bc807f49d401985ac8033006401e803b00ca310a00cc04d1a5a006427d8d308033010400c806b193601346968d291a6234e40c284b9188600fc68e86ad017500fe01f8c610dfe318c274842108d601a46924041803234a401f8c61185201ec62180f300e2025460981891a610066694803f18c231ec07b80191852026c038401998f6006404b8c1300ba1d3c3b2806b193634a40208d21009a34b41e3859b0c4e18cc69883ff03364fc46218d25277e0ebc230806d0fda439c81784fb095a1aec0b38d07069650ca02ec06b193600fc63080f71a52037c0268d2d00823484027805d0eb64d3415d846b26ca34e469286ad075e341c175872c803301ac64d803f18c203dc02785190a2e1c7c00c875b0ed20aec01f8c6101ee166c319859d02c605948459113095901ae0208d21009a34b41e38d29007e3184027805d0a32145c0ab806b18f603dc04f8c130076036c04b871f0e361ce40508c2901ca01e40fc872d075e4fa477a8d24814300fc63080f700e1027e0ca8d3080d70104690804d1a5a0f1c035846b014101ae01f8c61008234840bc8c4301e600f4694804f0a32145c424875b0e3e05fc0348d2513324fc42eb817b182651ac04a82cd185101a628b851507c101360268c9b1a5201ac621803f18c201a407b811280d334a40268c9b00d6310c04f8c2900d202940bc815f18f5029601f8c61009e146428b853d0eb6029438f409f9a52013464d806b1886027c03880a58076046a038c0d50082348401f8c61009e017428c85170e3e01c43ad840d0822047c692846b231d027e0358119188501ae0208d21007e3184027803d01e601ac235846d00d23494614918f01aa103403880950136304c0bd8c7a80e3146428b915a80d700fc63080f3007a0eec02785190a2e145442487bb0eb6349438f8d31032a304c04a8097185225b463d404d9a520eec06f84f3009a310c0208d21007e31840388c1300d611b469293f107fe34c2035c03f18c22124035876080e300fc63080f3007a013c02e85190a2e06cc3b587590e36212404a8069185101ae02e8b3480d30104690803f18c211ac23693651a49013669484f301be0eec0208d21007e318402e81b30ed61f2c0268d2527e20fbc327840d231e11ac5898807013e31ea026c5170a2a11b41c940418a2e144c02680411a5a0edc092837500d2310a020cd29009a010401f8c61009e017428b85150a260ed41ba83f31a62304c0358d07032a326c06f8d390d5234d4106928280db00fc63085170a2a11ac3dd84791a4901ae28b8513009a0ed41ba83f3182634c40358195193501ae0b780df0a2e144c02683b506ea0fcc6098041007e3184027805d0a2a4a0c1058207018a33b2034cd2907e60196609819b1a610136035804d193602c402087b100ca34b401f8c61009e01740388069014a33b2034c03f18c2013c02e87b1008201c40fc80651a5a02bc6218153009a326c3df87590f961ef428b85151a5201a461480e71b4a352c1e58d251a6a0e445668207081a334465b9151228a31ec15582ba80d3019469680af1886054c3e1873d0f7e1f2c02080cd1a4a01a4075806c819b145c28a80f4815f01043d8804d1936019469687bd0eda1efc3ac87cb007e3184027805d0a32145c28a80f30e36033403880af014a30a46768095182603ac0748d07055234a41e18d2501eb10441c840e9807e31849c082ab040a07fc65b891719a1033602680b1193502be01f8c61109211ac9c082ab0eae013c02e8071014a33b47a18c7b12464fd417484f105c2341a052c209041605da032c04d19361ec43ab803f18c2019462180f308b64faa04fc1811825019602087bf009a326c0328c7b00f7061469840658eb200fc630804f0a32145c2b980f708da1c6c69280930136025c6148c130842495a026c7bf0082019403d8d2d08b60134621407b8f861cf46948c8b01ca03a4614806da766304a034c7b10f8e00fc630804f00ba145428983c31a9607e403880d501c230a46768f2900d234d2035c3b51a5101963d88757007e3184032825f188501963df8041009b00fc630804f0a32145c0c68179182631ec04b80f70e3500fe03d806b009a048463d80f5007e348402e8515244611ac03287cd039234942408d2d08b64a6c092406580d601340908c7b01ea00fc69080410a32145c3de81251a5a1204692805302c1013664d806b23c2310c01f8d210a2a013469683b708b602943df87b10f961d5c9df93eb18f603c4870812f08d60e3c692404d80d62ff403290b4807f01ac694806d007e326c279896f1a5900fe0268c7b00d64784621803f19da2ff491191c50062040c04f8d35015e0404683877d22121d4c066409f80d6488c2358149007e33b469485170a2a144c10583bd0c0e15b441787cb0726227c692406d80d64784694803f19da1454289806d24464714081809f0fd21df40808d3504160ef4303856c820300c46218bfd015e341c1048111221232da04fc06b00da471408180312446013463d91e118862ff43a9809f1a6a02bc6839109019b4e8c65b40af889e196204fc80100d601b4911846b23c2310c01e803f19da34a4070805d04160ef4085849b1a5901b601f8ced17fa326c1a6834f1a3a341c69c8595020d013603591e11886)) (q (ReplayFast.packedGroup 6 0x3ecc7d08f9d1f52001473e80131c8e04cc01e804f1a7a00640308f2725b63c1c103814f10350186099803d009e0804566881b0e9e053c8e7801080a33ecc7d480051cfa004c7238133007a1d7c01582b9087a3c9c78381c311d100060ca80008057037c06d802b1db501067d480051cfa004c72380f3026601446d6846b023e1d7c0308041243d01860028e7d0026391c099803d009e02e4357801d1f6603841de87b88083001473e80131c8e04cc01e804f1eea1af4020801d01c208248788543077a3e740308fb280a33ec40348e9f1f523b6c06f80051cfa004c72380f3031236f425c805122023d0c6fc806d09ce10349ee87470ea21d74035406d800a39f40098e4701e604cc2358479023e3e843af83af018101467d480051cfa004c72380f3026600f402781590d761abc02880d908d63ecc7d0811f0ebe43c406081f9041637e46d28f4c80d3004c0ae81a11db6004c7238fa9000a39f40798133007a01a4235811f0ebe1d2423c8fa127720a946fc81f901c60e5a034c0131c8e001473e90330d7601a4a4b910104861af2034c0051cfa3dd469f82ab056a3c9c88090432ade325c6eb85530b51004e0098edb00da01a474f8fb1033636f4893800527da39f2036c06d09f63ec2036c0051cfa3b6c09a806d1f6206140cd8e9f1b7a035c59981b308d61db4466882d1f3a212c7d4406d9f623b6c00b8153000a39f409a8d3f030a036474f8fa100e212a446683ab07963e747d48fb3029e3c1c0368f75041a0d3c9448f4d048636f2038cedb000a39f40c28e9f08d615cc3ad819b105a4dd46de406d8a164f7a014c2ab000a39f4357904f005101a60c28fb080cb005c76d405da31e24647fb926324ee2bb2029c0df0776061a01cc5091f6100ae0ca8dbc800b00140158f7500d23a7c032850308fa03ec9d08e47027a450c7d080531f52017403680391b7901767ba81ff04120834102803f1e4e3d347d98f0700ba3e72036c1691d963e72032c06500da018e0318dbc80cb01946de806d80f60012032c02b1eea3eb40a280691d3e00140a480711f42121c0368251285603c47238fa9010201341f98f9d00ca00fc399408180763dd47d68145298a01949b2803f27e237e439683ef1e8101c60348e9f007600ac7ba8fad00e2282414c407180d23a7c04b802b1eea01c47d4803f006500ae0028d3f0b4a190c0408f27013600ac7cc409b906e48e41639461179213640cf40818596084c97988d8805700ac1368df880f706547d8406980d20012015c00501ca00ac63292fc805700140158f5880673e74a62894c8057001498384ff09ae4964a6881a900564f7a002c005224e4ef401980fb00bf4de40d04033a77a3a7c0a6807b1db6005c6fc805f1f4241ec723803d027600cc91c8f99069a3d347d483af27721d1c8b686af05963ecc0be8f2680673b6c02f8fa120f6391c09d803d277a3a7c6fc8489029a01ec00b8f750eaa3e64094896f00660b540d281a11e4e4f140ff8f9d075a3ea462a872280bf053400284f100f61d2a002c07b000a55a491c8f9901363e8402f8df904d609b47a68f27043a0b2c9798f1080bf108492c8598800b026c7d0807b1db6005c7ba8141013e3eb403680a108424d9492c942b1f3a53147d48dbd0102017c00240a1813e3eb40368edb00f6005c244942b0101027e76d8f750282026c7d0807b002e05349de8e9f03661dac5b3809f1bf248fc20693d5006604a204fc3c3271e00cc9d0409b813e3dd404d93bd1d3e41ec7238edb0276053400b853103661af43b5876f16ce389c7d98fa90796086c9dc8079069e37e40738f4c813f026c9de8e9f20f6391c76d813b007a053403d801703661dac3b88b670d5e3ea47d993b9054a0ae41058df903f23c9c7a68da5059649c204dc07b28563eb41d88edb00a601ec00b808124723ec47d683b11db6005c7d6814300f606cc3b887d125de007c167835509863ea43018927087613ba040ce471f5a0204a62809b007f3dd4102803e81373eb4723803d1db6050ca0d40819db600f47ba834f1e9a050c83b8f7503fe08147938f0703864edc4cb403f807e3c1a03dc47d1f5a121c7d083b11db611ac00b9127030d01c60a380f91a7e07fc10682051e4e3ecc7838533090501b61dd8fa880d7004473e8edb1eea0504173811c807f3dd469f81ff041208347938f4d007e3eca032c05309124d947d0406381b63ea2028cfa9077a1abc7d9401781be3ea2000cfa91b7a055407687c500023ecc0558365008e3e847ce8fad07e64ac4723801383223ec2000c7c50f9e1d243c28fa91b7a036c05c80ed043a0004783820700ca01447d68e47272e39f407c883702f23e6474f809700263e741e08fa1277237e4a158f5923ba11ac26c88d90a56005c79340138e7e4ec2000c5611b7a3ea405c821d00260f0400088e900624f7a009c73f1f5236f406d80b900260f1c7ce83f300d5004e7d085611a7e02e410e83cd0026391c8c286850b6e14dc4a540139f5a3ea46de80db007604fc0098fb100c605fc74f40638e7e018c6de406ba7d23a7c034c17f1f6100063e2873f01b6391c1e183c11f5a3e741f98001016501463e280db01720eac07680651f5a04fc9cb8891087a39f40288fa101023c9a032c3ab07860f1c7d08f9d06b60fcc3f1405d80ba14cc10b8d3f01fe49f202ec04706da) (ReplayFast.packedGroup 6 0x36e46fa813f077a008201ec70b0d5624bca0580411daa13cc7c8402184160254010402d8d5600b401e8173125e0c5c6438f48809f082c2b8403d8c2601ac348402d8e161b2c34a86a10d5a1aac049802d08ae0424283932d0d9600f4309861501720ff425b81a4807b114c018932d0c06252400184c1067e4abc7c88f971f2639dc71f83bb01c2082c49e804f007a48dc29193251c9a13141c4402d81264cb438586cb0d2a1a8435686ab067e4abc7c88f971f260eec04d8f3f01c2082c016829b0c7e15943318e77009e04e47a486030bf617dcac4911b1e423e3c2a387930ae100b601680870ba63d2432382570bee031c822805e81371c2c19f86ad255e3e4c7c88093265a021c365916d0c2618541c180b902960ff471f8ed51cee0b7c07984f3107a4b6478d8f8c8127026c115809281371aac497916d02624cb405c85bd0b661c2c36586950d421ab4084833f255e3e447c98e9d1daa193427993551b71025e7c88bb91f25024e365829b0c7e1144117405786d2114c02b409180122af2040c9a5144d01ee004945880e30024560406f858e052c29f406d8c020c1a035c4b706bd01a60ae809080cb295454b8639144d018e0ef845d0c864aea030c68f0ac9017e56a825280bb16cc107934304b10106198804080af0fac01b4053891a011a028c86b10f24682026c7ed0fde3fcc43591a0808f1c5c00986b880830ca452c403fa6222fa201dc15511cd00ce27e8718801b01f4006402f8d92015a013c3550a1d00367f08bb11d0a3f540068e508027004c38b8027032e0002013c717002605540db8361005e00ec17985a90c4200cc0698345004e13ba017c01302aa06dc1b0802e80771c5c0098155036e0d848b6862080671c5c0098155036e0d842fd824880271c5c0094027804e1c5c2608821094a140c01940278d0a1c5c07e86210b52134c26a846301a605cc90683430076009c1c380390a1e0f341bf40278d0a00d401382dd0c86404a01dc6850752098401a864305b900e6252827e806713041cc86410c9208dc0d140138026143a00bc67f1695004e27e809d0992132c2618355074a004c26c84db199e2a9453585f9240e295c55a85130b9229f411385f5002e2a62009c3a50066132c27e84fb013a130c1aa8697002500ce1d2857f06aa132c27e803309ae0e9401c8883179500e601984d7074a132c54c8039088a4234407887d299d00e61d284cb099229aa019c6ed06aa130c06984ee805f1c5c2fc824880573fa4287801e8053221c21980eb04ad009e228836a804300ec0c940178d862b12009cbf3004e2f72008c027156d00161ab86430c96011c3594001800201940008fb1032a018a000c0111f5a001473e80131c8e03cc00b80291bf23ea48938fb10002123c0bf81951d3e36f429e875b0ebe20b43a4895d084e4f72000c0051cfa004c72380f3026604540088fad000a39f4010846d1f423ea41dd80131c8e04cc01e804f0ea643c40008f75022e07fc1068f071e4e3ecc0e18bc68003001473e804f0026391c01e813300223eb47d483bb0ea643c43a68759004211b47d0846b002e3ec48938001003a082c0fe8fb31e4e2eec8274029802e00447d680131c8e001473e8029092212549354029802e00440158fa11f52449c7d8817f01ca3a7c017840d032a36f401c8029002e00447d680131c8e001473e803f01e604cc01e804f012e1ccc0208359031500be07280111f5a001473e80131c8e534492c802f012636f40198039008200fe0fc803f02aa01e2020c03d24ce505201cc0e5002e13c4aae402b802e00448938421019100a600880051cfa004c72381331f3a53141f9804c802f00447d680291f420ec40098e47002e001473e80f312c500a60088fad0026391c00b80211f6253140028e7d27e20fbc1ff8fa91b7a0eec014802b1d3e00e439e87e70aae10dc6fc840d059900e60088fad000a39f40098e4702662daa015c0f327d244cc29e402980223eb47d480531db500860028e7d002649ac723401780223eb40028e7d0026391c079804f002e00849da8fa88043001473e80131c8e03cc0998017022a1d5c40280111f5a01bc24e401780223eb40028e7d08da3e84235801300ba5312008c0051cfa004c72380f3026634f400c802109e200ac76d8017005241b40d9876b0eda1d643a78849270200442208667050e0ba497a8f750f1e1abc15182071f6500a6010802b1db6005c27880051cfa004c7238133007a013ca0d8fa9004200ac76d801709e2001473e80131c8e04cc1d783bd1f423ecc0d9876b0eb221249c0846b005100ae01c8021808200ac0028e7d0026391c0798133022a49ac3a6846b16ce3ec40108df90972139c0c4840d27ba36f2010c0a3004101060158fa9091a001473e80131c8e3a7c0208edb277e49ac157874d0cf62d9c3b1805100be37e2028c0df27721b94714923e808300ac7d4848d000a39f40098e4701e604cc08a874d0ec62d9c935846b1d3e007c02081a926f237e406a923f0dca10349bf4041800a39f40098e4701e604cc08a874d0ec649ac0d6819509ee36f440b804d012e43041f8883902c900ae7d480051cfa004c7238133009e010404783ab078e0f0c1e58f9d1f423ecc22c845f1f620144424938108de0aac015806102fe3a7c0ca8dbd02d2081c1008f0725b63c9a030cedb0556))) (q (q (ReplayFast.packedGroup 6 0xca44d28a1a8177019c0608a310176291c0628a7f018e0cd2062c0c101760cf401340bb94de03045188067017629ec32f94eb10ca3fcc86f80a514fd030606080c5017a29fa063c65f14dd031619d80268183019c05d8a7b0b86291c05e8a7f004e0c94a008a1a817b02e403340bb94de034c538846314b6019c32f90cf088221ac3f780bb008e12348da8461056e29da05dc0670ac215f4ab68a76817331ac05940b780f2028a059d1fb23ae2872058c81110e218a201bc15d05fd001632186830e064854002929106ae08dc01b81a6815f46ec52240ad867a138c039409f83d23cc204cce0509e6380a04bc5f32aca216c432911c810f10b421540758bb621dc3189107201101ce3d38025804e007c039809f004a00dc04380231462025c03a4087885a179c04382790855021e2f3842d07de021c032806100c60f543cc88f5101a439c24b849520fa1f8440a841709f2034401180bd012e02b46df886304f202ba012c09f00e6009c00f84df098a006c058807d01660094030806b0066123ca9d8d651ad2026440c4025804e007c26f807d016619fc35f85c3016e2974ac28025064e1b5c316809910d902de35f954f182221b452f88c90132145454a40b380ce29c4537901f10ce553a04fc073283a009c00f809f09be003400d80b10166019c5388a6f0d7e123c33d84410cbe553c7c28fbf1ae6219415687368167009c00f8073013e137c00d941d001a10b4059806100d6123c7f040b3804e007c2e180b304f20c844228725251e2872059c5c3085a553c436886f10461c9c19084f904ee06b42c340b1946628c451a8c1100c9027e039809f146628dc5188c1500c9027e0398027013e025c0588075948e019c5378a73051e170c32f844300ea24d2058c027003e025c2168fba815f079c84b40ad80be292460a8a4c812f0c9c04b805f148e3054524409f80460c7403e8fa480e728fc0488a7b151601cc5518271237e29540118a6880e70244013801f1516197c53d84df152e123c0399117004a29a413391b8804f1e9c013809f09aa2a8a04fc0a5004e1c3488884d909b6024455c8a7b152e29542fa8a270cc20a24126407f82f601fa013c70d09b2006c056809f004d02b63868048804f1c3426c801b004d02ae0f883fa81534a8c00e40a786765172052c70d01470c7400040a1804e027e0db92a2813b03b4951409b85ce49341a881cd04ee063a029c56100a5025e51b83271499002600480ee812b0024acd40938012517a046c00928d1021e00488d080f3002438c406b80122a62033c00914f901960048a4080c70024552406180122a3202fc00914ad015e0048aba807b00245fa403b801228a201bc009099d00ce0048a6a805b002455a402180122e92006c0090d96003431f8285005a0b9401084e109be1c34385801f004a03bc2a08972804b00245248a5714aa291c6088a4a80430104004802114b228ac4d28ac0804300241018a4918ea295a006c02d0d961a5435086ad0d56112c22886890076023417a84b5006600840e181df083e262c012800d006d008625a803b05ea055404686a10d2a1b2c34484510896008401686ad0d561fe401e803709761bec11f4037a55e0d0402b8037151d015e7df8fb508b6392201ec4bd034500ee25a800908a200840168453045e1a8434a86cb0d12112c32b86ab05ca00cc01d803d03da221c472800d0082015c38b833301de00dc46780650b864ba486b833680af002438c85d30d310036365844b0caa1ab4386870b09c230b400691bb274d0036204800c807b1b2c32a86950d5a1aac17181cb00c60d0c127870d0e161bf4a3b83fd07ca0f7c7f6944f001900ee47393e1039500de0048a49143a2a342058a8080671144229822f02da015c01b80b7034602b42828964805b0c74010c6a100661b2c01086950d121c3401686ad012612f401d8155221e019a01dc693003d008635086950d961a24019870d005a008426284b709721bfc37d84e10b4a00ec0439047034201f43268f911dae0d347a2403b8d5a1aac15582f5007a065401d403d807a2eb40d09259003e01f473c8ed71e063e9c7208fa31c56081c1df82af091e2eba01dd10f04a900ce0048021006601841a180411f2900b6004806100421b2c34a86a10d560864016810900761c64019817100be54542aa93cd05260bd41bd85050d1243cc03c405f805a1b2c25e863e807700b40b886950d961a840848061097a12fc37f86fb09c218fc9e682c10b26032c02f402d80421a54350802d00d600ec26a8093834a05540c1406b8d961a2201dc0090e3214140d2402d8012008427e803304321b2c25586a10d561bfc25b84b509be1bec270863f0caa071ca8a9407047a17648c780a7296650f401d829527be00b400f403b807605440d0406186be0024010803302e61bfc913403d807a39ec0998e42807b04e45cf402d805a00f4791826d1bed00f601e8d871ba2376c06d925a807b00f41368da8807b09b474988571cc100b67c88db91d3a37d442b8e768043008401687170e161a843569249007a007c0308041012d018614884a710560c5422880a8807b492436582bf0592018425a838080431ab4385802d0d5624bca058343004201047c940218d421a543858717005a1aac497940b0686007c17a86cb007a04dc4b28403008238fc79f8f911f2e) (ReplayFast.packedGroup 6 0x5e04880b9157d001600b80050cfe1c1430085e10f4e008454b8027003e00ac0354021802e1e9c0028279152d005e002867f0e0a18043d3804b007a013401a8017085a0e347ec4017809a013c3d3801704f2007407392a2802f1e9c33f87050c02001400b8035009e01340259111008e00a47e0803f091e0b2c35c802117222b82014c0291c0a09ac00e92a3013a03ac06789588053083c2d985a30052027494c40298092123c0f282ab0b66168c9519319042203ac0148fe912b200c401c819d1e22017472782af1d05011e027804b0f4e0fec04e8057033209b40284017807a19fc3828601002e0e340174017809e19fc8888c4f009a00f402587050c02005c0238f2d1fb607a42478b1c808f19fc00287050c021e9c01a4017885a011c2b08563002e027c51d404d80a6012c247803d0cfe1c1430087a7009a0e345d1404d8f4e19fc3828601000a00d47dc804b009e001433f87050c021e9c8888035009a007404e8ee709e63f6201ad11127220ea41d38035011e4a440554053809e00f4002867f0e0a18043d391111f8229ec1c68fdb27220e9c702808904d602a2027c0050cfe1c14300801b007a1e9c027802f144e1e6c0538a3e809f4444002867f0e0a18043a0801b007a1e9c52a802f065207ca01ec67f0e0a180488887a7000a014c00d804b004e01bc01e89f50e821e4c81992a5177a0a0c8d68daf003a03741a681af009e3f12037c7a7000a014c01386af079601bc6d689ee80df0f2c954405d88da01dcab482cb1d2a3cc46f48eb880af02646f0405380ae012c33f87a72222014c00e9291013a066483183290cd6294c35a80a70e05015e025867f0e0a16cc3d391110d72014c00e8703013a06641948a53063a20aa029c279007a2ef4029848f1f81014e1a691ac80a33ccc79884f31d71013630085a304ca09ac7968dff26f20172025c027003d011e2168413108e213a01fd1611f71001637680130f4e19fc382860109be001401f8a550b8600bc5268c83149100fe3d386ed007e004c021c329010100fe01f84df0dda004c45b88bb081d00fe33f87050c021bb4009802f0b8614ea015c087005d001633f8705004e0c748e49219000a27b4076807e800b19fc38285b3063a0c4c3d380a709be009c0158023000900ae01584a30cfe1c1418e85b30b4627bc05388e704ad00ae33f831d243247243d380a70d621ad41108703007e062401540398bc610c435c4013801201c2005c00b036a06dc1b08503008d002e23180d30e2e0e9402188a9114a297c0dd84f11dde297432f91fb088221ac3f78039003a012cacb80dd0026002c353806f091a3fac745846508c2082c09983b9283500e623183a5008629748fd88710e5221947f9827700720b941a88325004e5584536403988c6034c38b83a50086297c52e91fb10da442c39d8eef115222942788f8b0282013401c85610afa160c2bc8f2925c629945338fe51e8e3f4c478884f0185013638b808b010a07ea021c7170086022c04281b503f5010e021804b0072160c13f4039809600e4023404b8e2e3e2c00e834f1dde06d40db83610741010e38b84630026002c3538159094a1a6c07e94b10c4208dc71a400f8b962d24419400b8d5e004a004c04d0122024c33f80430cd6002438686a3003a0d540f0929103b6143a004c04d0126014441180910bd2007ca7b80330046007c0218051104601340498091009600bc21685890ac200ec2f494f7006619ac2eb901d20fa017c004800b0dce0b940f280650a9251dc007805720ea151c7cf404b809a024c0288823012217a4a7b80330086442c83e86c90c020f6c025806d00be002c3ce81e5017e512402b80030ac21094271838b16f201aa001c5d70cd649e480e823504760df4001822e808701340498051104641f404885e9005a17040ba860b0c1a015c2b0947703ca002c02f80430e1a014a021c04d0122014483e8093104617a42e0860b0ac205d402b947703ca002c02f94b30bfa183400e9207252241bc01a804300a7007ca7b842d01050146028801f0f5a0294029805e80a3014402f87ad00a50146026809100a210b4017842f009600ca041c033009600ba028c81900a201ac80f806080a30144031880d00c21e64033c4e3005d014e9d4803a80a3206427a8061091e137c035404d809a018c033806b088a014c02f86c3199e1c2c016803b051219949d487ab28f60142033c03b09c600bc029805f009a018c168806080a700ec0308667009a018c22186c30e16279403289d100a3220c02b404d80a2013400f84df199e1c2c27089e500d600b4017806500c24634019895700761e6c02b405189be01ac03085f900a2147411185d100be1b14385808d00760a2459c87ad0f5619fc270907d058a00bc02b85f50af2162a028c03309be0184026801f00d6333c270802d231a00ba026c4d500c6333c2318061005a00cc499805322f100be05e8a7f00ce00bc06080a714622c9450d402f8182019c53d804d14de02e40598a7f10ca137c66787a70e16439c53980011ff60c2404183cf0ba200ba026ca7b14e229bc22080bb003e123c0638a7f0ce6031403380510fee11c41c5804d2ab20db429c8c9714ee1b6c53c40c78176007c0338a6f14e20304059886b0fde333c3d3870b14ee0004273915d06120b0c52d40c5818e019a060ca4700ce)) (q (ReplayFast.packedGroup 5 0x1ed431a800f10ca0f3c50c902f098a01a41804013802600b60168009183221b483e85c312361e5426a88d4805b002460c886d104641f42e1801f293a1e5421791bb1149009e0138009005a02e4521402d85f200b451a803b003a02b201dc897113200e62078008805b2854004802d00672f6c947402d85f20074016833d00e500b626d846b05f213840128610804f002418680238012005632f87308027002c004c02300be0024a3f80090026018c011805f0522018418e822d2362005418c402380260f5c01d400980ca00240168061004e01ac22080230075009e0308009005a014c0328013065e00ec011843f0886018c268801f23721374019802f0b92543484390e28047004c33a86c1189a21dc86d80128013009c02b80530076176411686cd00120194009832f0cea008c0b58429006600e401785f1213e21e466b8d6300860b6403194cd00c1010e00980650cea0cbc00485f1213e21ec3f08053003e4bac1c5920900f6192c02140278012004c0328675065e428443f872910f21e44029803b050e0b9c2f282bd00ae17640008ff506a6009c13b827d09e2508c0e682a30542199c9e94057863a014e032805f051e004c33a9250802f180c00b400d8c060282005c00b0019014604d800c809f180c04a4007800e0032026c83d0019012e898800c808f07bc0064043a61e003201fc529001900f6667800c80730ce400640358a360032018c539001900ae3d3800c8053245400640278c0601e2012c70b001900762fc800c8037174c00640178dda00342f4801d0e1a005c13b9215014e0c740b58127004a4c44381906f0562016400d40258dfe007200dc031003d005e0068279003a1bfc004801d014e1c3400f800d0bd2005c300802a802f003400b8025003601641968b251ea2287c2478a1c803b029400685e9004e007c13c801d0052138c37680318056004a014c00506761c0c006801b06ae45ba013c00506160002010c02729b50066364806c801b2a2c04880430019005e2718024801b00340ae802100322954048801712e621bc393886b0fde13c432f84df09c22a5c8d69225203e06b4086807d063a13140d2401994aa0084006815d0122197c5518973088621ac43290e7207a00bc053831d00324af45138a3f01221afc90e92f515720e7c54b40218122197c36a88651fe6008400b84f1016d0086ab08b72801b00840488a5512e621947f99561157e137c048897310ca197c35f8a970882029c0b98a3f144e4bd41738c8d001a31da010caa30122197c84086d4802f007c00b802109b22a5a010c01709aa2a8c0528a55004e0c9426d802f2a462044886878d144d) (q (ReplayFast.packedGroup 4 0x1400180b914b1000e0028009142e4a3c43688230bd2003400f827929ee29142e18321005e0f6c300949d086a01141de85610d9221bc393886521ce41f444e88a10032088c0018a5102ea15ac52994f128ee292c27081e5149a09cc99e923f00b64752006c009000a285c330800d0d46127c52c8a4b0ce6006a006c009000a285c94788651fe60034ab08a58801b1c340068048803701049744013800a00245268055148900160028012800f00240598a8f10ca110c873903d005e001c008804d08310016002800906522694449888f00720092007c4e71de216fc01440058026009c007800500420c9400486c90056006c449888f143e00e4005801d0096139c51289950b8e19743da8a1910da00d439d803e8037003c0098027000a0084192801a8057002451094010b8e170c54f801d00950016009800f000a0c9401580130012138c017831b03b202c2015c009134a2882009c00f005628ac1448013001100ae004832b082a01d451040138a82475a007c009001e00cc007801300360c94015401b934a0022009c00f0512002433082f900265234140858f008200da009c00f00120be40208097001202d4536400f801200b4009800f1456006c34f8a18803728ac140858f02ba40a2007c01b0012007401e84e1144a00bc11385f50cba) (ReplayFast.packedGroup 3 0x1c0008009000a02e452c800328fe290a001c001001202e40018a8f23f621c4394886b0f2228ac0028a5900460cb402840078002008c00180090016007c00280b310d61fbc3c8800f14b228ac5478aa7001a1b34018804706da0734aac924d1536290c3418291000d003e05c8008801b00040088aa68003000c004800b003e0014364801d004a00f4000800d14a229243da886521ce005452680130f32019c007401580121ed443587ef000a137c525915d015d003600180250145000e0068003002e2a3c0278001063a000a006c331001200544c740038012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30952 : (runProg 6 (evenMask 217) (s30952,get4 s30952 0) p30952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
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
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h46 h64 h78 h79 h86 h87 h90 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30952 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z4707,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u104 104),Z5935,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2846 117),(R (R Z7023 u46 46) u104 104),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z166 68),(R Z3910 u90 90),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1224 86),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7264 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4305 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),(R Z5401 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 Z2486 111),(R Z6490 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u111 Z3256 111),(R Z7522 u30 30),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u78 Z683 78),Z4540,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1760 u106 106),(R Z5664 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2707 124),(R (R Z6700 u46 46) u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3498,(R (R Z7719 u46 46) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u111 Z2021 111),(R Z6026 u64 64),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R Z2910 u104 104),(R Z7078 u46 46),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4067 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1309 u30 30),(R (R Z5031 u15 15) u79 79),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u124 Z2276 124),Z6318,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3091 124),(R Z7369 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z517,Z4366,Z517,Z517⟩,⟨(R u78 Z1536 78),(R Z5465 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6537 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,(R Z7588 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),(R Z4572 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1813,Z5707,Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z6792 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3585,(R (R Z7753 u30 30) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1113 86),(R (R Z4964 u15 15) u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2086 57),Z6126,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R (R Z7131 u30 30) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4096 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1369,(R (R Z5056 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2346,(R Z6377 u104 104),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7428 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4417,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5522 u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2611,(R Z6577 u104 104),Z2611,Z2611⟩,⟨Z3380,(R Z7644 u30 30),Z3380,Z3380⟩⟩,⟨⟨Z833,Z4628,Z833,Z833⟩,⟨(R u68 Z1848 68),(R Z5782 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),(R Z6855 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3633,(R Z7790 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u23 Z1130 23),(R (R Z4994 u15 15) u79 79),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R Z2157 u46 46),(R Z6193 u30 30),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2953 57),(R Z7217 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4268 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1392,(R (R Z5363 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u111 Z2441 111),Z6430,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3200,Z7459,Z3200,Z3200⟩⟩,⟨⟨Z619,Z4496,Z619,Z619⟩,⟨(R u65 Z1692 65),Z5553,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6650 u64 64),Z2666,Z2666⟩,⟨Z3430,(R Z7672 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u86 Z903 86),Z4674,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1907 117),Z5841,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R Z6945 u64 64),Z2806,Z2806⟩,⟨Z3684,(R (R Z7833 u46 46) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3735,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),Z4718,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z5970,Z1975,Z1975⟩,⟨(R Z2880 u64 64),(R Z7036 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z170 68),Z3958,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z6278 u46 46),Z2235,Z2235⟩,⟨(R u121 Z3038 121),(R Z7286 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4309 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z5411 u90 90),Z1475,Z1475⟩,⟨Z2493,(R Z6494 u30 30),Z2493,Z2493⟩,⟨Z3293,Z7531,Z3293,Z3293⟩⟩,⟨⟨(R u78 Z687 78),Z4552,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1764 u106 106),Z5681,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2721 53),(R Z6725 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3506,(R Z7728 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z2033,(R Z6061 u30 30),Z2033,Z2033⟩,⟨(R u57 Z2917 57),(R Z7091 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4075 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1314 u30 30),(R (R Z5036 u15 15) u79 79),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6334 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3095 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4375,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5482,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2581,(R (R Z6545 u30 30) u104 104),Z2581,Z2581⟩,⟨Z3339,(R Z7599 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z703 78),(R Z4582 u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1817,Z5732,Z1817,Z1817⟩,⟨(R u117 Z2740 117),(R Z6808 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3591,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1117 86),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2102 57),Z6138,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),(R Z7141 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R Z4106 u15 15) u79 79),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1374,(R Z5321 u90 90),Z1374,Z1374⟩,⟨(R u78 Z2389 78),Z6394,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7434 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4469,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1611 32),Z5528,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2634,(R Z6600 u64 64),Z2634,Z2634⟩,⟨Z3386,(R (R Z7648 u30 30) u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z851 65),Z4644,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),Z5806,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3641,Z7801,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1136 23),(R (R Z4998 u15 15) u79 79),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R Z2162 u46 46),(R Z6210 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7228 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4275 u90 90) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1396,(R Z5372 u90 90),Z1396,Z1396⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z6448 u64 64),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩,⟨Z3208,(R (R Z7475 u46 46) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4506,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1703 65),Z5565,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,(R Z6655 u104 104),Z2678,Z2678⟩,⟨Z3446,(R Z7678 u46 46),Z3446,Z3446⟩⟩,⟨⟨(R u23 Z935 23),Z4686,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u117 Z1914 117),Z5849,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z6965 u104 104),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3692,(R (R Z7845 u46 46) u64 64),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z4731,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R Z2885 u64 64),Z7044,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4058 u15 15) u79 79) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1274 121),(R (R Z5021 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z6292 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3083 124),(R Z7306 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z456,Z4314,Z456,Z456⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨Z2507,(R Z6510 u104 104),Z2507,Z2507⟩,⟨(R u124 Z3301 124),Z7567,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4560 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1788,Z5688,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6736,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3566,(R (R Z7735 u30 30) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R Z4955 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R Z6086 u46 46),Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z7109,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1346,(R (R Z5041 u15 15) u79 79),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u47 47),Z6350,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3099 124),Z7402,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z546,Z4394,Z546,Z546⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5493,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2600,(R (R Z6553 u30 30) u46 46),Z2600,Z2600⟩,⟨Z3353,(R (R Z7622 u64 64) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u32 Z778 32),(R Z4587 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1827 4),Z5749,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6824,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3613,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R (R Z4973 u15 15) u79 79),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),(R (R Z7159 u46 46) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4115 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1378,(R Z5333 u90 90),Z1378,Z1378⟩,⟨(R u111 Z2428 111),(R Z6409 u30 30),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7442,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4476 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5535,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2647,(R Z6614 u46 46),Z2647,Z2647⟩,⟨Z3415,Z7655,Z3415,Z3415⟩⟩,⟨⟨Z879,Z4652,Z879,Z879⟩,⟨(R u53 Z1874 53),Z5817,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2782 117),(R Z6891 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3647,Z7810,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1151 23),(R (R Z5003 u15 15) u79 79),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2210 u47 47),(R Z6232 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7238 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z387,(R Z4281 u90 90),Z387,Z387⟩,⟨(R Z1418 u60 60),(R Z5384 u90 90),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2454,(R Z6455 u30 30),Z2454,Z2454⟩,⟨(R Z3233 u64 64),(R Z7488 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),Z4512,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1729,Z5571,Z1729,Z1729⟩,⟨(R Z2691 u60 60),(R (R Z6672 u64 64) u104 104),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3472,(R Z7688 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R Z966 u87 87),Z4692,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R Z6981 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2003 u47 47),(R Z6006 u104 104),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2906 u104 104),Z7071,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4063 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1280 121),(R (R Z5027 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u60 60),Z6306,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3087 124),(R Z7342 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4340,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1498,Z5446,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6530 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3314 u96 96),(R Z7578 u30 30),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4567 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1799,Z5696,Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R Z6747 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3575,(R (R Z7740 u30 30) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R u86 Z1105 86),(R (R Z4959 u15 15) u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2053,Z6110,Z2053,Z2053⟩,⟨(R u57 Z2929 57),(R Z7117 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z4090 u15 15) u79 79),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1358,(R (R Z5047 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u111 Z2325 111),(R Z6362 u30 30),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u124 Z3103 124),(R Z7422 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4408,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u23 Z1571 23),Z5504,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2607,(R (R Z6565 u30 30) u64 64),Z2607,Z2607⟩,⟨Z3372,(R Z7639 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4608,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1834 4),(R Z5772 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),(R Z6839 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3619,(R Z7781 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3841,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R (R Z4978 u15 15) u79 79),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2145,(R Z6168 u64 64),Z2145,Z2145⟩,⟨(R u121 Z2945 121),(R Z7187 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4120 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1388,(R Z5355 u90 90),Z1388,Z1388⟩,⟨(R u111 Z2433 111),Z6418,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7449 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z592 68),Z4488,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z5541,Z1659,Z1659⟩,⟨Z2660,(R Z6630 u104 104),Z2660,Z2660⟩,⟨Z3422,Z7662,Z3422,Z3422⟩⟩,⟨⟨(R Z889 u22 22),Z4669,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u53 Z1891 53),Z5831,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6916 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3675,(R (R Z7822 u64 64) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5007 u15 15) u79 79),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u111 Z2220 111),Z6250,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3014 57),(R (R Z7251 u30 30) u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4292 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R Z5396 u90 90),Z1447,Z1447⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6474,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u111 Z3243 111),(R Z7511 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u78 Z679 78),Z4532,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1738,Z5656,Z1738,Z1738⟩,⟨(R u124 Z2697 124),(R Z6686 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3488,(R Z7701 u46 46),Z3488,Z3488⟩⟩,⟨⟨Z970,Z4702,Z970,Z970⟩,⟨(R Z1949 u46 46),Z5868,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2834 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3730,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z4708,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u104 104),Z5954,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,(R (R Z7026 u64 64) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z167 68),Z3926,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u111 Z2228 111),Z6266,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7277 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4306 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),(R Z5402 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2487 111),(R Z6491 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u111 Z3257 111),(R (R Z7525 u30 30) u104 104),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u78 Z684 78),Z4546,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1761,(R Z5666 u106 106),Z1761,Z1761⟩,⟨(R u124 Z2709 124),(R Z6710 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3500,(R (R Z7722 u64 64) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3778,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1023,Z1023⟩,⟨(R u111 Z2023 111),(R Z6028 u64 64),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2911 u104 104),(R Z7081 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4068 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1310 u30 30),(R (R Z5032 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2278 124),Z6322,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3092 124),(R Z7382 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z529,Z4368,Z529,Z529⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z5472 u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2560,(R Z6538 u30 30),Z2560,Z2560⟩,⟨Z3323,(R (R Z7591 u30 30) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z700 78),(R Z4573 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1814,(R Z5713 u106 106),Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z6794,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3586,(R (R Z7754 u30 30) u104 104),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3826,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1114 86),(R (R Z4965 u15 15) u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2089 57),(R Z6129 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7132 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z311,(R (R Z4098 u15 15) u79 79),Z311,Z311⟩,⟨Z1370,(R Z5315 u90 90),Z1370,Z1370⟩,⟨(R u78 Z2378 78),(R Z6378 u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7430 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4418,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5524,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2613,(R Z6578 u104 104),Z2613,Z2613⟩,⟨Z3382,(R Z7645 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4629,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R Z5785 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2755 53),(R Z6859 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3635,(R (R Z7793 u46 46) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3868,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u23 Z1132 23),(R (R Z4995 u15 15) u79 79),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨(R Z2158 u46 46),Z6198,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2954 57),Z7220,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4272 u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1393,(R Z5366 u90 90),Z1393,Z1393⟩,⟨(R u111 Z2444 111),(R Z6434 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3205,(R Z7460 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4497,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1694 65),Z5559,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R Z6652 u64 64),Z2667,Z2667⟩,⟨Z3441,(R Z7673 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z914 u90 90),Z4676,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u117 Z1909 117),Z5842,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2807 53),(R Z6958 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3689,(R Z7835 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),Z4720,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1976 u104 104),Z5974,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2881 u64 64),Z7038,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),Z3970,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1244 57),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z6286,Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R Z7289 u46 46) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z436,(R Z4310 u90 90),Z436,Z436⟩,⟨Z1476,(R Z5414 u90 90),Z1476,Z1476⟩,⟨Z2496,Z6498,Z2496,Z2496⟩,⟨(R u124 Z3295 124),(R Z7538 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4553 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R u53 Z2722 53),(R Z6730 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3536,(R (R Z7729 u46 46) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2036,Z6070,Z2036,Z2036⟩,⟨(R u57 Z2918 57),(R Z7094 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4076 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1341,(R (R Z5037 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,⟨(R u124 Z3096 124),(R Z7397 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z543,Z4378,Z543,Z543⟩,⟨(R u32 Z1557 32),Z5483,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2582,(R (R Z6546 u30 30) u104 104),Z2582,Z2582⟩,⟨Z3341,(R Z7604 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z704 78),(R Z4584 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1818,Z5733,Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z6819 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3593,(R (R Z7759 u30 30) u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u86 Z1118 86),(R (R Z4970 u15 15) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2121 121),Z6142,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2938 121),(R Z7144 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R Z4108 u15 15) u79 79),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1375,(R Z5323 u90 90),Z1375,Z1375⟩,⟨(R u78 Z2390 78),(R Z6398 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7435,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4470,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1612 32),Z5530,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2635,Z6602,Z2635,Z2635⟩,⟨Z3390,(R Z7650 u30 30),Z3390,Z3390⟩⟩,⟨⟨Z859,Z4646,Z859,Z859⟩,⟨(R u68 Z1864 68),Z5809,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6877 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3642,(R Z7803 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1137 23),(R (R Z5000 u15 15) u79 79),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2189,Z6214,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7229,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4276 u90 90) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1399 32),(R (R Z5375 u90 90) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z6450,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,⟨Z3209,(R (R Z7478 u64 64) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z631 78),Z4508,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2679,(R (R Z6658 u46 46) u104 104),Z2679,Z2679⟩,⟨Z3469,(R Z7681 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z941,Z4688,Z941,Z941⟩,⟨(R u117 Z1917 117),Z5852,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z6970 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3696,(R (R Z7851 u46 46) u64 64),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),(R Z5989 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2894,(R Z7052 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z175,(R (R (R Z4059 u15 15) u79 79) u90 90),Z175,Z175⟩,⟨(R u121 Z1276 121),(R (R Z5022 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z6294,Z2249,Z2249⟩,⟨(R u124 Z3084 124),(R Z7322 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4321,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1495,Z5429,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6514,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3302 124),(R Z7568 u30 30),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4564 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1789,Z5691,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6740,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3569,(R Z7736 u30 30),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2047,(R Z6098 u64 64),Z2047,Z2047⟩,⟨(R u57 Z2926 57),Z7110,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4086 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1347,(R (R Z5043 u15 15) u79 79),Z1347,Z1347⟩,⟨(R Z2320 u46 46),Z6354,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3100 124),Z7403,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4398,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u23 Z1564 23),Z5495,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2601,(R (R Z6554 u30 30) u46 46),Z2601,Z2601⟩,⟨Z3355,(R Z7626 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4588 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1828 4),Z5752,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z6825 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3614,(R (R Z7768 u30 30) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1122 86),(R (R Z4974 u15 15) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 Z2128 121),(R Z6154 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),(R (R Z7162 u64 64) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4116 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1381,(R Z5339 u90 90),Z1381,Z1381⟩,⟨(R u111 Z2429 111),(R Z6410 u30 30),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7443 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4480,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5536,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩,⟨Z3417,(R Z7656 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R Z885 u22 22),Z4656,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1879 53),Z5818,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6900 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,⟨Z3649,(R (R Z7814 u46 46) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1152 23),(R (R Z5004 u15 15) u79 79),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2212 u47 47),Z6234,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7242 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4284 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 Z1429 124),(R Z5389 u90 90),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2472,(R Z6456 u30 30),Z2472,Z2472⟩,⟨(R (R Z3234 u47 47) u64 64),Z7501,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4514 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1734,Z5583,Z1734,Z1734⟩,⟨(R Z2692 u60 60),(R Z6673 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3475,(R (R Z7691 u30 30) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z967,Z4693,Z967,Z967⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6991 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4941 u15 15) u79 79) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u111 Z2014 111),Z6010,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2907,(R Z7072 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4064 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1282 u90 90),(R (R Z5028 u15 15) u79 79),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2267 u60 60),(R Z6309 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3088 124),(R Z7352 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z493,Z4346,Z493,Z493⟩,⟨Z1499,Z5453,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6532 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,Z7579,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z696 78),(R Z4568 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1802,Z5697,Z1802,Z1802⟩,⟨(R u53 Z2731 53),(R Z6763 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3577,(R (R Z7744 u30 30) u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1107 86),(R (R Z4960 u15 15) u79 79),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2055,Z6114,Z2055,Z2055⟩,⟨(R u121 Z2930 121),Z7119,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4091 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1363,(R (R Z5049 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u111 Z2332 111),Z6366,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3104 124),Z7423,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4413,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1592,Z5505,Z1592,Z1592⟩,⟨Z2608,(R (R Z6566 u30 30) u64 64),Z2608,Z2608⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨Z811,Z4616,Z811,Z811⟩,⟨(R u4 Z1836 4),(R Z5778 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R (R Z6844 u30 30) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3620,(R (R Z7783 u46 46) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z4991 u15 15) u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2151,Z6174,Z2151,Z2151⟩,⟨Z2946,Z7190,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R Z4256 u90 90),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1389,(R Z5356 u90 90),Z1389,Z1389⟩,⟨(R u111 Z2435 111),Z6422,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7452 u30 30) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z595,Z4490,Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z5543 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2661,Z6634,Z2661,Z2661⟩,⟨Z3424,(R Z7663 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R Z890 u22 22),Z4670,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u117 Z1900 117),Z5834,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R Z6922 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3677,(R Z7826 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1200 32),(R (R Z5008 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2221 111),(R Z6253 u30 30),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3015 57),(R Z7252 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4293 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,(R Z5397 u90 90),Z1464,Z1464⟩,⟨(R u111 Z2481 111),(R Z6478 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R u111 Z3245 111),Z7514,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u78 Z680 78),Z4536,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1741,Z5657,Z1741,Z1741⟩,⟨Z2698,(R Z6688 u64 64),Z2698,Z2698⟩,⟨Z3489,Z7703,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z973 4),Z4703,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1955,Z5871,Z1955,Z1955⟩,⟨(R u117 Z2835 117),(R Z7008 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z4714,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1973 u104 104),Z5958,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2865,(R Z7030 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z168 68),(R Z3934 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1235,Z1235⟩,⟨Z2230,(R Z6270 u104 104),Z2230,Z2230⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7279 u46 46) u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z5406 u90 90),Z1473,Z1473⟩,⟨(R u111 Z2490 111),(R Z6492 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3259,(R (R Z7527 u30 30) u46 46),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z685 78),Z4548,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1762 u106 106),(R Z5671 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2710 124),Z6716,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3503,(R Z7723 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R (R Z4946 u15 15) u79 79) u90 90),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R Z2026 u104 104),Z6030,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2914 57),(R Z7085 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4073 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1311 u30 30),(R (R Z5034 u15 15) u79 79),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2285 124),(R Z6326 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3093 124),(R (R Z7384 u46 46) u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z535,Z4373,Z535,Z535⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨Z2573,(R Z6541 u30 30),Z2573,Z2573⟩,⟨Z3331,(R Z7595 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z701 78),(R Z4574 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1815,(R Z5715 u106 106),Z1815,Z1815⟩,⟨(R u117 Z2738 117),Z6798,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3587,(R (R (R Z7755 u30 30) u46 46) u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3827,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1115 86),(R (R Z4967 u15 15) u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2095 57),(R Z6130 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4100 u15 15) u79 79),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1372,(R (R Z5317 u90 90) u106 106),Z1372,Z1372⟩,⟨(R u78 Z2383 78),Z6382,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7432,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4419,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5525,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2618,Z6582,Z2618,Z2618⟩,⟨Z3384,(R (R Z7646 u30 30) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5788 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z6868 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3637,(R Z7796 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1134 23),(R (R Z4996 u15 15) u79 79),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2159 u46 46),Z6202,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7221 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4273 u90 90) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,(R Z5368 u90 90),Z1394,Z1394⟩,⟨(R u111 Z2448 111),Z6442,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3206,(R Z7467 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4498,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1698 65),Z5560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z6653 u104 104),Z2670,Z2670⟩,⟨Z3443,(R (R Z7674 u46 46) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z917,Z4677,Z917,Z917⟩,⟨(R u117 Z1911 117),Z5845,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2808 53),(R Z6961 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3690,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),Z4729,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,Z5978,Z1977,Z1977⟩,⟨(R Z2883 u64 64),Z7042,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3971,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1245 57),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R Z6289 u64 64),Z2242,Z2242⟩,⟨(R u121 Z3040 121),(R Z7292 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨Z1478,(R Z5417 u90 90),Z1478,Z1478⟩,⟨Z2499,Z6502,Z2499,Z2499⟩,⟨(R u124 Z3296 124),(R Z7545 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4556 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1782,Z5686,Z1782,Z1782⟩,⟨(R u53 Z2723 53),Z6733,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3540,(R Z7733 u30 30),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4952 u15 15) u79 79),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2038,(R Z6077 u104 104),Z2038,Z2038⟩,⟨(R u57 Z2920 57),Z7107,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R (R Z4080 u15 15) u79 79),Z225,Z225⟩,⟨Z1342,(R (R Z5038 u15 15) u79 79),Z1342,Z1342⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6346 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u124 Z3097 124),Z7399,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4382 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5487,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2585,(R Z6549 u30 30),Z2585,Z2585⟩,⟨Z3351,(R Z7617 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4585 u106 106),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5736,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),Z6821,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3594,(R (R Z7762 u30 30) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1119 86),(R (R Z4971 u15 15) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2123 121),(R Z6145 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),(R Z7151 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,(R (R Z4113 u15 15) u79 79),Z334,Z334⟩,⟨Z1376,(R Z5326 u90 90),Z1376,Z1376⟩,⟨(R u78 Z2394 78),(R Z6400 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7438 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4473 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1614 32),Z5531,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2639,(R Z6606 u104 104),Z2639,Z2639⟩,⟨Z3412,(R (R Z7651 u30 30) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z864,Z4648,Z864,Z864⟩,⟨(R Z1865 u104 104),Z5810,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2780 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3644,(R (R Z7804 u46 46) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1146 23),(R (R Z5001 u15 15) u79 79),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2198,(R Z6218 u46 46),Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R Z7234 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4277 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),(R (R Z5376 u90 90) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6453 u30 30),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3211,(R Z7484 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z632 78),Z4509,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,Z5568,Z1712,Z1712⟩,⟨Z2689,(R Z6666 u104 104),Z2689,Z2689⟩,⟨Z3470,(R (R Z7684 u46 46) u64 64),Z3470,Z3470⟩⟩,⟨⟨Z958,Z4690,Z958,Z958⟩,⟨Z1919,Z5855,Z1919,Z1919⟩,⟨(R u53 Z2818 53),(R Z6972 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,Z5998,Z2000,Z2000⟩,⟨Z2900,(R Z7067 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4060 u15 15) u79 79) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1277 121),(R (R Z5024 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2253,Z6298,Z2253,Z2253⟩,⟨(R u124 Z3085 124),(R Z7331 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4328,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1496,Z5430,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6518 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3304,Z7576,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z693 78),(R Z4565 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1790,Z5692,Z1790,Z1790⟩,⟨(R u53 Z2727 53),(R Z6742 u104 104),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3570,(R (R Z7737 u30 30) u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3797,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1103 86),(R (R Z4957 u15 15) u79 79),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2050,(R Z6100 u64 64),Z2050,Z2050⟩,⟨(R u57 Z2927 57),(R Z7112 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4088 u15 15) u79 79),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1349,(R (R Z5045 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u111 Z2322 111),Z6358,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u124 Z3101 124),(R Z7410 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4402,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,Z5498,Z1566,Z1566⟩,⟨Z2602,(R Z6561 u30 30),Z2602,Z2602⟩,⟨Z3357,(R Z7633 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z797 78),Z4600,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1831 4),(R Z5763 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6828 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3615,(R Z7772 u46 46),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z4975 u15 15) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2131 u106 106),Z6162,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2943 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4117 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1384,(R Z5352 u90 90),Z1384,Z1384⟩,⟨(R u111 Z2430 111),Z6414,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7444 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4484,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5538,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z6626 u64 64),Z2658,Z2658⟩,⟨Z3418,Z7658,Z3418,Z3418⟩⟩,⟨⟨(R Z887 u22 22),Z4660,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1885 53),Z5822,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),Z6904,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3651,(R (R Z7819 u46 46) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1153 23),(R (R Z5005 u15 15) u79 79),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u111 Z2216 111),Z6246,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3012 57),(R Z7247 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4288 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 Z1430 124),(R Z5390 u90 90),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6462,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7502 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z644,Z4520,Z644,Z644⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨Z2693,(R Z6674 u46 46),Z2693,Z2693⟩,⟨Z3477,(R (R Z7696 u30 30) u64 64),Z3477,Z3477⟩⟩,⟨⟨(R Z968 u87 87),Z4695,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1945 u46 46),Z5864,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6992 u30 30),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2018 111),(R Z6014 u46 46),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2908 u104 104),Z7073,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4065 u15 15) u79 79),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1296,(R (R Z5029 u15 15) u79 79),Z1296,Z1296⟩,⟨(R Z2268 u60 60),(R Z6310 u30 30),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3089 124),(R Z7353 u30 30),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4350,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5454 u106 106),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6533 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3318,(R Z7582 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z697 78),(R Z4569 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1803,Z5701,Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6781,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3581,(R (R Z7747 u30 30) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1108 86),(R (R Z4961 u15 15) u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2056,Z6118,Z2056,Z2056⟩,⟨(R u121 Z2931 121),(R Z7124 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z4092 u15 15) u79 79),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1364,(R (R Z5052 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u111 Z2334 111),Z6370,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3105,(R Z7424 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5508,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2609,(R (R Z6567 u30 30) u64 64),Z2609,Z2609⟩,⟨Z3375,(R Z7642 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z5779 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3627,(R (R Z7786 u64 64) u104 104),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3855,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1127 86),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2152,Z6178,Z2152,Z2152⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4265 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1390,(R Z5359 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2438 111),(R Z6425 u104 104),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3196,(R Z7455 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z599,Z4493,Z599,Z599⟩,⟨Z1680,(R Z5550 u106 106),Z1680,Z1680⟩,⟨Z2663,(R Z6638 u46 46),Z2663,Z2663⟩,⟨Z3425,(R Z7666 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u86 Z891 86),Z4671,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1903 117),Z5837,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6931 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3682,(R (R Z7829 u46 46) u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1202 32),(R (R Z5010 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2222 111),(R Z6254 u30 30),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3024 u60 60),(R (R Z7256 u30 30) u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4297 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),(R Z5398 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2483 111),Z6486,(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3246,(R Z7518 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z681 78),Z4537,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1744,Z5661,Z1744,Z1744⟩,⟨(R u124 Z2703 124),(R Z6694 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3493,(R Z7704 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z976 4),Z4704,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1967,(R Z5914 u30 30),Z1967,Z1967⟩,⟨(R u117 Z2843 117),(R Z7015 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),Z4716,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1974 u104 104),Z5962,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,(R (R Z7033 u46 46) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z169 68),Z3938,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2233 111),Z6274,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z3036 121),(R (R Z7282 u64 64) u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R Z5407 u90 90),Z1474,Z1474⟩,⟨Z2492,(R Z6493 u30 30),Z2492,Z2492⟩,⟨(R u124 Z3291 124),(R (R Z7530 u30 30) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4550,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1763 u106 106),Z5672,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2715,(R Z6721 u30 30),Z2715,Z2715⟩,⟨Z3505,(R Z7726 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z2032,Z6042,Z2032,Z2032⟩,⟨(R u57 Z2916 57),Z7087,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4074 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1313 u30 30),(R (R Z5035 u15 15) u79 79),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2287 124),Z6330,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3094 124),(R (R Z7387 u64 64) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z540 u79 79),Z4374,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1554 32),Z5481,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,(R Z6542 u30 30),Z2576,Z2576⟩,⟨Z3337,(R (R Z7596 u30 30) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z702 78),(R Z4576 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1816,(R Z5716 u106 106),Z1816,Z1816⟩,⟨(R u117 Z2739 117),(R Z6805 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3589,(R (R Z7757 u30 30) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3828,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1116 86),(R (R Z4968 u15 15) u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2100 57),Z6134,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2936 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4104 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1373,(R Z5320 u90 90),Z1373,Z1373⟩,⟨(R u78 Z2384 78),(R Z6386 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4420,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5526,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2623,(R Z6598 u64 64),Z2623,Z2623⟩,⟨Z3385,(R Z7647 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z4636,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z5800,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z6870 u46 46) u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3639,(R Z7797 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1135 23),(R (R Z4997 u15 15) u79 79),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2161 u46 46),Z6206,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2956 57),Z7227,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4274 u90 90) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1395 32),(R Z5369 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),(R Z6446 u64 64),(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3207,(R Z7473 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4500,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u65 Z1700 65),Z5564,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,(R Z6654 u104 104),Z2672,Z2672⟩,⟨Z3445,(R (R Z7677 u64 64) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u23 Z922 23),Z4680,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u117 Z1913 117),Z5846,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),Z6964,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3691,(R (R Z7842 u64 64) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1981,Z5982,Z1981,Z1981⟩,⟨(R Z2884 u64 64),(R Z7043 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R Z6290 u64 64),Z2243,Z2243⟩,⟨(R u121 Z3041 121),Z7295,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z450,(R Z4312 u90 90),Z450,Z450⟩,⟨Z1479,Z5423,Z1479,Z1479⟩,⟨(R Z2506 u104 104),(R Z6509 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3298,(R Z7562 u46 46),Z3298,Z3298⟩⟩,⟨⟨(R u78 Z690 78),(R Z4558 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1787,Z5687,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6734,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3563,(R Z7734 u30 30),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z4954 u15 15) u79 79),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2044,(R Z6078 u104 104),Z2044,Z2044⟩,⟨(R u57 Z2921 57),(R Z7108 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R (R (R Z4081 u15 15) u79 79) u106 106),Z228,Z228⟩,⟨Z1344,(R (R Z5040 u15 15) u79 79),Z1344,Z1344⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6348 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 Z3098 124),(R Z7401 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4390,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1560 32),Z5492,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2599,(R Z6550 u30 30),Z2599,Z2599⟩,⟨Z3352,(R (R Z7619 u46 46) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z777 32),(R Z4586 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1825 4),Z5737,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z6823 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3596,(R (R Z7764 u30 30) u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1120 86),(R (R Z4972 u15 15) u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2125 121),(R Z6146 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2940 121),(R Z7157 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4114 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1377,(R Z5328 u90 90),Z1377,Z1377⟩,⟨(R Z2395 u106 106),Z6402,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3158,(R Z7440 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z583 68),(R Z4474 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1623 32),(R Z5532 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,Z6610,Z2646,Z2646⟩,⟨Z3413,(R Z7654 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z873,Z4651,Z873,Z873⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨(R u117 Z2781 117),(R Z6883 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3645,(R Z7806 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1147 23),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2209,(R Z6230 u64 64),Z2209,Z2209⟩,⟨Z2999,(R Z7237 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z384 u104 104),(R Z4280 u90 90),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u32 Z1406 32),(R (R Z5381 u90 90) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z6454 u30 30),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7485 u46 46) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4510,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1718,Z5570,Z1718,Z1718⟩,⟨(R Z2690 u60 60),(R (R Z6670 u64 64) u104 104),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3471,(R Z7687 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R Z964 u87 87),Z4691,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6978 u46 46),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),Z6002,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2903,Z7070,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4061 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),(R (R Z5025 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,Z6302,Z2255,Z2255⟩,⟨(R u124 Z3086 124),(R Z7333 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z464,(R Z4329 u106 106),Z464,Z464⟩,⟨Z1497,(R Z5444 u106 106),Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6526,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u124 Z3307 124),(R Z7577 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4566 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1793,Z5693,Z1793,Z1793⟩,⟨(R u53 Z2728 53),(R Z6744 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3574,(R Z7739 u30 30),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1104 86),(R (R Z4958 u15 15) u79 79),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2052,Z6106,Z2052,Z2052⟩,⟨(R u57 Z2928 57),(R Z7114 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4089 u15 15) u79 79),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1351,(R (R Z5046 u15 15) u79 79),Z1351,Z1351⟩,⟨(R u111 Z2323 111),(R Z6361 u30 30),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u124 Z3102 124),Z7411,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4405,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u23 Z1568 23),Z5502,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2606,(R Z6562 u30 30),Z2606,Z2606⟩,⟨Z3359,(R Z7637 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z799 78),Z4604,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1833 4),(R Z5767 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z6838 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3617,(R Z7775 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3840,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1124 86),(R (R Z4977 u15 15) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2140,(R Z6166 u64 64),Z2140,Z2140⟩,⟨(R u121 Z2944 121),(R Z7172 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4118 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1387,(R (R Z5353 u90 90) u106 106),Z1387,Z1387⟩,⟨(R u111 Z2432 111),Z6416,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7447 u30 30) u104 104),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4486,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5540,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2659,(R Z6628 u64 64),Z2659,Z2659⟩,⟨Z3420,(R Z7659 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z888,Z4668,Z888,Z888⟩,⟨(R u53 Z1888 53),Z5827,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2785 117),Z6910,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3671,(R Z7821 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R (R Z5006 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2219,Z6249,Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z7248 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4291 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5391 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6470 u104 104),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7510,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z651 u79 79),Z4526,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1736,Z5655,Z1736,Z1736⟩,⟨(R u124 Z2694 124),Z6682,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3483,(R Z7699 u104 104),Z3483,Z3483⟩⟩,⟨⟨(R Z969 u87 87),Z4701,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1948 u46 46),Z5865,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2833 117),(R (R Z6995 u30 30) u104 104),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4943 u15 15) u79 79) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 Z2020 111),Z6022,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2909 u104 104),(R Z7076 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4066 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R (R Z5030 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u124 Z2274 124),Z6314,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3090 124),(R (R Z7361 u30 30) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4364,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u86 Z1535 86),Z5463,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6534 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,Z7586,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z698 78),(R Z4570 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z6787 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3582,(R (R Z7748 u30 30) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1110 86),(R (R Z4962 u15 15) u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7128 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z281,(R (R Z4095 u15 15) u79 79),Z281,Z281⟩,⟨Z1368,(R (R Z5053 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u111 Z2336 111),Z6374,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7427,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5521,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2610,(R (R Z6568 u30 30) u64 64),Z2610,Z2610⟩,⟨Z3376,(R Z7643 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4626,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1838 4),(R Z5781 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z6850 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3632,(R Z7787 u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3861,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1128 86),(R (R Z4993 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2156,Z6182,Z2156,Z2156⟩,⟨(R u57 Z2952 57),(R Z7201 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4267 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1391,(R Z5362 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2439 111),(R Z6426 u104 104),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3198,(R Z7457 u46 46),Z3198,Z3198⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u65 Z1689 65),Z5552,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,⟨Z3427,(R Z7669 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u86 Z897 86),Z4672,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1905 117),Z5838,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6940 u104 104),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3683,(R Z7832 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1221 86),(R (R Z5011 u15 15) u79 79),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2223,Z6258,Z2223,Z2223⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7259 u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4300 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),(R Z5399 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2484 111),(R Z6489 u64 64),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R u111 Z3247 111),Z7520,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u78 Z682 78),Z4538,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨Z2704,(R (R Z6698 u46 46) u64 64),Z2704,Z2704⟩,⟨Z3495,(R Z7711 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z978 4),Z4706,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,Z5923,Z1968,Z1968⟩,⟨(R u117 Z2844 117),(R Z7021 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30952 ok30952)
