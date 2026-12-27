import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32242 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3375485) (lf 999920076709396548) (lf 155659)) (node (lf 3288670247) (lf 1144039658134208556) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082829) (lf 1022438071222370318) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 8117414150532183326740) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 819754097153851444) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 8412634130898297126964) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1022420481317765168) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 999920073622388758) (lf 7986798679) (lf 7986798679))) (node (node (lf 3556974613) (lf 1008918475777507404) (lf 3556974613) (lf 3556974613)) (node (lf 94905178115550791936065562) (lf 8486421110491804434490) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 138553499295948) (lf 6125039685380314759180) (lf 138553499295948) (lf 138553499295948)) (node (lf 3162383) (lf 999920074293477408) (lf 3162383) (lf 3162383))) (node (node (lf 14832607381) (lf 1144052852273938437) (lf 14832607381) (lf 14832607381)) (node (lf 125907840344261) (lf 8486511193479468286030) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 84671925010446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 999917876343930928) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 138547525812229) (lf 999920078051573848) (lf 1597587)) (node (lf 12416589993) (lf 963872580610506798) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 1022438071625023508) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040730801) (lf 855768601662275606) (lf 16040730801) (lf 16040730801))) (node (node (lf 1171471) (lf 1026919680013271092) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1144013269855060020) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 1022435875286089788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 999895884634652698) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 1026933973798649934) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1135009369000984634) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 7231916387398939181068) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260709) (lf 7305739405685070168100) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 1035926877187244076) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 9298185951520720978006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257893) (lf 96766553096206) (lf 15638257893) (lf 15638257893)) (node (lf 3424599) (lf 999913478834225208) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 125353251864620) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 1135020364117164078) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 1022431474957811738) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974931) (lf 87970996813846) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 918834388602028086) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091763) (lf 918834385582129206) (lf 105015777091763) (lf 105015777091763)) (node (lf 999917328870719638) (lf 124809469542470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 90170691190816) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416393365) (lf 123154362794074) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866551) (lf 8486430127586663841868) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714698912) (lf 12751831052) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424565) (lf 120957285662756) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338083) (lf 1035930175722176556) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512069) (lf 9371972933313251541088) (lf 13490512069) (lf 13490512069)) (node (lf 1007727) (lf 107761669537806) (lf 1007727) (lf 1007727)) (node (lf 3490145) (lf 999917877149237308) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384581) (lf 112159246352430) (lf 1384581) (lf 1384581)) (node (lf 3288702993) (lf 7527091336166825705524) (lf 3288702993) (lf 3288702993)) (node (lf 114912858316945) (lf 1044959918857977888) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 122058542596118) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 1035927976699183158) (lf 3825655833) (lf 3825655833)) (node (lf 12765696388194831515674) (lf 2056414) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3482023) (lf 122058542678048) (lf 3482023) (lf 3482023))) (node (node (lf 12684894363) (lf 1144037459110920199) (lf 12684894363) (lf 12684894363)) (node (lf 4765294659) (lf 9298167931624653324364) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7674512145478718750734) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 14899527718) (lf 3350935) (lf 3350935))) (node (node (lf 1026919682362613892) (lf 1144027563506122796) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107521035) (lf 1022431474018287628) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 999881590580625428) (lf 1859755) (lf 1859755)) (node (lf 3391851) (lf 14497071192) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 8117540278809540624454) (lf 1138821)) (node (lf 3825541157) (lf 837768490630152238) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323533) (lf 16845488142) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 12751896596) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 918833289090400308) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 927840485325258804) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241853509) (lf 1022438073504071728) (lf 6241853509) (lf 6241853509)) (node (lf 16443580601) (lf 127553416003606) (lf 16443580601) (lf 16443580601))) (node (node (lf 810731505810817156) (lf 1035940073541779532) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 8265069188806141919290) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699579599) (lf 7305631306099873546252) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277077) (lf 127554087092256) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853200020) (lf 98959536537644) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026932878448541828) (lf 9371972923417646891086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608413863) (lf 7674566188674247294990) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490127) (lf 14899609648) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 98965106622508) (lf 127558113624156) (lf 106501)) (node (lf 3154485291) (lf 1035930175722176558) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 1022405086409916438) (lf 122609573945547) (lf 122609573945547)) (node (lf 15638077617) (lf 8117261029244364079126) (lf 15638077617) (lf 15638077617))) (node (node (lf 81605370723237347941498886) (lf 1035926879268028468) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6936804533563976614036) (lf 8486529193584326639668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 15235252284) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 103364428267546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5972893719) (lf 1135020364855738446) (lf 5972893719) (lf 5972893719)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212121) (lf 999895883695128588) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375405) (lf 7674692301558441803812) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 918834384642424876) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 1026943867054456922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 8117414147233648443406) (lf 15638257833) (lf 15638257833)) (node (lf 3211609) (lf 120958627840056) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1630343) (lf 138546786959365) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 123151745499182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 15234973722) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 679987) (lf 999895884366217238) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1035927978779656246) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 9371864823832450269238) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288921) (lf 124809469624400) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884832141422) (lf 96767761055776) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14564139161) (lf 126452897726554) (lf 14564139161) (lf 14564139161)) (node (lf 17047216314) (lf 8265105227498765598796) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 999913475881435148) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 855785095410679846) (lf 3408183) (lf 3408183))) (node (node (lf 88253503491431971867082756) (lf 963882476215304236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 8117540248023215046670) (lf 811051) (lf 811051)) (node (lf 3424613) (lf 120958896275516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646737) (lf 6040174597) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 9297978767246163886132) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1022418281489170468) (lf 14027432137) (lf 14027432137)) (node (lf 958565) (lf 8117450180428713984022) (lf 958565) (lf 958565))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 10134659219) (lf 10134659219)) (node (lf 101717107974297) (lf 9298167919530025418806) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 78074720927756) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178761) (lf 8117450185926272122912) (lf 3178761) (lf 3178761))) (node (node (lf 14832328853) (lf 1035953267681312868) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 9298194953222417596492) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 855766402102116366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 999902483180912688) (lf 3522881) (lf 3522881))) (node (node (lf 56628540203047) (lf 1144031961552699436) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 15234859020) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 7231844334202947633172) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 15570813032) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 14899789894) (lf 1138823)) (node (lf 7046897705) (lf 1144013269854748718) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1022408384810631188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 999907978860085268) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 963869285364187188) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 963869282344288308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852498965) (lf 15235153968) (lf 7852498965) (lf 7852498965)) (node (lf 16376463544) (lf 7674566195271317061658) (lf 16376463544) (lf 16376463544))) (node (node (lf 84023517546404981246148614) (lf 1144026463994478597) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911276715) (lf 9371873833230728282170) (lf 105015911276715) (lf 105015911276715)) (node (lf 139653010940110) (lf 87970325725196) (lf 139653010940110) (lf 139653010940110)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 2214813719) (lf 138546786975788) (lf 2214813719) (lf 2214813719)) (node (lf 98530627489893313900199942) (lf 1026938369496268886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 6125057700878335901710) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342673) (lf 103366441533496) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155205) (lf 112159246352428) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 963882476215304238) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 1022435872735952918) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857723101360) (lf 6936696430122569564182) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 113259362508934) (lf 1135006070465789959) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002857884217955877012) (lf 9371981916323250487348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 16846143678) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020088513050138345532) (lf 8117450182627737239578) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3825475609) (lf 117656804606038) (lf 3825475609) (lf 3825475609)) (node (lf 8389107765) (lf 9371972912422530613306) (lf 8389107765) (lf 8389107765)) (node (lf 123710025179297) (lf 8117396131735627300876) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 103365099356196) (lf 3522861) (lf 3522861))) (node (node (lf 87650737709102135901454371) (lf 1008906378532012076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286983) (lf 1035953265466703962) (lf 5973286983) (lf 5973286983)) (node (lf 1908937) (lf 936853185627815950) (lf 1908937) (lf 1908937)) (node (lf 3391835) (lf 12752224316) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869320014184452) (lf 139646432804869) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142328842871013457934) (lf 139646433181742) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53331750412305) (lf 1022418281220735008) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007251) (lf 7305757412386998288406) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 1144014369836744758) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 9298086854736732602422) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 124809469689944) (lf 14564384921) (lf 14564384921)) (node (lf 140203773386943) (lf 7674692299359418548256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107389979) (lf 139647037456474) (lf 6107389979) (lf 6107389979)) (node (lf 4094042145) (lf 9371909871923351961676) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 999920072951300108) (lf 1892579) (lf 1892579)) (node (lf 3522871) (lf 103365233573926) (lf 3522871) (lf 3522871))) (node (node (lf 88255274414894044227608580) (lf 1035940071326973996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15638077641) (lf 1022395190134030348) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 120955809267726) (lf 1941731) (lf 1941731)) (node (lf 3424615) (lf 990899682912469060) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7379454317793767374980) (lf 123154362794030) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12282405043) (lf 8412553066105004310580) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1022438072698765348) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 999907978994302998) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1144016568389681159) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 9298194941127789690934) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 5903633720499123699724) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 999907979665391648) (lf 3293449) (lf 3293449))) (node (node (lf 10805747853) (lf 1144039658604183652) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 8265105228598277226574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 8117243010447808053262) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3342661) (lf 7674728336952530599984) (lf 3342661) (lf 3342661))) (node (node (lf 127005875298467) (lf 138546787336236) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1022405085873045518) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 999887088138846228) (lf 8389501005) (lf 8389501005)) (node (lf 3424627) (lf 108864805060676) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 999920077514702928) (lf 1204363)) (node (lf 15637749927) (lf 1026920777309929518) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 124807321649172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 118757188632596) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797121270329483268) (lf 1008905279020367877) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973740197) (lf 1008905279020679220) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262308438036) (lf 15235219512) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1024123) (lf 87971265249306) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 963883579015348302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 9298122885732774887482) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 7969732107153134878732) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522847) (lf 7969786163542802956324) (lf 3522847) (lf 3522847))) (node (node (lf 157232310468630) (lf 963869282075574316) (lf 157232310468630) (lf 157232310468630)) (node (lf 127008023060679) (lf 8412724221582542372950) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282128667113555558440) (lf 999890386271125518) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473749) (lf 8117450199120411656248) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 8926216236) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1135019264605519918) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 15234940950) (lf 122609439662223) (lf 122609439662223)) (node (lf 958563) (lf 7969714098252183502870) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 1144013269854748679) (lf 2214731791) (lf 2214731791)) (node (lf 30239992635415) (lf 8412553067204515938358) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176198) (lf 15235317828) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139104127525053) (lf 120956614574106) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805780631) (lf 1135024762163740677) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021045) (lf 7896134317226884448332) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890896033) (lf 8117414146134136815628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457327) (lf 107763145932836) (lf 3457327) (lf 3457327))) (node (node (lf 11476983971) (lf 918836583665713196) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 1144040757645852762) (lf 7047028805) (lf 7047028805)) (node (lf 1007725) (lf 12751847438) (lf 1007725) (lf 1007725)) (node (lf 3539291) (lf 108864268189756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384583) (lf 98964972404782) (lf 1384583) (lf 1384583)) (node (lf 3288719405) (lf 1135032458745249838) (lf 3288719405) (lf 3288719405)) (node (lf 12396644407632502259728) (lf 1022431475360464928) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 882809990636142614) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 963872583899070522) (lf 11879587985) (lf 11879587985)) (node (lf 855784546461073558) (lf 8486466144289054965814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696388745191374922) (lf 1044959922884509788) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162371) (lf 882809991307231264) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 1035951068658057312) (lf 12550627467) (lf 12550627467)) (node (lf 175925887434784) (lf 1135019264605634636) (lf 175925887434784) (lf 175925887434784)) (node (lf 57731139018789) (lf 5682263785514463297550) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955))) (node (node (lf 810740302977712260) (lf 113255738097708) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 1022413881831981068) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 5903633724897170210836) (lf 1958115) (lf 1958115)) (node (lf 3260777) (lf 990906279982235728) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2885787659) (lf 138547391594542) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 7600977391653600460852) (lf 12550856883) (lf 12550856883)) (node (lf 745555) (lf 1022425978204897318) (lf 745555) (lf 745555)) (node (lf 16443547829) (lf 999913476552523798) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 963882479503720524) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 7896125300132025040954) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218701) (lf 7969669056758351577100) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 114359947362336) (lf 3244301) (lf 3244301))) (node (node (lf 14832377997) (lf 1135033558256893959) (lf 14832377997) (lf 14832377997)) (node (lf 6778626117) (lf 1035941170838716494) (lf 6778626117) (lf 6778626117)) (node (lf 65427989127239) (lf 7231817309306648477710) (lf 65427989127239) (lf 65427989127239)) (node (lf 3342663) (lf 108863462883376) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981128999046) (lf 1135030259721961516) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132458639373) (lf 1022418280012775438) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072813) (lf 8117306064141126238228) (lf 2072813) (lf 2072813)) (node (lf 3252619) (lf 114362363281476) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 286731) (lf 3391869) (lf 120959433146436) (lf 286731)) (node (lf 3825541159) (lf 1135033558256893996) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 124809469083662) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 999902481301864468) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 819754097288069172) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 8486421107193269551156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117661905731730) (lf 1022424879364341808) (lf 117661905731730) (lf 117661905731730)) (node (lf 7986798647) (lf 8560280124589605617686) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836929063844724740) (lf 1026932874152804428) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104749883086422042) (lf 9298077849736501100602) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025162959) (lf 6936696424625011425292) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 8560280130087163756576) (lf 3178773) (lf 3178773))) (node (node (lf 14832607373) (lf 1144052852743716988) (lf 14832607373) (lf 14832607373)) (node (lf 918844288368394372) (lf 9298167932724164952142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 6051252710184853962766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408207) (lf 118759067680816) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1597603) (lf 138547391594503) (lf 120960775323736) (lf 1597603)) (node (lf 15637815465) (lf 102260621656110) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 1044959918052671508) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906709713) (lf 7231817313704694988822) (lf 15906709713) (lf 15906709713))) (node (node (lf 5301739535) (lf 1026919677798285319) (lf 5301739535) (lf 5301739535)) (node (lf 101716973625493) (lf 8412724202890844700724) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 1022438074309378108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089211) (lf 96767358402586) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 1035941173053407310) (lf 1677910037) (lf 1677910037)) (node (lf 4094124085) (lf 1144016568389943354) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323098144) (lf 7674638245168773726220) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309861) (lf 8117396144929766834212) (lf 3309861) (lf 3309861))) (node (node (lf 270361) (lf 1135006070465789996) (lf 270361) (lf 270361)) (node (lf 8486430125394151096454) (lf 9371972927815693402198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 8117396132835138928654) (lf 15638257893) (lf 15638257893)) (node (lf 3473751) (lf 999917876880801848) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1171591) (lf 125353386082348) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 117653784674350) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781587041621250719886) (lf 1022435873004388378) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974899) (lf 6936723451720333836310) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 927841587856785462) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 8265060179407863906358) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 15235334214) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 8117315077937450762272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877013) (lf 125353251864666) (lf 14563877013) (lf 14563877013)) (node (lf 12819316918) (lf 9298086866831360507980) (lf 12819316918) (lf 12819316918)) (node (lf 1013431976446263456) (lf 999906878811570188) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473717) (lf 127554355527716) (lf 3473717) (lf 3473717))) (node (node (lf 55528894275619) (lf 1135009369000722476) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399367) (lf 9298194964217533874272) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 108861181181966) (lf 909387) (lf 909387)) (node (lf 3514795) (lf 118759872987196) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 113258623778862) (lf 1646725) (lf 1646725)) (node (lf 11215841098488869093392) (lf 819754094268170292) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14027448521) (lf 15235022880) (lf 14027448521) (lf 14027448521)) (node (lf 8389566565) (lf 12751912982) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 1026922978682372154) (lf 1543675923) (lf 1543675923)) (node (lf 3825639465) (lf 1135007169977729078) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 15571116136) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 12751994912) (lf 3514795) (lf 3514795))) (node (node (lf 14832378011) (lf 1144037459715145824) (lf 14832378011) (lf 14832378011)) (node (lf 97322144410151951708749891) (lf 9371954907919625748556) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132933) (lf 999880490666328078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375425) (lf 8117396151526836600880) (lf 3375425) (lf 3375425))) (node (node (lf 1368103) (lf 117653784674348) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1022435872064864268) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 82473304375316) (lf 2056363) (lf 2056363)) (node (lf 3457387) (lf 122060556189788) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 999917877820325958) (lf 1204357)) (node (lf 7046766629) (lf 918833285130780718) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629957) (lf 1022399588717477908) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 8117450179329202356244) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 927840488210939956) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 8265069185507607035956) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241853461) (lf 124809469362224) (lf 6241853461) (lf 6241853461)) (node (lf 16443449529) (lf 6051252716781923729434) (lf 16443449529) (lf 16443449529))) (node (node (lf 1237015) (lf 1135019264605519877) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 8412643141396086767674) (lf 103916399648939) (lf 103916399648939)) (node (lf 1144037465621446862) (lf 7674566187574735667212) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162391) (lf 6789149506826970382372) (lf 3162391) (lf 3162391))) (node (node (lf 990895282853200012) (lf 102258474074156) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026932878649892996) (lf 9298194954321929224270) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1071984270166999238) (lf 8117288046444081840142) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3211601) (lf 127555160834096) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 102263507337260) (lf 15571075176) (lf 172037)) (node (lf 3959791659) (lf 1135009369000722478) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 1022408384944848918) (lf 114912858300559) (lf 114912858300559)) (node (lf 130857723298000) (lf 999883789738131478) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 79174434898054) (lf 1035926879402246196) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 9298185932829023305780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 12617474108) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 990896381961666586) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 2214797333) (lf 1144027563506122757) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 9371954898024021098554) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212113) (lf 96766418878476) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391789) (lf 7969840206738331500580) (lf 3391789) (lf 3391789))) (node (node (lf 123156108083344) (lf 927841584031383596) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 1035951066443415642) (lf 1646665) (lf 1646665)) (node (lf 1908965) (lf 999902480899211278) (lf 1908965) (lf 1908965)) (node (lf 3227993) (lf 14899675192) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204817) (lf 138547391594540) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 125351037190190) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 96767089967126) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 1135007169977434117) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 927841584836886582) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 13959454800) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210015244730486) (lf 8117396142730743578656) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 1269787) (lf 138546787336197) (lf 1269787) (lf 1269787)) (node (lf 17047216310) (lf 8412679180088710447180) (lf 17047216310) (lf 17047216310)) (node (lf 811075) (lf 114358605185036) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 7231952430489609371686) (lf 3424567) (lf 3424567))) (node (node (lf 88255274378863047984037892) (lf 112156226453548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 999917874062229518) (lf 614443) (lf 614443)) (node (lf 3457381) (lf 1044957171957956668) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384601) (lf 8926216238) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 7527109350565335220276) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 1022420480512458788) (lf 15101206733) (lf 15101206733)) (node (lf 7852564533) (lf 999906879482658838) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 1135009369739460666) (lf 10403094675) (lf 10403094675)) (node (lf 12416639157) (lf 8486529194683838267446) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 6051198665889813790732) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 999906880153747488) (lf 3211529) (lf 3211529))) (node (node (lf 12684845197) (lf 1135032458745249797) (lf 12684845197) (lf 12684845197)) (node (lf 13624729795) (lf 9371981929517390020684) (lf 13624729795) (lf 13624729795)) (node (lf 134705543946405) (lf 7231799294908138962958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3547567) (lf 103365904662576) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 123151745499180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 1022398488803180558) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7674566191972782178324) (lf 8389501029) (lf 8389501029)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 999917878491414608) (lf 1204359)) (node (lf 11342766245) (lf 918834384642424878) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1022413882368851988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089199) (lf 999913476418306068) (lf 2089199) (lf 2089199))) (node (node (lf 9887652990688889487364) (lf 98964972716084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568007182266614972436) (lf 8265105214304626065460) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852302357) (lf 16845766704) (lf 7852302357) (lf 7852302357)) (node (lf 16376332472) (lf 7969714100451206758426) (lf 16376332472) (lf 16376332472))) (node (node (lf 118209782161559) (lf 1144026464464650316) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015911276699) (lf 963872580879171642) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621446862) (lf 6125057699778824273932) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326231) (lf 91270471270436) (lf 3326231) (lf 3326231))) (node (node (lf 2214813711) (lf 819754091852234796) (lf 2214813711) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 1035945568885227606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 6493992582353198022670) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 122058542874680) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1220741) (lf 113254932512773) (lf 1220741) (lf 1220741)) (node (lf 102266058326154) (lf 112156226453550) (lf 102266058326154) (lf 102266058326154)) (node (lf 131406606508239) (lf 1022438071759241238) (lf 131406606508239) (lf 131406606508239)) (node (lf 130857454665904) (lf 855771900197208086) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 113259295359110) (lf 1135006071204577332) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002857885867424645268) (lf 9372080995515052818484) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631447) (lf 1859774) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852565098911132447113276) (lf 8117504225823265783834) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972959257) (lf 1008923973335646294) (lf 5972959257) (lf 5972959257)) (node (lf 8389107757) (lf 9298194943326812946490) (lf 8389107757) (lf 8389107757)) (node (lf 123710025113761) (lf 999900281741705228) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359023) (lf 12752027684) (lf 3359023) (lf 3359023))) (node (node (lf 11208532131) (lf 1026920777309929516) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 1135032458745249882) (lf 7047028807) (lf 7047028807)) (node (lf 1908905) (lf 972881982646845454) (lf 1908905) (lf 1908905)) (node (lf 3440987) (lf 8117450201319434911804) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1106053) (lf 139646903238700) (lf 1106053) (lf 1106053)) (node (lf 11142328842871013425166) (lf 1026943867054456878) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 53331750395921) (lf 1022420480244023328) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 8117414151631694954518) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 918836587491065914) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552530086) (lf 963870381855916086) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101272265) (lf 1044959922616074328) (lf 15101272265) (lf 15101272265)) (node (lf 140204511707358) (lf 8117414157129253093408) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 50031738707987) (lf 1026943869269082208) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825606689) (lf 1008918473160212556) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 120955675049996) (lf 1859779) (lf 1859779)) (node (lf 3277113) (lf 882809991709884454) (lf 3277113) (lf 3277113))) (node (node (lf 99517145063587) (lf 1135019264605519916) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638143177) (lf 1022398488668962828) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 14899331086) (lf 2056429) (lf 2056429)) (node (lf 3457383) (lf 122058945577028) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138699) (lf 125353251864622) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 8486340042399976734772) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 1044959919126413348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007221) (lf 108861718052886) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 1144016568994218042) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 9371981917422762115126) (lf 12416622745) (lf 12416622745)) (node (lf 8389402717) (lf 855766401967898636) (lf 8389402717) (lf 8389402717)) (node (lf 3326217) (lf 108862389141536) (lf 3326217) (lf 3326217))) (node (node (lf 12684894357) (lf 1144039658738401380) (lf 12684894357) (lf 12684894357)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 999881590177972238) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162439) (lf 8117450194722365145136) (lf 3162439) (lf 3162439))) (node (node (lf 819747502366670982) (lf 139646433181740) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 51132727140421) (lf 1022407284896333838) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 87970862596116) (lf 8389500973) (lf 8389500973)) (node (lf 3473779) (lf 7969930296323065118788) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 8560280156475442823248) (lf 1335435)) (node (lf 11879653541) (lf 1135007169977434158) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1022425976996937748) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 999920073488171028) (lf 17114718415) (lf 17114718415))) (node (node (lf 13758472331) (lf 1008905281503756340) (lf 13758472331) (lf 13758472331)) (node (lf 101716973740181) (lf 1026919677798596660) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1022424880169648188) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 999889287564787738) (lf 1040507) (lf 1040507))) (node (node (lf 7896026202252887867526) (lf 113258758094926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 1008908577555562554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800609) (lf 999889286625263628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359011) (lf 8117360116132747804708) (lf 3359011) (lf 3359011))) (node (node (lf 157232310468622) (lf 98962086723628) (lf 157232310468622) (lf 157232310468622)) (node (lf 118211393151171) (lf 9298167937122211463254) (lf 118211393151171) (lf 118211393151171)) (node (lf 13282128667113555558440) (lf 91268994875406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490133) (lf 107764488110136) (lf 3490133) (lf 3490133)))) (node (node (node (lf 122887) (lf 6040158215) (lf 122887) (lf 122887)) (node (lf 33538124898317) (lf 1144026463994478638) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532684431) (lf 1022405086678351898) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 8117288050842128351254) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 1144013270459334708) (lf 3288473615) (lf 3288473615)) (node (lf 65424633159703) (lf 9297996782744185028662) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176150) (lf 1022431477910601798) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1139548161054703836) (lf 14899429402) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416393367) (lf 1135024762768031830) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 927853679464792140) (lf 16980091067) (lf 16980091067)) (node (lf 123709622460577) (lf 999902480764993548) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522863) (lf 108862657576996) (lf 3522863) (lf 3522863))) (node (node (lf 12013854883) (lf 102260621656108) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1144052852273938522) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 7969876223440722624526) (lf 893003) (lf 893003)) (node (lf 3318163) (lf 999913479102660668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 100064484048942) (lf 1646727) (lf 1646727)) (node (lf 26941189365777) (lf 1144039658134208558) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 1022435873407041568) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 936853186164686870) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 102263641817146) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 9298122883533751631926) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 14764761180) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3195139) (lf 936853186835775520) (lf 3195139) (lf 3195139))) (node (node (lf 102264984453258) (lf 1135030260326170720) (lf 102264984453258) (lf 102264984453258)) (node (lf 175925887369248) (lf 1144026463994593356) (lf 175925887369248) (lf 175925887369248)) (node (lf 107598678076773038304280644) (lf 5903624714399380570126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 108862791794726) (lf 3473723) (lf 3473723))) (node (node (lf 1026913085091496068) (lf 1008919572671741996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6107537483) (lf 1022420478901846028) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 855766402504769556) (lf 1958091) (lf 1958091)) (node (lf 3309929) (lf 122059750883408) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812062219) (lf 138547525812270) (lf 1812062219) (lf 1812062219)) (node (lf 12282388643) (lf 7896125296833490157620) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1022435873809694758) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 114359276273686) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 112159246467148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281258) (lf 918836584605384762) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101305037) (lf 8117243009348296425484) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 8117540257918819696672) (lf 3260685) (lf 3260685))) (node (node (lf 14832607393) (lf 1135033558995271782) (lf 14832607393) (lf 14832607393)) (node (lf 97926681079912863791333380) (lf 1135020364117262414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127207) (lf 7305604285601620901902) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375437) (lf 8117504237917893689392) (lf 3375437) (lf 3375437))) (node (node (lf 1035927981061849222) (lf 1144037459110920236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947140) (lf 1022420479036063758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 8560027921910960783380) (lf 1941709) (lf 1941709)) (node (lf 3449251) (lf 999917877686108228) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 127556503011396) (lf 286739)) (node (lf 7046766631) (lf 1144040757645852716) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 1044959917650018318) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 103364025614356) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 837768495663366196) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 9298077846437966217268) (lf 1482805) (lf 1482805)) (node (lf 6241804309) (lf 1022431476434206768) (lf 6241804309) (lf 6241804309)) (node (lf 7986667575) (lf 120956346138646) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1026932874287022156) (lf 12147925139) (lf 12147925139)) (node (lf 105016045559987) (lf 9371864826031473524794) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862871) (lf 855771899526119436) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195157) (lf 120957017227296) (lf 3195157) (lf 3195157))) (node (node (lf 846764701211852940) (lf 1144052852273938439) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8412634141899923931268) (lf 9371954909019137376334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 855771899660337166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440975) (lf 999920075367219248) (lf 3440975) (lf 3440975)))) (node (node (node (lf 7158066364012550996100) (lf 8925855788) (lf 14899937368) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1008908577555300398) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 15234924564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 15906709681) (lf 7305604289999667413014) (lf 15906709681) (lf 15906709681))) (node (node (lf 43433863536651) (lf 1026919680147488820) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025317) (lf 9298167918430513791028) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 1044959920737026108) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056379) (lf 8117396139432208695322) (lf 2056379) (lf 2056379))) (node (node (lf 2214797335) (lf 1135020364117164037) (lf 2214797335) (lf 2214797335)) (node (lf 4094124077) (lf 8412724206189379584058) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401323032608) (lf 7969786150348663422988) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227943) (lf 8560118002699601379364) (lf 3227943) (lf 3227943))) (node (node (lf 794657) (lf 1144013269854748716) (lf 794657) (lf 794657)) (node (lf 8486466154191170060422) (lf 9298194958719975735382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908967) (lf 999900281875922958) (lf 1908967) (lf 1908967)) (node (lf 3490135) (lf 118759604551736) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 126450682658821) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 1035945568885194798) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 1022438072027676698) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811091) (lf 91269531746326) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 8412634131997808754742) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 1022435876628267088) (lf 6510288983) (lf 6510288983)) (node (lf 2089087) (lf 91270202834976) (lf 2089087) (lf 2089087))) (node (node (lf 12416458905) (lf 125353386082394) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 9371873843126332932172) (lf 139650796044470) (lf 139650796044470)) (node (lf 1013430876934635680) (lf 107761535320076) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506485) (lf 8117360117232259432486) (lf 3506485) (lf 3506485))) (node (node (lf 55528894308389) (lf 1144016568389681196) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 9371981940512506298464) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 7969930266636251168782) (lf 909355) (lf 909355)) (node (lf 3375461) (lf 999920076172525628) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253521) (lf 113258757996590) (lf 1253521) (lf 1253521)) (node (lf 11879645328) (lf 8264961099116549947444) (lf 11879645328) (lf 11879645328)) (node (lf 15101206735) (lf 16845635616) (lf 15101206735) (lf 15101206735)) (node (lf 1024117) (lf 7674728322658879438870) (lf 1024117) (lf 1024117))) (node (node (lf 1812111379) (lf 1035930177802911802) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 1144014369366687798) (lf 3825639449) (lf 3825639449)) (node (lf 6510321755) (lf 855762003921321996) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 7674728328156437577760) (lf 3547567) (lf 3547567))) (node (node (lf 10403094669) (lf 1035953265466703877) (lf 10403094669) (lf 10403094669)) (node (lf 13356277955) (lf 9298185946023162839116) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 81373390077966) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408193) (lf 101166881374256) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 1026938369496236076) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980291) (lf 1022438071088152588) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 5903651739295679725588) (lf 1663147) (lf 1663147)) (node (lf 3506539) (lf 14765506652) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 999920076843614278) (lf 1335429)) (node (lf 3825606697) (lf 98962086723630) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 1022405086275698708) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 999906879348441108) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 927840488345157684) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 9298086853637220974644) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 1044959919931719728) (lf 5973254165) (lf 5973254165)) (node (lf 15638143161) (lf 855771900465643546) (lf 15638143161) (lf 15638143161))) (node (node (lf 5838675991) (lf 1135019265209892940) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 8486430117691059191866) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160269340878) (lf 8117288045344570212364) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211543) (lf 855775199671664676) (lf 3211543) (lf 3211543))) (node (node (lf 990895282450497676) (lf 6040174636) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1630279) (lf 9372081009808703979598) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 999887087736193038) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3244369) (lf 8117414170323392626744) (lf 3244369) (lf 3244369)))) (node (node (node (lf 303109) (lf 102263641554988) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 1144016568389681198) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945543) (lf 1022420479572934678) (lf 122609573945543) (lf 122609573945543)) (node (lf 130857723297968) (lf 84672461881366) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 927820697673220230) (lf 1135006070465789957) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759956) (lf 9371972909123995729972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 16845865020) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 122058542628890) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3825410069) (lf 1144027563506122759) (lf 3825410069) (lf 3825410069)) (node (lf 68723570860077) (lf 8486529196882861523002) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 7231952416195958210572) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440941) (lf 8117414159328276348964) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 963870381587218476) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1135030259721961562) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 103363622961166) (lf 15638241481) (lf 15638241481)) (node (lf 3277145) (lf 127555697705016) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335889) (lf 138546786959367) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 126450683035694) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 1022408385615937568) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 8117396137233185439766) (lf 2056437) (lf 2056437))) (node (node (lf 10805715087) (lf 1135007170581987382) (lf 10805715087) (lf 10805715087)) (node (lf 105015642841239) (lf 8265069186607118663734) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 15235416144) (lf 15101272279) (lf 15101272279)) (node (lf 210015244730478) (lf 101165807632416) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 6107127827) (lf 138547391594586) (lf 6107127827) (lf 6107127827)) (node (lf 4094107697) (lf 8486466156383682871372) (lf 4094107697) (lf 4094107697)) (node (lf 811043) (lf 999917873928011788) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 8560118003799113007142) (lf 3473719) (lf 3473719))) (node (node (lf 88255274414891845003001860) (lf 1008918473160097836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 9372081021903331885156) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 118756785979406) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3506533) (lf 14899707964) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646745) (lf 9060433966) (lf 1646745) (lf 1646745)) (node (lf 3557187619) (lf 837768492777685044) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1022424878559035428) (lf 14027432081) (lf 14027432081)) (node (lf 958517) (lf 107762206408726) (lf 958517) (lf 958517))) (node (node (lf 12013707411) (lf 1144016568389681157) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 9298185933928534933558) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 8117234002149041668108) (lf 8389369947) (lf 8389369947)) (node (lf 3227913) (lf 107762877497376) (lf 3227913) (lf 3227913))) (node (node (lf 14832328845) (lf 1135032459349426276) (lf 14832328845) (lf 14832328845)) (node (lf 14161600707) (lf 9372081008709192351820) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 7305586271203111387150) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457347) (lf 122058542809136) (lf 3457347) (lf 3457347))) (node (node (lf 88859811120685952419553286) (lf 125351037190188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 1022399588314824718) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 7969714097152671875092) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 999907982081310788) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 8560262142076933308496) (lf 1335431)) (node (lf 11879653543) (lf 963870381587218478) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1022418280415428628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958095) (lf 114359142055956) (lf 1958095) (lf 1958095))) (node (node (lf 9887797105876965343236) (lf 98962086723591) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93091568025196665124454420) (lf 9298122882434240004148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262711205956) (lf 1022420481854636088) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 134155989614776) (lf 8117288053041151606810) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 118209782145171) (lf 1144026463994478599) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911211163) (lf 8265105217603160948794) (lf 105015911211163) (lf 105015911211163)) (node (lf 139652943757518) (lf 7231862344203410636812) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408159) (lf 6936768495413189017636) (lf 3408159) (lf 3408159))) (node (node (lf 2214780943) (lf 837768490630152236) (lf 2214780943) (lf 2214780943)) (node (lf 118211393167559) (lf 1135024762163773526) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273498697) (lf 7231862345302922264590) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 12752191544) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1351813) (lf 113258757996588) (lf 1351813) (lf 1351813)) (node (lf 33538393350187) (lf 1008918473160097838) (lf 33538393350187) (lf 33538393350187)) (node (lf 122609573945487) (lf 124809469149206) (lf 122609573945487) (lf 122609573945487)) (node (lf 129757943038128) (lf 7231844335302459260950) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1187857) (lf 1144013269854748677) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 837769592289312822) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 2056382) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 999917874867535898) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5973155865) (lf 1026938371710943318) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 9371981919621785370682) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 7674692288364302270476) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408175) (lf 8117450188125295378468) (lf 3408175) (lf 3408175))) (node (node (lf 11476967587) (lf 1135007169977434156) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 1144039658134208602) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 990896381156360206) (lf 909421) (lf 909421)) (node (lf 3473755) (lf 999906882032795708) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187975) (lf 139646432804871) (lf 1187975) (lf 1187975)) (node (lf 11142328842320922066958) (lf 1135030259721961518) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553310987325458780586000) (lf 1022424878290599968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 999902481436082198) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 918836587625283642) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530070) (lf 8265105215404137693238) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 15101272217) (lf 15235481688) (lf 15101272217) (lf 15101272217)) (node (lf 140204511707326) (lf 999902482107170848) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 50031738707979) (lf 1026943869403299936) (lf 50031738707979) (lf 50031738707979)) (node (lf 1441184869865881632) (lf 1026932871938129996) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859747) (lf 14899314700) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 12752044070) (lf 3359035) (lf 3359035))) (node (node (lf 125906229436579) (lf 1144026463994478636) (lf 125906229436579) (lf 125906229436579)) (node (lf 8560262142083443769540) (lf 1022405085738827788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941707) (lf 127552879132686) (lf 1941707) (lf 1941707)) (node (lf 3506535) (lf 122059079794758) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1006739467) (lf 125353386082350) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 9297996781644673400884) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 15235055652) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 7969930271034297679894) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 927853682484691020) (lf 14161207443) (lf 14161207443)) (node (lf 833265998702641304) (lf 9372080996614564446262) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725987057741) (lf 7231799293808627335180) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178765) (lf 8117504229121800667168) (lf 3178765) (lf 3178765))) (node (node (lf 14832378005) (lf 1135033558256893957) (lf 14832378005) (lf 14832378005)) (node (lf 6778560579) (lf 1008919572671840334) (lf 6778560579) (lf 6778560579)) (node (lf 9003074083391570215076) (lf 82472901722126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 107763951239216) (lf 3211591) (lf 3211591))) (node (node (lf 1035920284480454790) (lf 1026943867054456876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 6125057704176870785044) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 999913479639531588) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597579) (lf 98965106622469) (lf 120960238452816) (lf 1597579)) (node (lf 12416524453) (lf 918836583665713198) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 120956211920916) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758505101) (lf 1008905279020367879) (lf 13758505101) (lf 13758505101)) (node (lf 103915996995749) (lf 1035926877187555380) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1022425979681292348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 91269800181786) (lf 1007707) (lf 1007707))) (node (node (lf 963870386017198214) (lf 1008919575289135182) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224218816401005428890) (lf 1026922976333479994) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555735073) (lf 90169349013516) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 999895885305741348) (lf 3195173) (lf 3195173))) (node (node (lf 157232310435854) (lf 1008905279020367916) (lf 157232310435854) (lf 157232310435854)) (node (lf 127008023044291) (lf 9371954913417183887446) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621353597059530792) (lf 8117360104038119899150) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3539285) (lf 999907981276004408) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 123151745122309) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 1008919572671741998) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491791) (lf 1022413882771505178) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 999887088273063958) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 837769595174993974) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 7600977392753112088630) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 972895731106496662) (lf 1022435875957178438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548161054703804) (lf 7231862355198526914592) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563877015) (lf 1135024762902249558) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 8265069198701746569292) (lf 16980091061) (lf 16980091061)) (node (lf 1013431976714764496) (lf 103363488743436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309873) (lf 114360215797796) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 1008908577555300396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 8486529217773582450784) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 8117450176030667472910) (lf 892971) (lf 892971)) (node (lf 3375457) (lf 114361826410556) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187973) (lf 102263507337262) (lf 1187973) (lf 1187973)) (node (lf 3288719401) (lf 1135033558256893998) (lf 3288719401) (lf 3288719401)) (node (lf 123709085573325) (lf 1022438072430329888) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 972881983183716374) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1008908577555300357) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 1008906378532306998) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191309338) (lf 15235514460) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227907) (lf 972881983854805024) (lf 3227907) (lf 3227907))) (node (node (lf 10805797013) (lf 1135030260460388448) (lf 10805797013) (lf 10805797013)) (node (lf 175925618933792) (lf 8412724216084984234060) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076773038304280612) (lf 6051198666989325418510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 114360350015526) (lf 3506491) (lf 3506491))) (node (node (lf 8412526037914533249156) (lf 1026933971449659436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107553867) (lf 1022424876948422668) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 7674521155976508391444) (lf 1958059) (lf 1958059)) (node (lf 3342697) (lf 13960200272) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597722763) (lf 139646903238702) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 918833286070501428) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1022438072832983078) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 999917874599100438) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 1008918473160097797) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281242) (lf 8265060181606887161914) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16980386013) (lf 8117261023746805940236) (lf 16980386013) (lf 16980386013)) (node (lf 3293453) (lf 999917875270189088) (lf 3293453) (lf 3293453))) (node (node (lf 12684796045) (lf 1144040758115811430) (lf 12684796045) (lf 12684796045)) (node (lf 125907571876035) (lf 1144027563506221134) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 7674539167076483022862) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 999913478297354288) (lf 3440973) (lf 3440973))) (node (node (lf 1384489) (lf 1035953265466703916) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 1022425976594284558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 96766955749396) (lf 16980484325) (lf 16980484325)) (node (lf 3187075) (lf 8560262135479863541828) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 114362497499206) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144052852273938476) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301325) (lf 15234875406) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 122058542579732) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 918833288956182580) (lf 11476787339) (lf 11476787339)) (node (lf 29140480991253) (lf 9371864822732938641460) (lf 29140480991253) (lf 29140480991253)) (node (lf 5570600981) (lf 1022435874480783408) (lf 5570600981) (lf 5570600981)) (node (lf 16443580633) (lf 14899396630) (lf 16443580633) (lf 16443580633))) (node (node (lf 12147957909) (lf 1035940071326973957) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559979) (lf 927843783860142138) (lf 105016045559979) (lf 105016045559979)) (node (lf 140202833862863) (lf 7231844329804901122060) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227925) (lf 14899478560) (lf 3227925) (lf 3227925))) (node (node (lf 990879889287708812) (lf 1144052852877934716) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026930679425286276) (lf 9298185947122674466894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777095) (lf 7231844330904412749838) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457359) (lf 120958090969136) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 98964972404780) (lf 14899970140) (lf 1089541)) (node (lf 1400875) (lf 1026922976333217838) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 1022401787874983958) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906513073) (lf 7674539171474529533974) (lf 15906513073) (lf 15906513073))) (node (node (lf 5301985295) (lf 1035926877187244037) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 9371954894725486215220) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 12617277500) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 999902481704517658) (lf 2072701) (lf 2072701))) (node (node (lf 3825410071) (lf 1135020364721520718) (lf 3825410071) (lf 3825410071)) (node (lf 8389107771) (lf 8486511182484352008250) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401054597152) (lf 8117360102938608271372) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 101166076067876) (lf 3309863) (lf 3309863))) (node (node (lf 15100813465) (lf 837769590141796396) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257865) (lf 101164599672846) (lf 15638257865) (lf 15638257865)) (node (lf 3539287) (lf 999920075904090168) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1368199) (lf 126452763508780) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 1135024762163740718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 1044959918455324698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811059) (lf 8117360108436166410262) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1026920779524898870) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 9298077847537477845046) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 1022438075651555408) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884832141422) (lf 8117360113933724549152) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14563942553) (lf 126450683035653) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044470) (lf 963882476483821644) (lf 139650796044470) (lf 139650796044470)) (node (lf 827491) (lf 108861046964236) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 96768163708966) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 927853678659469356) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 9372081019704308629600) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 114358739402766) (lf 811083) (lf 811083)) (node (lf 3391845) (lf 8560280145480326545468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384593) (lf 117656804573230) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 8412535051706494795828) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1022408385884373028) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 7969876227838769135638) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 1035930177937129530) (lf 1812127763) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 8412724203990356328502) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 8117206980551277395980) (lf 53332555817037) (lf 53332555817037)) (node (lf 3383707) (lf 7969876233336327274528) (lf 3383707) (lf 3383707))) (node (node (lf 12684845205) (lf 1035953267547095140) (lf 12684845205) (lf 12684845205)) (node (lf 13624713411) (lf 9371972922318135263308) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 5903633721598635327502) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473729) (lf 7969840213335401267248) (lf 3473729) (lf 3473729))) (node (node (lf 56628003266595) (lf 1135024762163740716) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980235) (lf 124809469067276) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 855771900062990356) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539307) (lf 1818814) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 120959567364166) (lf 1597573)) (node (lf 7046832169) (lf 1135006070465789998) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1022407285298987028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449731119) (lf 107762072190996) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 963869285229969460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 9371873829932193398836) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241689621) (lf 11811971120) (lf 6241689621) (lf 6241689621)) (node (lf 16376463576) (lf 7231844337501482516506) (lf 16376463576) (lf 16376463576))) (node (node (lf 5838921751) (lf 1135019265344110668) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 9298086856935755857978) (lf 103916399583387) (lf 103916399583387)) (node (lf 139653010940118) (lf 8560009903114404757516) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227927) (lf 7231871364596804927524) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853150860) (lf 125351036829740) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 56630687948871) (lf 1008923970718351446) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044962122311188646) (lf 87970459942926) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3260753) (lf 8560136028093227171896) (lf 3260753) (lf 3260753)))) (node (node (node (lf 565253) (lf 112159112134700) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 927853678659469358) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 1022425977131155478) (lf 131405666967751) (lf 131405666967751)) (node (lf 1071986469257216176) (lf 6051252714582900473878) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 927820697673220230) (lf 1135006071070359604) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002839869819446395028) (lf 9298194940028278063156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 124809066823768) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 12751945754) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 5972893717) (lf 1144027564110495822) (lf 5972893717) (lf 5972893717)) (node (lf 4094074925) (lf 9298185936127558189114) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 7674674273965792755724) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 999902482375606308) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 100061598367788) (lf 2885984291) (lf 2885984291)) (node (lf 5436416071) (lf 1144037459110920282) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 882809990099271694) (lf 15638241449) (lf 15638241449)) (node (lf 3359067) (lf 122058542907452) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 138547525812268) (lf 598033) (lf 598033)) (node (lf 11142328842871013457958) (lf 138546787336238) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 44535523155985) (lf 1022413883174158368) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007267) (lf 101165136543766) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 1135007169977434119) (lf 11879456911) (lf 11879456911)) (node (lf 100617327796375) (lf 8412643139197063512118) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 1022438076188426328) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 7231970441589584003104) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6107127819) (lf 138547525812314) (lf 6107127819) (lf 6107127819)) (node (lf 4094107681) (lf 9298122895628379537484) (lf 4094107681) (lf 4094107681)) (node (lf 1876195) (lf 118756651761676) (lf 1876195) (lf 1876195)) (node (lf 3506487) (lf 101166210285606) (lf 3506487) (lf 3506487))) (node (node (lf 88255274414894044026257412) (lf 1026932871938015276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14564335817) (lf 9372081023002843512934) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 999920073085517838) (lf 1958125) (lf 1958125)) (node (lf 3408231) (lf 127555966140476) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646761) (lf 123154228576302) (lf 1646761) (lf 1646761)) (node (lf 3959873587) (lf 8264979113515059462196) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 1022431475628900388) (lf 15101206729) (lf 15101206729)) (node (lf 2072821) (lf 8117459187627968741398) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 1144016568860000314) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 9371972910223507357750) (lf 12416639129) (lf 12416639129)) (node (lf 68725718605901) (lf 999880490532110348) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 8117459193125526880288) (lf 3260681) (lf 3260681))) (node (node (lf 14832607387) (lf 1135032459483644004) (lf 14832607387) (lf 14832607387)) (node (lf 14161633475) (lf 963883575995449422) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 7674521152677973508110) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227973) (lf 12752126000) (lf 3227973) (lf 3227973))) (node (node (lf 127005875314855) (lf 126450683035692) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1022401787338113038) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 8117288049742616723476) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 8560181070686570725444) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 118761215164496) (lf 1597575)) (node (lf 12416524455) (lf 100061598367790) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 1022420479438716948) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 999917874464882708) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270128132100) (lf 98965106933812) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103916265447603) (lf 9371909858729212428340) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063285182484) (lf 1044959920468590648) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 15571026104) (lf 999887088541499418) (lf 15571026104) (lf 15571026104))) (node (node (lf 819738705199775878) (lf 1144026464598868044) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9224227824150620029098) (lf 8486466146488078221370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 7231916400593078714404) (lf 3490079) (lf 3490079))) (node (node (lf 1812127759) (lf 918833285130780716) (lf 1812127759) (lf 1812127759)) (node (lf 127007486189767) (lf 1144031961552732246) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 90169483231246) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 7674728341350577111096) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1613957) (lf 6040158213) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 1035940071326973998) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 1044959918186889238) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 7674566193072293806102) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1144013270325116980) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 8264979114614571089974) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664395965) (lf 999920073890824218) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893333) (lf 1026938371845161046) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 9372080998813587701818) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961569) (lf 7969840193544191967244) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440943) (lf 8560172045895129923620) (lf 3440943) (lf 3440943))) (node (node (lf 12013838499) (lf 1144014369366392876) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1135033558256894042) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 122058542530574) (lf 893027) (lf 893027)) (node (lf 3490139) (lf 107764756545596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253511) (lf 139647037456428) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 1144037459110920238) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1022425977802244128) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 103364159832086) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 927843786880041018) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 8412679167994082541622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1008925627905540248) (lf 124809469722716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204511576254) (lf 103364830920736) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 12550627475) (lf 1035951066443415557) (lf 12550627475) (lf 12550627475)) (node (lf 175925887434800) (lf 1035940071327088716) (lf 175925887434800) (lf 175925887434800)) (node (lf 1876069) (lf 5534689832924518449166) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 8117450189224807006246) (lf 3391803) (lf 3391803))) (node (node (lf 125906229469349) (lf 963883575726948396) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 1022407284762116108) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 5682272796012252938260) (lf 1941675) (lf 1941675)) (node (lf 3539303) (lf 13289111622) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1812045835) (lf 126452763508782) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 9371783757939645825076) (lf 12148170899) (lf 12148170899)) (node (lf 712787) (lf 1022420480646676518) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 8117504223624242528278) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013756563) (lf 963882476215304197) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 7600977394952135344186) (lf 1531963) (lf 1531963)) (node (lf 8389369933) (lf 7674521151578461880332) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 999913477223612448) (lf 3195149) (lf 3195149))) (node (node (lf 12684894349) (lf 1135033558861054054) (lf 12684894349) (lf 12684894349)) (node (lf 6778593349) (lf 1026933971449757774) (lf 6778593349) (lf 6778593349)) (node (lf 1892455) (lf 855768601125404686) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 999907980739133488) (lf 3293511) (lf 3293511))) (node (node (lf 8486322021408760414342) (lf 1035951066443415596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132727140365) (lf 1022413881966198798) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941733) (lf 7305649324896429572116) (lf 1941733) (lf 1941733)) (node (lf 3539315) (lf 8560226106682844512324) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1335443) (lf 100064618266629) (lf 14899871824) (lf 1335443)) (node (lf 15637749925) (lf 927843783054671918) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1022435872601735188) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040927409) (lf 14899380244) (lf 16040927409) (lf 16040927409))) (node (node (lf 918813498284261508) (lf 1008905281637974068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 1135006070466101300) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 1022431477239513148) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 8117360110635189665818) (lf 1007675) (lf 1007675))) (node (node (lf 963870385950048390) (lf 1026933973664432206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 1035930175722438714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 6936723446222775697420) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 96768029491236) (lf 3227941) (lf 3227941))) (node (node (lf 157231907782670) (lf 1026919677798285356) (lf 157231907782670) (lf 157231907782670)) (node (lf 127008023109831) (lf 8486529212276024311894) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621353596925313064) (lf 999895883829346318) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3408215) (lf 8117504242315940200504) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 123154228576300) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1035941170838618158) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1022420479841370138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974947) (lf 8560009908611962896406) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 918834388467810358) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 7896125297933001785398) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 999917878962077846) (lf 1022438074980466758) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1139548161054572732) (lf 7305649331493499338784) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10805780629) (lf 1144031962157006934) (lf 10805780629) (lf 10805780629)) (node (lf 138551150198964) (lf 8412643151291691417676) (lf 138551150198964) (lf 138551150198964)) (node (lf 1013431976714764448) (lf 990896381022142476) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375413) (lf 8560262117887677497380) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 1026922976333217836) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 9298185957018279116896) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 999906878945787918) (lf 909411) (lf 909411)) (node (lf 3408225) (lf 8117540273311982485564) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253509) (lf 112159112134702) (lf 1253509) (lf 1253509)) (node (lf 3288703017) (lf 1144052852273938478) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 124809469231136) (lf 14027448525) (lf 14027448525)) (node (lf 1126034062429536434) (lf 990896381693231126) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7674638256168252850316) (lf 1008908580172857402) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 1026920777310224438) (lf 3825655849) (lf 3825655849)) (node (lf 104576584816600607743361050) (lf 1859806) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3416479) (lf 990896382364319776) (lf 3416479) (lf 3416479))) (node (node (lf 10805797005) (lf 1144037459110920197) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 8486511192379956658252) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 855765302590472206) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 120957419880486) (lf 3522875) (lf 3522875))) (node (node (lf 1026919682161262724) (lf 1135020364117164076) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107521091) (lf 1022425976460066828) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 7969669061156398088212) (lf 1859787) (lf 1859787)) (node (lf 3359083) (lf 122060287754328) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10403029131) (lf 139647037456430) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 8265060178308352278580) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 15235072038) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 118757322850326) (lf 8523800631) (lf 8523800631))) (node (node (lf 3556941843) (lf 1008918473160097799) (lf 3556941843) (lf 3556941843)) (node (lf 11585104750433446215706) (lf 8412634134196832010298) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980353229) (lf 6051252709085342334988) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 118757993938976) (lf 3326221) (lf 3326221))) (node (node (lf 14832279693) (lf 1144040758250029158) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311491) (lf 8412724217184495861838) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427854647335) (lf 8117261024846317568014) (lf 65427854647335) (lf 65427854647335)) (node (lf 3457357) (lf 114361021104176) (lf 3457357) (lf 3457357))) (node (node (lf 2751782949) (lf 1135032458745249836) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301387) (lf 1022431474152505358) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 8117396136133673811988) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 118760409858116) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p32242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x153c8e547d18fa21fec3c251cd84f20b4a8e4c45f0d8a47228e5c6710b5615b28e4c95b00be01740d591c78a2247160d28f06a3871fac3e551c18d461a941a451bf8c0a1602376c7f90dda014222cc45922f345e4028517f80a245fc0e451bd8cc617ac2a382af055a06fc190855d0d5a46ee3e487fb100d46e609d8070a36f0bbc03851b5a31a462c349470b8ffa1c2a8d9c4d500e1462e0a2918a8fdf20143f7864a8e0b1ffc38251b189de2d8a8d7c051012646b68c986eaa35713bc2748900a35313dc5a951a7a34e13942758b60a34f2eb42788b58a34b13548d1c47100e11d2e3fd874aa34314040c7519f8cd61fc63fd87f10c951eae3fc87aa8e031ff4380519d80ca09928cdc22b064a435a8ccd1570eb5465e340849f21ba16028cac78b23271ffc37b519186920b4a8c7c6a30d4a0d2465a518d828e462e06c8070a3130ccc193882ca30f0f3c347518581b601c28c1c373092946064a2894300e145fe38e86eaa2f345e4376517d88b645ee3d591798ff21e3284fc6a3213d1c7e3fc871ea2ef25c44b98070a2eb03440385173829201c28b8d0430cca16ec355516f85fe459c270516d85b20b4c078813b023145ae140827f21ed45a634e826f02a2418426d91678ebe1dac3dc51658d46185c36a5075a0ea1eba8b1c0d903551e863fd87a0a2c31f0c3c4515f829208848aec0dd00e1456e3b5875ea2b31d348abc7eb0fa51ce62e687390eb5455612c8250a2a70e7c2c55151901e1d5434d86c90c860bea8a7c811101e1b1a8a6c7bf0a45452e83b8800a1af1a7c86b508b8d3e054481f82fd0b96422a8a4c47b09b1451e34f815109b945161c78cc28dcf1ebc0d286e722871ef42925141900a1efa870c54921c144fe12b835aa27b0e3c2c0513b8f8243c289cc8110ec544de22f8442a26b0ccc899c25906b544c61f1840e8ddf1bbc028512f88f61282896c6e70e5144ae2fd862aa2531f8c2e651278c261b4a892c6990cfa1b2a36fc6df100543a634e83db0be243a2891c6630dce20043565113a2261e82890c76306b5447e40887aea1e31a7426e84db0b8643c2366c69b0d99447630586cc8d631a642f9833304b21ac41ad911b900620143b247c18d32203c40986e70dbe20043d8911a8dc71b8c3e0511b89ba136c2dd863b0d554466078811ea22f088c13251158c1a421a889c7fb102944461f583e90049443e34d86ab221b411c885c69b0cf6181436445858a921612884c5510c320e7c2c851078be21ad633286b4a20b15442aa81f48fbf1b9c3ef85cca207173440088110fbd1ede3db9033210d440637187b6a1ff17c427790fd8d3643ec355906790021b9c3d7880f20cd43ee1ee860b0d3618dc31d86c720e6136287cc8050f6143de1f383e5004943d63639073a0e61ec2879d0e3102943c632086c6a1df154c2aa8024a1db19f4363477f8fd61dfa875c47909d61362874c8130dbe1ec440786e7100213bc355863b09b1439e2a786750bfa15ba872c0a10885411e866880e8e77152482346e58dca1cea370c69b0dc11cde2c1873721c71fec3e847e18fc21732870c38f0b09437e0a88e96a1bb1f4c3f587a28dc308a437050db8d9e432412750d98b9a1ed439cc7eb0fc51b8636788170dc21ce412c824ea1af09bc17d50d5827a045a869c477093d1b1e34d86c68ef71ebc408877aa1a311ec1ee84e0a19f1ebc866c8111001432e3f58738a1931ce43f58816a18f02cc058801900ca0462862c0e902111bbe3f486eea18709f432f80f505a943061b283a2a17f00d410981b303b90ace16482f485530aa432982b2a17b011c10a81f281db03bc076865ea17709cc18b50b984e20b5285bc5330c6142d6252865ea16703e424150b18066050403850a58b120f1c85250af8366076a856c673055942ae024836b07c60e82852c047214942a61638342a14f011c10b8070a14b07dc01183a4a14712c432f50a180920f1c038509f8d4a0d1a84ec6a30cbd426e33982b0a13305740b082b0a12f05c40bb82b08e3b1ffc38e5095828a06aa849c047042a07e23b9c7fd0ee5424634c908f09ba0bf43d7863d0dce2004359508f8d321d543ae86e70dc620043db84db09ba18ec2dd86b2a11b029c0cd508b8c92137a844c6a10bfa19d435e50878d3619fc367508587a201c2841d07f0d66420640086e70eaa1fb417d85c90c9541fe2db85bd0c960bec83ec7f10ff61d6283dc06509ad41e63c085cd0dc61f9283bc8110ea941d640887bca0e71b7c4095071889a1492828c5470cd617bc828506f85ba0d62836c273056141ae3d7847906f21b9c3c98494a0d3153c2b650678d36182c1ee86c70c821362832c81b06b61da63728768a0c70f2c347506182a20c0a82fd0390f79417633786bf8d421afa0ccc10f0331416e35885bd05f50dfe1bf8024a0b3199c2f983350d59415e34d86cb0d9a18dc2da86aca09b0bf431e904ca0ab204c3abc8050ead414e13582faa0a3071c2b0504f889a1482826c2ff0b7a1ab2825c69b0f5e1ec437386df1002204c35585b50d8d412634d860d0452411e36490458b9a204c3f0c8050fc1410e34e847909da1362820c365078219c41c3503f8d3a054417f503d84b218341ab86c920771d8c81cc811101d40de2f983330d6140d633f86caa0671b8c40c503189e21252817c36b075140b61ec838f0841) (ReplayFast.packedGroup 6 0xc1c42081869d8300cc0188009001e063c0c283151083179c21483ff07d91ce68a88970846f16946fb423384661ce40528667006e472c02e806104ca472411b884112ce0cc43f1c5f31e7d08de2f591d1038e0cd42a3805d00c209943338699006200d401b86ad1e623ce468e8f1f101208dc12c87eb02f621dc3f18f410c0a17341fc83d7082e217a119d18f0e7224d401b91cb046625c249ac05f00ba018448fd1270c26099485b81aa84670a14052805d006a01848c785470bd6247c132833f239208ca48fc05d006a018486d887d04ca443239cc0a50cce00dc8e5805d00c2463c39c88730662247c4b88265108247242f98f3f12cd247e1988699006600d489390db11c208b413582fb0eaa1d7c408876b0ec61ee448f8953034a37cc1ac828d1d81247e02f805d00c2018c2828507230224d448f815121a11ce60528667050a0174030918f0bd609948e491d7067e474c2f58547006a08ce1198335038e3cc2119c00d001208cc34c8853105620944238613064e08b413586090bce0bec1eb8738a3af017403082650bd6199c86d915123a7474419a81c723a5475630a84650c61474e01a8f1f04b23cfc43b51d18cce211c8e7c3311e7d47262d291ad8c2218b28a8c05d00c2099401a887d221b214c12c81c71e3d436e1a08faca19b11ec26d507d845a3fee35690cd22a11e1e3f587869f371d941ad4f4b834a0d627a4c80d0ed20d5a79fc699221a1ab279bc4a70cbd3c967ac857d1fe11f2e0e387ca929b071c4a64f178506197a787c8af0b2f19cc2cb4dfb8d3e08b417d4d1f83d20b747a44d1384e60cdc15847cb8bde151c335832f04d20b742ae82910def1f2c3f58742814b1bdc0308053014a169400681f510f225dc01a8d13115e19cc2cb88cd03d23c4a689c037239625b4052859310f21bdc425894d8cd6151c2f7825904520cbc2ae82470f921fec396492784b2347a411c26905ba0af237bc6f71046344a486c5dd0c61208e43c8037239625b40188379121a249c4a684128def21e405285a512ee164c01b91cb12da151c37b88cd0e6e096442546f790461bda6fad0cb0eb5249e1f189269b270eec20f4d5da0fa192a689c82300c2014c05285a5001a07d443c8977006e3d640f488cd0def165c37b495b8a06150a4a6c45f124f029c4934597806600d413885968e6f182434181e90e6e094a49dc8110e65165e17582ae814b029401a8c75014a00dc8e5896d19721564671441fa35a0142052c037239625b420f8673127602948e488af0b2e0184029800d03ea25dc0078063129a0de4486895b1bea3fec1d1495b90f2017401a8061091e212c132832f04b23c540bd8f1a929b0184029800d03ea21e402e8035006e3c3c12682651e2d079e02891ad013102be30a84650c5502964ad81e7015e00dc8e5896d006200d443c8597014a01d44938d150c2a0de4315845f1219165e43c895b239e212a0f3c93b12ee107c33988af006e472c4b68033006a165c0e28dfb1e6e123479f868b05c63c92057c1e7006e472c4b6895b129a344c1bc890d109602bc12dc05d00c20992057c05d0012014c01a863508be21e4057825b1b25344e0188035006e3af405f8d14929b00c401a894c92b7107c411c6730def22bc01b91cb21b625b20f3cf4b006e472c4b6841f12763e6c339895b2392079c43c443b86f23ce20f3c93b12ee107c33988af006e472c4b68823004e473c21d810101fe014437486eb0ffa1ffc36c86f7012600c40138035006e3454689837503ce001a21dc05d0066002402980351aba37d4057843b086218aa8e7c05d0012014c01a806104b209943168d930c2a02ba8e4c8af21b7071c425495b92b621e27fdc61508be18aa7d6c6130da9256e01b91cb12da029c49386150c56117c232890d12b60de401b81a51dd93e6e4bb80370b2a0ddc8024f4b9276014c006806103e9253605c80b719fd24ee01b91cb12da017c03186110b1618ac4a6842d08be11941cf890d12b624ec26b8379098a3fea4a6c94d119a37dc308862b0b1600dc8e5896d00ba0024029800f00c6463c49380af07423d2c2398f4d2392260a7a6d12722ca12ac16386969e9721e401b846b099a243434b8379058e029c6d7494d883e00dc8e5894d12d93c9e01a80371e163d342ac8f4a9bef18442c6494d856a19cc457805f006a00dc03082dd05ea3eb479385591f35107e01b91cb12da017c02e800b00a601848c7841f1306449c309868f0d2218b431586d50a5e095c4ad81ab034a436c46682f5022e37dc087893b216a2534139847909ca23a48b4822b1095436e16d834105d623a443c88af0d3e08b4135832306aa0bec788d0770ec537de01a80371c7e38d42ac8e2e9b23151c01a80371e26160c2ac8f589a3f08a4127441f806e472c4b6841f124e1854315844b08ca117c68f47af8f5e20443de85209a3f24342f6895b0d3613c41bc894d07b643ac3bd83fa8e771334347441f806e472c4b6805d00c2212c20f89770c220994316441f8bde002420d805300ba02bc43c800d00c215dc33d81f51b22107c466873b0d220cbc17588ae883f018c007841b00a615dc1d1867b0452182c34d8031006a07a420f90db047a08fc68f4d918cf621e4190873b8d361a4416d903c883f19ec305869b03d23644788841f0e7537d601980351bf637dc2be8df4a397)) (q (ReplayFast.packedGroup 6 0x47e022811e823b011408e40b1808602c2055c043015502b602180ac813f00c404f41098066042208bc045022d15be2a7856e8ae7153c2b9458f8aa2163a2c6c5510b19162e2a8858a83b300d40ec41e1806a07820eec03503b9077e01a81de870b00dc1c24383806e0e0a1c4c03707110e1e01b8386871700dc1c543178d4a0c5a18cc6a506310c6e352831a863b1a9418e50598d3241622b8c54f0ae115d62a785748d871a8436146c18d421b0235ec6a10d791aee35086baa3af1a648eb51998d3246626c3c0351b0d472e2fb91caa20b011c8825041806e4102358c1a50d613476120823d1a391b6636c8006a3db14c426b51eb9bea09528f4c0ab010e02242f351e7874a154c1b6865ea3cb197c07d91dca3c71784118822f0cbe478623f84810049477e76b8fbd0a3e3f0a8eec5e10bbe023c87751db9dae3e441a98f6aa067008400c83ec9e430dbc1f68f0b8032120a3e5c18f031201fc04f478985ba1f2c0e38f210afa3c2a367c69b0c16108c36790330f11109e213836b86d60e8a8ecc64f0d1d475e34e869f1641474e338854f0ade1a4410e8f38a3a319c42d5868ea36717bc0e38246a3331a7434d8bbaa2a718542a885a522a541f683e9151809212fa8a0c5470a922f2289ccfab06a63c1a802c67b0cfa2e92126cdb9049a3d52747c2ef1d1d3c9679290048adb19c4831856c9d2b044c74a512d8976448e3288692a21b18343028a5ca0fb12fc25d836d07453d4e1b58f530a293fee2a28fdb89a646ca7eac13d02761a4a7a9c4d109793d363298f398d1e1a440a482f49e1b18541f184449d2b134425f4e8f85da01c26c8c5b305da1a426c3c059002a077268fce131ac610747084d139b6e3f6c20e8fd49873011402382d892fb361c71a81971d1d24d674a8e3b032e362a48fc61508be18c2447c61508ce18c2445c6150b62118c31545838a921824341858290074504401458383d2160a440c6991ff51d56896875490ef194425486929083151c3e2873f0aba0a442c982db0d211ce633185eb0d5b1a6435642378aa208da397c291048e1b263a182338fd61cba052cf311c0a0a347c8400f814a00dc8e5918f001e08cc3648738901f1d2c40347398aa21ce41a18cb28e73017c02e800900a6165c4508859110217ac33188b7224e02ac447873903551b260078233050a0294198833f0bb20174019803700c2326c60b86c904ca18b4346848d19411cce1ee90428467003c2a880a5231e08cc3998841101e1f4c42c484186420ccc48f8826901f014c03091050aa23c9c4078c7f03d20cdc454480f8aa231dc48f81e911511cce01b91cb0b2e436c45088a90e6622da39bc53103551b260198035182e31ac1468c9484670294007803518ea00cc612828d19320cc4654828500be0174004805300c232cc18482b30156312461c8197180d003e05280372396463c119800f0e6e1b14029800d00c222042cb81f3068a08dc7aa86c910e6217443b85eb0cc60c9c79f46c98d920c9c47281e911791b263068699108219fc0f486c912ce203c2f5912291031a644508859110a17ac331860d064e41f23e9c337123d1cde00780372396014c00680610e6e07cc11b805300c200340f987d310e621dc42c85eb0cc6247c1908f3e8fa71a6401980350fa622a4464867304e6247c33f82af06420b6c81e88468fa7183433d910b102e1fac3e98881123e0c844454881914222040f48d90923f00cc01a889b8ce641b2445d10b102e1fac3e9867b0c1a21040f48d911ea20cdc4504841918e198c68f473780ba01842cb8737115209948e44737801e165c01b91cb11421cce33185eb1e7e0ccc413400f8e66014c030800d001e07cc11b803723963ce40298061001a07cc01a803711a221f44b8897d068a23bc2a386090d0607a47a98f0d064e08b42ac90d72332160a399c05300c2003400781f3046e017c02e87370342247c019803511a221f445b897d0ce609cc30481e905620abc19082db10a608a412c824f06aa44e43994737801e344c7d68033006a1cdc49a88588e6f014c8938061001a07cc11b8037239600cc01a8f27126a2284454854703d23b1430981a511362104283862b0c62222c2c98257014e1cda793c033006a24d44404d13806600d445b89358ce6344a007c0372396165c45088b70bd6198c89390db001e24d4447400f8c26449c029800f00c616942c6858b0c563d3421683a0911f2214193800900ba014c05588590d32003403081f50e72226c0d286ad1b1e200c40287651d8a09341ad473991522214005800900a6003c03185050a0e224c0ad83a5111e222c0a880a7071e35ea119c0a5006e472c029800d00c208cc0f982371e4e1ce2868c61508ca111a829d03b06b13c9e02f828500c20bd40298061001a07cc33383311e4e21cc3eb88769e4f0cc433386991a3e19fc16e903d1e9e07a44234d1f918e23243ebc5eb1e7d1ce60298061001a08cc0f98237006e472c02f805d231e1ce448f805f050a018417a8053001a07cc468887d12e225f413482dd0a8e182434181e91e4e0af42c987510b061dac3eb473980a60184006823303e608dc02f828505ea463c39c8f3911a20d1443e8d1f12f93ce61a18fac8d5f1a643574ec1845a414a39cc061006e472c02e918f04ca1ce489386131f5a18c4420c033006200240078ec10612) (ReplayFast.packedGroup 6 0x42ce30790b2a58f054418185cb228d4b16115832d21ad4b0e053860f04a14b063798800a25f043c34284c5225d4afe0878685225d4af61ee80a70c1e108a95dc26f05f94ae684782fca56f04f408e52b58e8e192a959c3e30a194ac610b81f8a55f172c27052ada19e1372955c27305594aa622585249cfb39f40ca8dcaa54f04e408b520f8be2483c3ec42ff864a08ac17f52a588ee1252951c67d098a4a86365905f0a454a7e1848346a53b09cc32f529b8cca131435792999006148a8bcd17908ad4a5e2f586630d554a5604380b2a09711e482552938cbe4a461b48382a51f17cc19986aca51b4404945c8190d954a1e33687f0a097199427688119022412c26c8813250d444e82a86ca8943444c2505289a0721364943c5c30d8d4a162e186cca507164c3475281a202136a93fd0470d5949f60db81d8a4f71e6c405521586ca0e82902c4f5242a1134902880aa4f3064425052778bda1314334847709e20de424a83fb0efe1e6227cc4f9244d49d60d48544a4e70644731527189fa1aea779cef91de610746c7526f843207ca936c35906421af2935c80b0d5549a687c84d8a4cf19cc17a52658cca48523b0c76100a1498e2fe86750d75498677f8ef3093a39022b6c5ad0ad90e062ff838120d1497e34d826b0d8e49763f78812a4b744043b6522b8bfa48aa92cc3792379495e04280aaa4ab19bc8fa83d30d25494e19c8342a4a3204c863c6df21f2431a927c0f1249b04ec08b524b8cde480a924c1a5248f13a4262914d90224532922c3370639490e11082f48fab0f7423d87cf0faa43e48b087a509c210940cb84a2a48343e4821449f893e1e843d9523fa466137291ec75f23e53a4e0a88e92a477071c4205239810a02ca89cd1391f1145b62f6916ca37b13ac8de87d8a46f204c91ad0f90fb148ce86786b2a46317cc359522f89f61512408d0f90dbe2042818c379098a11dc3349030a45b044438586dca45719d4834522989fa1afa913c6010d75489604280aca447164c2618696a443139c1ed87e8a43f139c8ff521da0ea148a90dc55b2433125490bc79b0f99485627a92138be21aaa3fcc44d0ff148462f884ef2402483e86786aaa41b0344058520b8c021af2904c1930a49481e27f86010d8148163718520a407180427f86ba8b5f19c42d78690a40311ec27791ff87b613628fec61b0a0e1b4a8fdcebb03223a1a8fcc1a50a4547de10d81e0a3eb19bc34851e988f246fe1ee84d8a37b12548d2c7970f65465e0108116a31703c408b51718be213d4887516f897e12e42408116a2db0de42ad51498bd61aca89ec22d060544a610d81d8a1d7186c36950db8f0a1e8424f50cd819e02c2863c4ed102142ce11487c88883176c220508386ca0e9283fc34b1fcd1f661ed87d8908319ac4204f5387d23d4a0f3c02903cd418634c91bca0b71a7c8b7504d8d32420a81ec69920b540de02191e8a06b15248cb502d88de4692760cc3922d9204634c91708b7316e483f48058d3241323ffc69b207915b62a7856c8ffb1a0489e46e18c1a1b823fdc69f20c11fe6303902c8fef1a8c86d47f58d3e3b023f9c549237d1fb6110918a8fd71a6c86647e98d3a45223f3c699206d0ace09d82b28fcb011486347dd8d3640d23ecc69d21d51f1e25290b285ff1a7c17f455b8a8e156a081c02b020516062a48580839f00b40e741cb805a072a0e6c02d0399072601681c886f700bc1bd40978052025a049c029012502560148094813300a404c4111807a0442054c03b015107ae01f81ea83a300b40e841ed807e07b21c9c04107250e4602083908d971a6c365472b900a1caa3cac8050f291f0e40287c68de7204437941b1902206c2390c7e90e411bee3f486fa8f1f1fa43ec476f8fd21e3a003c7f9000d1dae3fc876e8e4b1fe4392470f8ff21c3a383c7f90e0d1d463b587508e8f1dac3a347318ed61cc238cc76b0e311e963e187a48f371f0c3cd47818f861e0238bc7c30e2d1f263f5912886c71fac1b147418ff61d023cbc7fb0f2d1dc63fd87c88ec31d843b847db8ec21f723c8c7610f211de63b087788f771eec3ed473d8f761cf2393c7bb0e4d1c8e3dd87228db71ffc36d46d98ffa1b62325c7f70c951db63fa864a8e371fcc32546f38fda192a2e6c7e70b991bc63f285cc86c71db41b141b18e3606c2028c6f300a11bae37880508dd31bac02846dd8dd20142003c6dd000d1b6e36d80068ebf1d7c3b5881b0d8d47ce0a882fd0c921a6c17f85cb0c86171436391f190261ec640287b109c1447634d911c85f71a7c17d43038d3e0c0a17ec69f05f90c0634f83008d571a6435546b38d321aca26ec69d09b9138634e84e089b31a7426c44db8d3a136a26fc69d09bd15762a3855c8abf151c2af45618a8e15821b5c04906d5109e0248426a1ab011486a4fad8d463eb26fbc5511bed3c3622f8f0c923f17ec48f51278d46449a862c0332189430602490c0a233011488c51ef8c1643b285dc6a5217542be10990aea14b086485241f3808e07ca0fac04703e907de02381f683f7011c0fd43a580920e921d4c04907510e8e02483a2874301241d043a780920e9a817c049205d1b5e35186d68dab1a8c36a46d38d461b4a0fcc04703f1076e01a81da863f1a9418f41bd8aaa06f21b8c55306e102ce02180b28b2315442c84119808a046208dc0450235))) (q (q (ReplayFast.packedGroup 6 0xa3464b541981ae11caa0bc1f505ad50562d8862aa30f193c1e89186a82708740ee54118cd615641484c5198a2312c1468c0c99a3318c64c8353192130d66608cd1093a30d2a07c22505e94e9e3dc915b05f9228e2398630896b19d436142cf807a35d41678673007e366c45182cb1b4e0b3c0208dc3218a35949d38dcd208219c43438dc1217e12d46ea53a7a18a35942468dc1059e01048208dc2a14b19cc8624c0986ca0e1a451c0411b86228c25b8dd29147228c6e6811f059e03a46b280411b8641042468dc0914701046e1803f1b3642946ea82cf027a046c074867320821a2c3388d651b82369c85f84b59b2e0a342ac88a2859f00fc6cd80411b86302460384b5027a12bc1e293a7008a0b3c16586910b12479a25ad40f1b1e04e46048c07096a430e9d28116896b503c6c78139007e366c0208dc31812301c16882cf0596430c25a8118a81f00fc6cd940f05a236e2a07c0411b86301ca078c09274a047c25ac4b50cbd503e01f8d9b281e01046e182cf0376502c0fb540f842a085c6d083531b4d503610b81f6a817162434747238e46045a862c137218950260d981d8862f09fc1178316a4df1644937858aa80f15d410f9068a80b34ec797823f1ed1500e06a80dd082550060669256a7ff189c31085e6a7fb11ec27053d186f24f429fdc21d03c14fe600f81dca7bb08dc8e493f7042a4f729fbc6110b4a18aa9fac5f906724c329f6c4e1220220648f752dda40213bc96e527fa4fe1b1a95ac1c7256918d623d93ec8c6718d42e78632a7e717ec235862a8ffb15243fe53f1827204629f7d0cf09bd4fb627493eb8d56433c8df53e98f5e46fa9f3c2690d0a1bca9f2c01f03e54f8e09d811ca7c340e488553df843609929eec0dd04c94f6e36385c505f54f6613c8316a7af0fec225862aa7ab1684308862aa56b4dbc13492b4a7a7470c3da53d18ab60fec9e7c7810f99418e1c583cd20c54f3610f81e0a7970f341c553c98b461a529e3c1511d314f1635193c384e2197a9e0c22b05f54efe0d981f2a77b051c9ddc0db03554ee613b810505594ede17590b8a76b15f481452fb8d4a4bea97fc4f325fd4ece9d5813d0232435425482cd27514ebe9d784e509e627c29d8c5b3001e01c29d7c9eb09da27e29d6c5a5074d4eae07980f527531a1c32f53a782364e9607a80f30cbd10662e785db0825104620c85d508214e8e13f822f06394e86063878d08aa106c9be539f8052030c36e539d8c4618742f3539b854604222b1c3cd0bf6158a39ec6790ae9111e3bc87128883110422342638dd61cf413153998a3e40929cbc06f00d6135a9cac14703554e3e28b938ea7270f1c1d353918b9e176c20a538f80da06aa204c6770d85100620084090bcd4e36104802d007a049c377471ba2ae1c6a2b1c56307094d8e06593628e1f1c3c08840f781ee197a9c5c53509ad0006081800101254e26338856ea70f0b1432f4723859e197a37ec7230df94e162b48386a70710b425b83a0a703000404a537f86ca420c2d18386815301d4054537d80fa032c056537b8cb60b5a9bcc63f0c8e4dde3639375a0aa0bea9b9c21b03b94dc610e81daa6df09a416e8290a6db13a4964536b8cca13cc357536981b242529b3c569071529d653a832513454d96197832313854d8e03e809ea6c313cc2768baa8e57120c32f43578e560d5a9afc64305f54d761638df699a70b1c1a54c7b997a31ec2be8cd2a383033c8e09036a6b70b2408e53598dd61eec2cf53578be619943565355a3c212ea128c22d04a14d4e03e80aaa1070f048415351835a07229a7c0cf04c9265619983270662265298ec0370062104a82fc1a50d9a417c292426d8d4a4c720e0c26d03820a529a6c0cd01611c3608187050e19361630686c68ecb065c6c2472b8e561d929a5c26925994d2610586eea4631994918532384f20d049919324a68f09e41a08318a68b131429153018bda4c029a1c6fb0e114d06135832305f94cfe1b68482a67b0f6c1fe533b821e1a1415f53398cde1a3a99bd1e3062d4cd633786bca66703c408c53318c82170c26c532f8cfe412a15fc2dd04d20afa996c22925854ae60a892b8a6570bac98853299032202c993c6cd0d9616d431b86aaa64b0d0436a53238bba0c7a402c32710094c86116903ea63f0d0c36a52b9864e4ae298ec2790cbd4a0e2619282a61319cc98453158f7244048ad881926294c6e0e3866b0ab94c662e58302a62f054497953158d9a1b2c2e2864306054c4e30686cca62309c4856530f8cca1aba986c6770d794c2e3378692a6130bac349530784e20bac155530582a20c02981c1c705214c061bc8560a5970d2c96552ff8cca1aaa97ec33721754b2e19b92caa5f709cc8f190baa0df0cc483752f9871a12f297bc3dd0c1e109297ac2db0d254bce23c84da861b0c3432f52f1814e0f6412a85cd8dca1732977c6ab208e1b2a95cc26f25714bb60538424a5d7478c18e52e98cf241a22e3c5c709b14b3e33385f3259d4b9e18f816f062d4b9603e8024a5c717cc35552e18c0a4b3440a9086a5bf182c84352dd8be248ca96dc10f071e128a96cc137022d1ede0a8916909b617143db52d783d2093a96ac67f0f6644043f888190b7e421a969c68303d2160c8acd15905794b461de9178a59f0cd435952cd8a921a0c3f852cb84e60c62964c7c10d95) (ReplayFast.packedGroup 6 0x54ae3da87d886ff17fc834837f0add07560ea8024aa33501ca8c838286cf0d9c1c1431986960c62a94c0510f221152a93c1911d8d15ce2b7857307820d942ff8382aa4b063ca91c14302110e76024839d00493c561978f14aa43085c0fa551f827a0462a8ec36f0905546e00e80acaa33501c03783cd03b215baa8bc01d09050dfe0ea837ea80f15d4a0381d8aa2b455c2c25269a1da11ec93488128e9b08b413781e9057b0af412790cb0e99544e79982431a81021e91c80b3010e0c72a88ced71d52064c6d645cd8c1e096411485ccaa1f1714363550d8bd6198c2ae52ad87b613bc9569296a4df008c1b6926eaa1704140c445cd87ba173496155098eaa4f02a83c32f04b208a48d95505a64a17748b55503864e08b439c914b21ad540619386ad100241dc33f90d70b8a49faa7fc1510d9a1b2c2e285c30c82416aa7ed059208e4c4aa7dc279063953e68d994e98e622032a69c6970a7618ca8d1c46f23454f06135832927814bc630792f0a76316c49d852eb8d4a4baa99bc6a5266d3d4e1b78f52812f07fc04b429b82820a6a8a6c4e522994eb61e193aca53713cc94d52d58d364b52970c69b25c1478e35291e2a3cf01248f3475f8cfe1d7a952c665254951b6352946ca9134414a4453798b7e4de28dec479237949663349258a4df185c937545b825253a2a1fc3c929a546160229184a6ff04b4a2d454d83fe50fa2a5c3cd26fd06c62a681b086c7152c1b154f7886a48320eec21f03b910be1e3842ea98f0cf4a63546f826e51baa32c52f28c94d460ff9350a73705049cd47fd8c0e1ff29eac5f727a94e0e1e19382815302dc05454f58436076a9adc13b26b51fce33d87f2a9a308540fa47c786d21f1a9dfc213277d0b3e01d82ce98130f0460453d98796509a90ac3c12429109e1e18426a1830f0486050af806a42ba3afc75f21ad45ae1a093d884ef09dca6850f7a1ee45ac0ab831ca9e71d7488084dea9e316d42de9376a2e708848b954ef870a007404f54ed8fde1d2415e54eb858e42f2a4fc383293e0e1aa74c49d01ce0442a73c03d02521bb2974c1d925d2076aa72c06f00d20992a71c2050ab2072e0d681caa9c3034421a9224a9bf185431794dd8baa11129b3c3cd26cd07762b481dca9b704d437654d9819e495aa6bd1932941535600b8386a9a700dc06b840500e2005c1c254a781ae529a842c2232109161e046808b0bcd10be2c3842f0745534613a8024a99f10d40688472a99b18541f185fb0bcd532e2f883db09de0fea8c2c13923094a76352929ca99309d413b9110a98f13fc20454c582b2055c87754c38bf63c34a60c0cf206d4a9627b92a4a97f0f641fd44f98cde13e225cc4bf10ee12e2a5ec5530aa2196425c94bb87860e8aa5ccad10a0e2ba225ac5fd096952de40d9086a96b43bc82083650cbe09fc01254b3a3861582809c65305a9402e6e59013083a402aa58c6110b153c560e38f14a95f12dc08c54ad82760b2408b54aba32651f2a54c557070d529e202809e81ef03e407b54a587ee528603a94a0a94701ac03381aaa94302dc04a549f8bfe15baa4ec3610721526e1e28070a9331a2c07654978a6606aaa4ac6ef0f5a132aa49c77900a1524601083c9080a0e0a8f6c3c5028e12ac8f6548f8df20254a46c3ef0705522e03b80c3083e51fa21bc3d3086d111e0888447072510de0a38436a913007c0f9827d0cbd521e1e68386a90b0f1c1d245678ce6159aa41c36507820e0aa40c3cb09ad51fe06183f5012951f603b809487230ebc1c8547b844a01c2a3cc147019a06aaa3bc21705e951d62d585f70c5951ce9d28118859b0b3432f5471883611521d0c3c5074151be074811885830b0432f546d8ce609cc85a546b8016004c03853818012004403842a5854a0a6432f478b86ce0e12153c78d0f161c1c8c9938102050a6e084829b054e197aa34c6190b19020604080830bcd519e2569460a8cb0f3c09e84ad09ad4e161e69384a813084ca04546380ce01bc04f801d0705518609e9332886f00c40698070885710ac21b85e6a8bf0c8c3fa50eb8a1243aaa2ec3690711469ea2e91a6a35317dc05751a7a34e13cc8d4545d89da469a37ec50102de422204bc0970dfa4d42a2dc0e5051a040a85fc06500da17ec23945678ace42fa393c13d095a04620f5c72703d551660348067070e515e01181dca8ab12cc07a8118a8a703c486a545188720e8283dc06920f5513e0ff81ad03995136112821d0add512e23985fb082d51261e084392429421606e9084982330442be8c1aa88f1f0c3e753e985d6504a634c045008e4dea60ac47927d1303e6078c69192a0a3c60a544581722ffaa21cc0d025e316aa20c28b025a040aa1fc28f26a150f6099812b183d50ee0659352a87302fca1bc07701254dce2a7855526e5303ea1b8c170512303aa1bc28b051a31aa8bfc1ad22fd50d605f80c717c1000637686e90df21c1400054338546504aa11c3c52845504e2a78555282550c683b873e98ab156462a4c2f808200f4617542f8cb215442a984bd097610b41d1541ba85a3174a0d8c5aa85b50b428f851d199d50b6663851b1989486e2f68379243550ae65c848d19a950a621a937ca84f153c2a98386a84b1eec37554238aa2154c25583a4a843035c318541f99aa333428f8c62a83b0f241c2541b8a32316264bcc731846)) (q (ReplayFast.packedGroup 6 0x194239507987b241e2a5fc44d297d3b763df85209b673b740ca8db2aca3469c291564f8a0a449ab26c4fd0d81592e1918290ac930d941c253198eae43e498c56478c2a110ab22c44b0c5d563627484f513954c6698c84e08d7f17c4ac646778cee1afa9bcd3792c15590e0878b9487d74d8caa283eb088953fe281853ca0ab47cc82a94feac83456c40d875d220211ec36385c309c158fe2258630873f0e7c260563d8c1a58f2a80c26f2a0158f63058a40ac7703aca91471b88d618ca2c1c5490e36160a1ccc5a70c220e642c5476d8a8e0de43b643e781360f9c20a411b826e046ab1cc0a725ed19e62fb81d58cf20752b1bc22d22954b5613492d4ac6b2ef41bc8b5eac6718442d0858aac631854af1557584e655d2b17c0132c5d452e8a582faac1f0cb4962914ba2961aca2c8c6112c1d0e761ce8590ac5f015c084562d8a92182486c52f18a924bc2b15c22121614b5696a84daa9270e6c1b84391a9260e423afc22b0ebd58a623c8477171d589e27192628b8f201c40087f1223e171ab12d3a5023d5456a8a87a2ac1f17dcb07560d845a5832978c1e925e14b0623b92c0ac4708ac196960722960beaaa0c69f04560f64aa056218fd641cc876561fa15e0b5aa18c26b0456071c180943105295876010801f2a314dde306822d26ed586e30695fa88130cf420456198fe2585e3d984d8a34b469426c5615a0ee1f12b09c677067a1af2b08c7b504ae1e1c318844b2579583e2d0862cac1b183c1ec87deab430544276903f0eba456c880880d2b41561e1ee9586abbb577436a55a18d6616ecad0560b8c161b1aaafc5492abd16163028584ac130c5c0fa5607865a4d5ab02d0cf2b3d580e0c4818f00fe056ab00c0cd015957fe27b92128f4f17e435d47518ea21e9a0ead5bb03a94b5e114825925ad57f681c8728856300d401982b0a46f48dc365532d84b24cb2afdd0f50fb157e623c931582a24c5426d53d78bda0de41ed86130bf21f643da91c30efe45b42c993d6abef44043ec55f59c3a408c2469002abe743e42e3464b8d36192aa80d4f12a014f6e94687ea86af0cbca83825906ad4de683991be8c974de432587f122b620549ed53798b924de2af8d5f1154a0cbc4fc55f186620ccc4ce55ef9f863edc2468e04abdb17cc199927eabd70f34a1355e98ca21302af3c21504c957962a483dd2abd578ea61891eabc30c944fc55df9b9a065473f55db8c02576aaeec61b0a1a1b5aaedc4ff2bb30cec36055d78456553a187c30f0bcd16e623b85b8aa8f17ec22f9546abab459c97955d3aa864b0a6dacdb51cbe065476f55d188be573e1f18412aa9f0f74aa755cd87920e2aae5c37916494876272921d05d15726272921d25e5571e0d2835aab8b03dc2c3815a85d313948f442ad84e2041c17482acab87185c2c555c189ca47e43df90f9262d56fe1e5838aa0f341e4a5f47af89e21ebaa79c22b064a53caadec1512a651ebe22687af0fb156ee01b80350ae915be0d2835c83ab07542b75075a3f241d43ec525988f24962ab0c37916393b461ec95609d9f01540124d039a063b441fa8eceaab717cc94782590452556c40455b9a0ee4f02adbc5490c0e0f743e44481822a120407d55b58cae1964a6655b393aa096451d55b1a19e4a5a840c4f709da2d6a2dcc3270d3209bc34285b921021ab2826c26f0cca4132907c66509da483aad7c67304e6478c92255ad8c32162aad5c4772aad56a62e4864705f5413623b904cab4f19cc175869486f715641bd55a5806200cc0c355a389aa133408d55a189da1372acfc4ed25e556763389406a48b09cc922559b877a1bb2accc379297d565e1a592fcab2b0edca4a559386662712129c03f0076094a07ec37901f9564619989f2ab1f452c947558d87b21f22ac5c1971b9d562619395858cca13b4ac286aeab0f183c3e4504d8d0a4132ac2c801211741dc88f83272115560e02380490b21422e276908aab03201c357557fa32a1152abec1b305ad55ee0d981f4aaf303940815577805600bc24c476b8f1a1dac1bd55758cf24baaab9c75d220255c60a89536aadf08ac81f55578a92555aab6c1512a6655ae8b393409e2f00840118f168e8b1e6c3a25569a42e158207ec499267a03f40488184aacf1a7c137919b0d0a3572983c673260d156e2f791c30466156c124837301221042ab2c48d1df5156e2f7855aaac74f3c99e476d892a1e6c3b655618a92181c3e4555f8c0e1f7a99ec4eb2679557688f873ea98f0e1c2084d2f8c02531a696cd2f07e634b2aadc233049155669b18186aaaf1a043f8555581d60422aa9c69f0f661ee43f8915b0b920c0aaa8c3cb070554ce2759532aa9f054482d47d5871e1f543fe554d825e5252a8bd51702b5552e0ad80eb031d552604e809b015553ce23c873d82a213ac1ed94f3207d15be39e856f079a0e0aaa3c3e308293e7e010815a9a633e7c1fa8d30aa6313aca98519d80d64672aa2c0d5013d550e87c8734aa8317d43e4553f84420992a9ecf0109163bf2a9dc0f1295954e672a81951b5554de23c83dd09c10dfe33c837eaa6b152434181e929d954c633483792a6254ce23c83db09bd54c69e98560857311e4334854706f213ac15c4f57a95a045c08382ac8577173c2ed840e85730f6c7348f5709be0aec15c925aaa5f063c06a87caaa5b36a476981951ca5) (q (ReplayFast.packedGroup 6 0x1fac29488db09da13ac47588d50cde489a3f5c5310a52130c6e488d70a06236446d847b0fd62394b66c6192b05372629785292d9a14c402480130022010c26196cf1b9206440ad8d7ead9f0654777841d1de95b360248043008a39bc73b841d1ae11fae34080130022010c022850702b6236c47989350c0a1b1c3f588150f4249e2b65c6150baa10a431556c9878a0f3c21f56c78b4a162a8aac22922a95b160228049098115ce33885a30ae55b0e24e8e86ad830d447d852d981d24b62a4dc04929351f2611587c8accb13c4b3256bf8cd213c43b656bd82764cca3aad45f0eaa541a837c1a520dd5aee134866d05ba53b2ae9d08d07ba08b40a8954f09c20d44ae956b9865a08ac440c60d1101590633e9640a42713bc909528da51a205aa87c1931b6d0c0e23d964126320c0c409950ead275a4c40b56b787860e92b5ac63d0d59438634090e08c9711dc33e864a8cef0cf433b528788f24a1a6fac22d258637d481f53758136105a881c5470bd6440c39c488191025ad431e9374ad6b1b1c31b8880ad67151c2f683d90de15ac62fc9612ab87440440c87b922b64d7a8a7c673277e07cc10b82aa843f087c0ed427f84fe08bc18f51358c1a44d488d87630c6e453a9b8ce57032a36b2878d11f207243c2870c60721c1204623d867d10214a368e1930089bb4a3426e515784560c9417d4585a2ae1612836c673006a00cc157458d8ce64ee4082937120d915ce30b95c30ae616323e4c5470f9159761f1965c9c9f369c72781951d9945fe01f917ea27b1a7c89e512b8c2644aab57d6af09c144f60a883dd2b0e1d6c3da913c9e230c948cd8f111e9542360a883dd211a1c5487c8757227b1384324913ca2374a3c88d913484c7032413156af8f721c640cf476b814e1dac8f4568f8a8e5a3a9e7c5ed22da13c49e7560d8d3e5832b56d5c1166d5a9eb53840ead5717ac95056a987fe18aab53c18308255a96315862d01ba11ca401c8030a495a8e7ba85591e3d37266c585311b915a8606795e69007200c94b569f89da4a5a93fc32724fd5a761c6969b8c2a10fab4cc24b0182091ab4bd01f0a763c1a944d11f25115a5617490732c1552c6a5888e4ad27470c8b6568f8bde42cab46c14b25955a2e305860d143d52fe81c935ea79f4f3ca5f42398b9608e2b42d10b11c9596e27690432c0b4404994535f8d9a1b2c2e2935ea0f30de483c5587845a561aab1c73309da48caaa9d55309c11f261bc85ed09e21f22917c46b245d552622f83e30c2a3c3421f954918125742a8ac817262551d623c837909d61262386c0e302461c323e4c44d20f116761ed84eb08f217b41bc869b0a8e49b43ec92590f6a1ecc8e1877f0f921e5c8b683fd07f6181424c820b077a030c097859ca84b0de4ab19300a7d754542514d5d8d3609bc6ae90d6a68b19f482552f78cf6412a971d2ff10064d12950c47909da4faa3eac6810fa94a66b0292fea1eb13dc8b691bb0d6503f623c80fca0e3200c3574f9b8bba4bf259ac6250bcd2cceae987328ed71ed43c392f687bf11e440388010f2e447c24a91bf20860ed422b83df0ed52cb61938b27834a4a649b54b1fa33a458a3f5d0f50fd52c5e1ee9684961b11ec0a884e0945319c45144b018b5618ca539c1c724d908e611c83fc9453184c8af459da84a16724e0c66f24e123967cd8b330cde480c47248e7834a4a82472cb0111ca2cd4514881321f251d2472cb1f1f362ccc33788e524062c02472cf9b166619bc8388b1713822c9c26292e3161a186c47288e724b2457c59649c19f362ccc58f96592cb629cc59689c1038e49b427c8b00a4db1f649e99300a0e3593c5938b1f21d62c347cd8b3309ca0ba43dc911f0ed21ef497184c30cde1a4c16d81a520e22c04300926ca5c70ba488f87bd09ca47e27cdd68f25c6112cb458b012d1a2cd42fd86130c62095c58f90c72d263e6a971d2e32d1f5a3c0d28b26a5c75a3c59384f30a4a1efc36f92e2ad270ccc4e0568fad1e2c5cb498b350cfa412c58f5693963e5a3c58b84772d162c0433284ed23fa2c349f585e90bd62cb423586132d2316ac315568fad1a593c59a568d963e431c4098a29a62628a2b45d5ff1002447ca3ac7d9163d4db61e283a4a0e30694838526b8f7e1ef487c9039243e1904365515f8bee16aca3a91d10ada18ac8af8690a2771f0489d936d0d9a440431b85b524d55a26042815aa8f70f44a3d56879ba6065474356858c1649a2971c4f30cca4b8c4e05683a4a21b32b40c5f90bf62c0ab3fc215037207cab3ec787084945fe0ff917eacf719bc35d56799f0637f42468f74acef007400d9518aceb0cbc95a567387c6117c207525b8d3a488423d925aace3117c30a912aacdf11ec8df55e5abca2002b36d50d23764a5ab30c5fb2cc1563eac7919aacd70f6c3e45669a1ce50242c655e58d3a57921bdc3b906f54c0633493008b0b19ec2c255ff8cca57faae8c5fb2ba145b6334916ca63717bc98d54b5809252d2b33c5fb0c5959962f694be8fe3141436945c788f213b42e386b30b6e16ec3f887b32085598e235841508224e441f2948727e559862358630acbf141436b565d88be10fab07c5f32c1d1b5e1a186d68ae74efc2b95659867a5962b2dc4fd24c5596627e8676acaf11e423b8b96ab7717f4add54bf86f252fa707c4891c1d59563aa82faaca7) (ReplayFast.packedGroup 6 0x309c46c80310bb217443188c4701ae32047478c3704b221fa646cbdb19360fd464f4c47864e564a52dd42b1849236661388d927d20bac52d4c37984e0bacb6985d110ae0cfc50396e3132a329252dca5b067e5bac5034a5b867e49c41998ca891b3309cb6985e10cb63b3c52d805d00aa4fa461b94c5063a0c7c16496cf0642015402e85df0cb2196c32a85d10c9e033c06e91e5030210540d085d90a9e1744315868d0a8a50b4b4b8bc716c617bc46c4c37984e5b4c7678a5b00ba01540d086590bc2196c62380cf01ba325c0d2831d063e47744fd82c901f630dc0c08c738d1a1512623c5d90ba206944fd84710c61296e6238c272a7e5b4c2a793e905d60bbc646887d10fe296c50887eb18e5323661382ef05da5b4c2a782592dda32342d89176addb309c17596d30ba2253412c88bb2dc63232623cecf184e5b4c2f0865b0ba2215c64b831f05925b8c61bcc370322311ab71c2ef2761464606d86309d9f464461385e10cb65b8c18e815702b23b3cb76953f17aa314c1208c4eaddb055c0ac8ecf184e5b4c32d864f2dda4fa484c4ecf8aaa154c02e8eceadc7464461396d30bc2196c19b8c6302c20c7c16496ed00ba0154b7156eda1fa05142a785d12dc208942d893b122ee22ec4a6887ea323309cb6985d90bc2196c2e8919110ae214c64b831f05925b8c6308c291876065c17787eb17e203440678630adc7196432d86550ba2193c0b991e5019a02c484a953f23a9464632d85e1063a325e42b88532989309e64b919119a12fbe6138bef032a30eab6ec21903e9464664b919118c632a41a78c98a3235b74634865b0c9e5b8c19f906d055e059c082817d23224772b71c25b233a4dec64b8c692da6193cb7196ed04ca4d3c03480d523ba03a408a81870d26135c66fc52919bd5bb61118ce2adc731a432d8309298a0b4c02e95e6a1eb17ac87a4c978aa21554b7194d1192d5bae4ca8ca8a4e3153c50392711565325eb7180d92dba31a4b69865b05a6325c13256e9932a281c1928b36992f06842f0865b0a9e01841118349298a0c749228173192e26945568ab31422198c88d56e398d25b8ab73c31d06915b8e32796e32dcb051c34956e38bb21744318862d26eb036c9d85271966e49c49ba56e18bb2174431656ddadba56e62ec85d12b72595431756ddac4e5b74b6fc53b27795b7632786910c523342b69c64f0b265b4c34856db8666556ab6cc5510aa612bc1d256d38b2617442ec862d04ae0b6cb6985d105d63d2400796d89e93153c45d897306623d2439c56d98b265b52a74d28f29d2541ab6bd4c506395b562ec85d10c56461c06e8e8eada7164c8dbc5d90ba2193c4c389830c5618b46c88691230e03748db537b8aa21554a68937aa3235a848c84c5598aa312a9bac32918d549c65e691b1838e281a65dccbb09d246c265dcbaf09ea2d6a65bc5df0ba24dd25efccbb196e0fd45ef4c838ba2193c9384c139826123464156d18ba2193c0bb81790d8531ce0e38c72ad9f31d4648823f17d15a5e0d28bc0ad0b058c18e56558a9e1554a7a5633845609ac1a996552365589e3278692ab73153c2aa821ea9bb09ac335822b038e46cc3648290a7c356e439f52fb85160a347965189899a4ce28bac5d70bba18b2158c67305624bea87ec0d92a7d43a61e79174a1a3433c9b5504f8cf64de2806cf052046147c80e48e387ba238c1744edd8d1642d26e4c5cf29b9238eb4787b491bf147428d901691b3199487a47eb8b6216cc03847e9a032373c20e900c87bf13bc1cecdd11d0a0654782405387be014c1ce88df0086012486888d70c33407c808841d1ba50f7e0218053073a237c022839f88965a1cb4b439d80a60e7489388f2873b145c02b805b09ae0e74475839f07be13fc029902687bf139446d439f91aa13c446a8053008a130c46d86190f7e1ef41ef90f92072235c90f910b08ea0e7c47246198092010c290904f0896110446b439d91b60e7446a84e900a6012402184c30fd2235c22083e308961124290861b0c321ef49f088f28fd313a40298049224e23cc87e85eb11c658ccb1343df87ba012402287bf21f246fc3f48475098223621cec0530092010c26183df0882235c226839c87bf130c225839d89d25b4476e405387be235c30a84c30fd6237c1ef88d71b9223ac46d96cf11aa011c009801100a6005487491891002447c90088d90a120e74b4288f2a31317c427491890d695b4687c86df243e18ec90956cf89d2012402183e32d9e110c2258521218e1efab67c61b0c3223ccb13d2f711c94f869f088e49b93372446d520580b6015c26b4dc99b92238c3f588df00ae01540098011008601140ad920509ca235427f92278356069449a52058986496446d51378c2a012402183e3226d37261ef88d7002e016c2d591cb2ce20e0a1efcdc911d619941ef4dc98d423724338854f0fd6237c02b805b0986135c85a92052c4e14843df90f905d2236a902c671002a112c2d590e70d2218cc844829722510f7e3f583df09e6237a1efc4c30fd6237c9028dc90aae489c40586e30a46148406383df11b5489e8c486ae9b93489c475841b00b601543f58dc9249611ca913d22711c537264718dc911d6489e33196ab11b537264718dc911e619bc3f588df0bf21e9c309862b0b264f3c27f88d49b931b1420d87eb0a21185e30b95828fd7))))) (q (q (q (ReplayFast.packedGroup 6 0x4142448c5b03be174432786c318ba312c6138be7275d013e002807d1972013c0af816d181a123c62e404f800a01f432c865b01f607ac3bb86590cb603ec0278005006202d40bc96d1088e02f405d8b9f0a760f3c39b86292db22ac40cb8c44956332e41b985512842469c65b90ef009230442478cb88e6f065c61e444782f232e40f58beb091e3002027c005088e1cdc55881791972013c60f848f199d2e7e0cb8c40809f32e4027848918412ac603e8777993630ea39bccb900fa057c62d848d1819111e00280b50cb2196c0f5925701f50ea662d804f181907ae01885550aa64b92027c48d1971012e1b98ab0800b01f465c83730e6e03045ec8005189e321c02581751561012e65c8489191100165f68bd917a64d441d4807d016a32e41b9854f0aa218a45fa8005056a32ec84a8c2918b631846288c57093a2e7a002d10517ea2fb43148bd917a64d441d4807d0096013c02680b519722fe484a8c5b189a314462b8361093a0e4c2238777000a07aa5fccbf5075201f405a909518512fd65f6862917b25b4a5e9c65917a612f25f6cbd907521cdc061807d016a32e462c8cc5035604fc2468c1c97b302d41d4939517b12f460a38bd097b301f46314b9f973e595462a43a98e6e01f41d48bd90a762f9e2978c5e97b3030c66643a98e6e030c32c83a9097a12ec2818bf719990ea639b80c100fa32e41d48bd917da2fd45f38c290a7212246194bf59972154462d8c870a6614e43149105186a333c63d83f916992fb665c83730bbe174420b853918c52f9e060807d1972153c2a88be7189e315c3149105093a31445a68379173d2f9e65c8539091233725ecc737018601f462c8bd90a5a33225ecccc51972122466343a98e6e02dc06185510aa64d441d48bff087233225e9c3c3285d1cde39b8cb900fa2f541b98be717da2f642988bd297db32e41b9814717a52f6603e8bd517a302d40d5473797ce01f45ea813f016a32e40ba8be509121cdc5f1407d80fa02fc05c8bd1286a53dc5f3407d97b201f4a224bd997da2f645f9c62923b12fb605c807d19162ff465c8bd90c5230142aa854f29ea2fcc2ac8031016a15441e796eb17da5b645fa857d12d245cc9bd8bf9056e2baab75c0b900fa519460156d9808e32ec8b9937a991702e403e8bf7085a300a218c43117ed321633f826f06052fde2a88553297501f603e80b501552f660628bf717b2031c642942919155b5e1d786ee985f0ecc3774c1398f2304c61756b78aa21554a9053cf808a4f3a5ecc0c5017e2f62618c133024a30c263cc041007e31e265fd6b7197d51160639444abd708948584cb999724f6465c95eb23b15b562989394ada7193c34a56cf827206aaa6dc3b129b5304e1658c12ad6f333c24e8c32ad2f11dc24c56158bd6198c79f4cc199921074660559396b2054458154dd8cb250b60228049097950ae4e9958d139950869b08bc309ca2eda972c04325c94fa61e784d6a79f03a4877537581d21c9a9a8c5510aa65ada882c21522094c7603b80c101254c6e03a8092a4e30fdc04c52558a5e135a8dbc0c30dd1452e01f82050dd1000e0018092a1eb090c9a8506d8cd6199c4ff4bf7817203145fb4c9b993606440c98bec9e93193c348869302861faa66cc5d90ba24dd43184cbb8aa2155410a81f69967051c8b14c9b9852065c5f84c978456452a35dc5d10c9e1aea637c34b063d1d3634186090e99308e036806f05e930466088c2298a3315c626857d18c130de1f7838897bf2f7c6714c138aa21554a064bdd893a52525e9cbdd17c612345e94bdf98fe15f46614bd799c632e42ac8c74974731546304b898cd243d2558cc13190d2a5e2f0865b2dad045665981150695281698d88d9ac2a4f0208ac5550a9e23643278d9103b6174435e85d90bbe31bc64b8c6926f649543488693027a5b64a13862919361fac8da940301aa033c221833d11b24954a13864f0d265b6409e85550a9e36440ed8551140a2f2c5568b8916ce2f7c1c78ba3099a0454084969718a1281632786910b261a4c2a78551140a2f5c5588a87151e2f7c1c78a97099a4f3c61b4a058c9e1a442c9869313aa278450284cd279e27ea5ebc94d038e2f5c51d4c9b8bbe196c2a785d1006241b44b88853116e4c740e38bd71225325e63788d90c9e174435e8c9b06760bbc46c85d10bb218ac8c3854f0c9e364406e9177192e0bac16d82570d7a0c8465d96d511de537445b4cbb917653744794c9b98de325c17582db04ae193c46c85d10d7a0c8435d854f0c521a34641817b0676507c5958bc129ba2a9a64bc64f11b2364442988572daa18a42d8868d236a507c64189fa98df236432785d10d761af42ec862d0b62509c0c0817b192e3342636c85310ae1faa61bc9fb17822a9c4a68a56940b154450289d513d227841c78bde97af31bc5eb83f518d9309e627823d18a5236661b898711b2309c2ec85d119365b8c06a9420993746dc61bc8d9184e5b4c64d8c371e9249c42378469197605fc66c4f4985d60bb40a085d90ba23d2431780d728d604227a4c2eb00620b6c12b80d51e923a3a61bcc2711b2326c2d882eb02ca0bb40a085e10cb604240be946b063a035461b4c9b99362364613854f05da0bbca1f9271994a3b3e2ec85d10c61326e46c8c270bb2174464d862d194b0354a9f4c9b984e325e3468a5a986f) (ReplayFast.packedGroup 6 0x399243ec043008a144443e8893128224744508887223a204c87c88a31ae60644a9b48a3809201140ca8e71083a39e2450c05700aa06aa449c05700aa06ac449891b034a221a449c1a509ca3c02443c0490086221677b8d8d083a3bc243ec51112c6254449784e50092010c3f448798fb24f4c8b6486face2247c22f85fb07c618542a98551197252141b984432ba2500c9a9485f801259c448f822308be18541f18f0d087e578c06790a10c9e19642688fd509750abe33982ae90bb12b495b4859819a4252429c13b28aa4e1c861443da19a10f4a60400d8bf621ac11b8551231e47249fb800d2cfe42ac9ff484b8b5246b2420c241263920fe004947a9073087415193f9273520be1da802f018e04c4374482b82860424339939b07961a34a4f836905350b4e17682d28fa3577428743918082132426283908b0316043e88420904f090c04b4825817e51f23e9c3b5077a3fba3b1cee306a63e52361c0bb0182339a2cbc13b24ce430a159c2c9056619cc8614571805a4d221f8c00900e245cc111869086af002406e908522e61a42195c5f70b564e2212dd4d105ad018e0048045237101867ec8d3f07ea3f4202ec66509da48fa006c5fb0c2211a42d3862a8013003402e80090b2e211a006c009001a234202ec7d3001100de333832b2c6d00d62f28412801f05bc7c34009806a002402e88af0d32216401b91cb0b4a228400788a90cc617ec3128609110e209c11482590666556c88183f11ee900d602e803510b2096c41382591f1500d602e8859006a00dc2c980611142096c41382592d45018601a80370ae1017e1a091cc80bb00240068037239601744c1887912da3eb4335884b0eaa541c0e3832f11d21cb41a0874126de233202ec0372396003402f805d00c2018c361887d22ee0d5c42946c3806e472c36187630662312c4a147638d860cc46208c4b10711b0e004800f0bf63eb43338037239620bc42f890306621d54a8381c711a61cb41a0874126de002461088be8d734f040e39077108110ee11b85a51f5a0b1c34843578cce53a2005cf6b1a56090c78f4009917a0cf419d805f00ba1f7c0d5800b0012056cad284ff06ae2214449888729e6209a1abc25b00be01743ef81ab0642002c004815b2b4a1ae427f843b05b60d5c13586c2887710ec33787df00be0174031869309ae43ac30988a28d871f7c3618357104a0bec83b87631e9621bc4a98755107d0d5e353885d11c20d5c41548738cd64c0a423c3431f592096116822b104910ee006843a8feb59943bd82e88fbf17e44e0404f809e36fa14bc2c10cbe0a5c7a647298bf2184c316425389d64f5a122c5ef0fbd00ce337922880630fdc7b8402784d64dda006c00d10e61ca442382290c1a09643fa86cb102e432c12788c904a6455412d80330062009c01a8037117a0c8478f8dfd1eea34ac64787ff0412091405b8075025a41241f880950df21c7c3768377289d23260f188af046e165c4bb81e911991fd6394800d0cfe1fd478788cc8feb19ec33f87290bf24f74454859711911ca6423887304b2183400687f50cf61ca42fc86c304b600d49ee8f1f038e259a394c97717fe08dca8381e30e5224ec49347f590e6211c197800d0d96205c40982330eae541c3fa88e117fe231e19d88bc908f211c006884b117b17e499a4847801a211c4254881ad525a92423c33d104e17e4190887327ba211c88588130eae1fd419d882a90e7003443c8873110217e49864881801a21e419e887390b221cc197882490e7003443c86c310e600dc4408fb706f2481c42f4881801a21e419d8859001a21e43618873104a071c2f7885d04d64f0483b866f108121ae30896c690c708b4440485b8cca558a006c86b0cca218c42d860d00c200340f98037239608dc46388c90bd619ecb0a927f06623c9c45e4863806200dc8e58597189e200481c931310e6216488e88632ba2217c6208824989f57fc33286a7251e003c417c5fb105d21ae33f8665265e21ac30695ed107131361348be6989713b433285f124661f62620c37909ee302a61ec801184f41dca5f4c218bf6003a60ed19b22b6206c3ee4c118cfe0c9ca804c0d8bf259ea605d2cf237641422cec6690b3930160f1823697ff00dc8e5896c97fb169434745718bee15c25fcc67f1ab92fd6143849897e300f49164bed838e59b25f5d41120a12f9e2a3919e97b3090478e4ba3832e38f24b8cd8f1c82065c74c47659d1a1d947194913a74e136a373c6e705d122de77495651bdd10ee46888530d8625c445b81c70d8625c401a80370bf259ec27f843b122523be676823f1bf1234646896b1130523462cb88d10cca214cac787d311dd2e7e1c790d291c3238436188e8956317cc64b4aa9838e13ac1bc8f348fbf151c3ef872923651dde334921a87470e8c260473786f24142361c6752b75160ea50841d2afd0f061e0964888631a0c2c1407d8bda4f42027cff5083a3fb2002c07d197200140278c2902f205c4619848f1815013e002807d016a013c0b8843118b202f49a98bf0888f13b453e443180fa00140278171088e059461d8c9b0aaa153ca7a8cb906e605c43148ba30cb605942f0817d063a314c2e8864f02fe1b0c2a8910503d610c4628810511ca2aa41958bc8888f0014027807d02e205f40bf8c5d1972153c2aa8c4f017603245f88c5903d6)) (q (ReplayFast.packedGroup 6 0xa4e3e187cf1196229c4b588450e860a4c45686730d1d2116334802d005e470c4838560852700b401582dd04d219b414947cf896a211449c87c30f9e229e338868e8f9f569c4568681104200a4016896b0d2e0bbc17690ef0f9e229c4858c8b1295229e89586cb13011f3e4b5802f0f9d21163e184b5124a181c017964f23a21cec4c0896b0ce619ec45686c70f9f205c8e1905110911f0e25a8925005e00b42c985ab12d6229c49c87fd0f9e1f0c42249078bde2122453c607005e00b4b2789810cf61b1c40b91c3108b19a42af42518eb6432c12844a1821e1284843479d81da548a3bec5ab23511d1e16d8696892f00bc01584c3099a125c23b8938896b12d44a34745845609ac014802d00564f043ad875904661d0412582950c6e53c225ad17312ea12d427284eb12ae13e448344b5a31a229c25a89650cd645cc4ba877d120e13fc3008d2f11ca09ac016802b08f255dc3ce8747052a0c8436044b5a2e625d43be890709fe34bc472918d114e09ac016802b096a0c8423c866d2aee1d1414a477da31a229c014802f07b621141fe877d0f2e11e43369576908b17d4422518da2e65ac44ba4d2fa2e625d419d8029005e211469788a708f219b4abb879923861dfc82889650cea482c48383db0bea0ff2697d17312ea0cec8b989751a5e241c014802d2112322c4b2518588f255da8bfc2950d92092a7b8d41504463dc28b9c94722e6199427684792aee1e5cac05173866621128b8c331064e29aa8afc21d056704ec159441f8182080420f931c8a9b153414787211e931c24454400980123d228aec009279d43a600490e8a2930024a624a9780122a5a3f5c0090fd54446004949a9453002451451038012457a87bc0092ae943ce00495ae86ff00241bf50f1801254ba877c009234542ae0049184a14f002487b50a18012532213bc00904ed42660049172a12f0024a5a508580124212830c00925d541260049354a05b002499b4ffb801247827f7c00923c51f2e00487ca9fb700248f24fd9801247727e8c0091ff53a3e0048e8e9ee700247ed4f71801246d27abc00923191fb600487ec9e6b00248164f278012444277bc00921dd348e00490a6804b00240124071801201c2690c15d1ded00c669080311ef60fd47b9403187f200c2690cd271a460fcc6904f1d946e28bc3ea8a3299f70fd467d4f0f946209644e44ef782c24cac1a5932b1dee036406d805500d206a40b18f0f11360d0a787c00926563a6431885fb0c6628a445e821f004609d41c290ad0d1a469cafa4ef78ce6058477b8f0f224e1a44347853121293c3e004816126563a6477b8673068e226c62f821d212a1a3c29d8fdb0c5600542fb81da9def00243398ef70fd60bccb724ef78b5600540088013043e226c0ad4ef5929e24f449487d512f538ce0f48e329a2f090411e8d169de334f411f8f309d33184c1a54e79811a0fb2738c009152e316271ec663229138ce87090f323dd37be0fc92b104321a5a6dec4cd0a7935c619b82aa9abb151c33582690fdd195e32c86570ca2589269fc009079e457267ec40528c5171e34c85c684a719a4129477580821dd267ac69d250d00de135803699db0104a6d42b184e60ac2673c3252c650c0e33e8302999f00b48bf4cbb8bda56622dec6692d5508e62de82388b1b007c2c64cb78d3a561a64bc6652541323e33494748fab181c3ea4c8b8bda5092468c32911a132262f69530990f19cc84c48a9824622a263dc0e52881318606780aa890311fca49427d84fa1202156c6730559317e33992aa98b319cc94e4c558ce64ee2628c67327890aae33982aa8c9b193432786510535313e0a081430d2d0ae634e82b88edb19a43b64c218ce63d5a5ffc5fb2cc5270633e927893071994ad045cd8d3a17324bbc615298525b63399060920719cc84b48d384d6592a35fc6990d7d23463359430919300241e98223231922a6071810290fb0da4a434825a8aa1c8a3bcc2cb24991dd606396d68e270fd441245c98f0e1e8a249c5cb0b921a7423c92872c2d1026021804910fa110428788d311a221f4464849311f6010c02485cf008e1024aec894f24ca200481c910b22122522204c0130022056c47d8409129e19948b896cd1291124e46984e511a2234c43e88c9008601242e780130022124c0ad8903241e005c02d83830e26102602b8055002610240d58109117e061a389c8eb02a23ac4878880112d9124e43e88d111a6232402180490b9e015c02a95d90e2606ac24947138e26412c4874713808e19ec88489088927005c02d83831152126c0218049083601144bb81a51dea24d47778e3b02960594a4e8def0eea1de407181230e0a1c4c081811108f2124c96a49779152069477a83f51a1925b61bc9265239625ba4b3c3f519f9254e74281971ba1250e0c98d70927706447424903abf22352469c8d110fa2324469890091d319ec470c6052bf5234e4a0804710e2234c884895891a719ecb0d48d1a26e21f2466c4e509e6253a464c87d0c2a258c021804910fa173c22183e3122e254427388c9241e261a464c6c112c6015c02a80130022010c022833b02b6489a2e7c5cf0baa110a45fc0550022027a457c651097922a602180451dd236f40ca8e689147343477a83f51dd1224e00a805903b20caa227c5fd0811028e1ec844f0146108a443ccf507ee) (ReplayFast.packedGroup 6 0x363674b872b1b1946a617592529a974254b7281aa9a8b352c8d48d5307e635128d4c3f507ee400a80ecda11d46065c7254d4b9ff2352c1fc901ca34b353c1fa8ffe9a8f33a420e8d469a3b34746064ef18412083478f4d1d82f622f2005c00b1a3a3bc268bc4e51a2d127e23d849f2cdd4596196822b0be65ad417d503f82a2447c83b92af207d440e338910292b713344ad514f86864592642c151190943a60a280db107d433e276959f219e48c20e8c5f32d71073e198936a809b010c874400391521c2437d872103a2073c0268002a28f06d40ec513b8bbe1764221512f8a02120ca8e817f06d2104a86cc019015500060158000a0d70334a2884392a3540b602483c72bd53ca62b490ae9dcb051c26b4e9da28e0544ab54ba3947e0afa395c193174515d62a785752b3a007c0db872a9c0711dc34292da83ef06ec0fb4d7f821624d40c881951afd342e77283f91a1535c62fa89fe95b319fc33d867d15b134de28f8e149a6b033c0384d298ad24f32689c6c5083614446894d1b8cf633d268bc1512baa4c1268ac3dd21b12fae25482d6886309a42184bd98cd241aca994a01836e077a4ffc26b0d730ca435c49cf9a2e273a4fec6690cda2ab24fad40513ea08f41218d2893eb2f6468d498f8652263a4f6d399203d27967da8e03091a3f0237bc8730dee41424eec2430ab3156415f49cf9e5208fc69a49bf847e34da4d9c02f005a00a468a499f8bde48ea3a3c5930e8d263e1358a052782164c3ad87590d2e470c3a082db17d50a0e010802305051e962ac83b926b10afe3d289bf131e27fc15f89f500670cec01946a98b7618ec35484d8931f263c4f6485f90be21be4379630857f0afc50089ed19ce273c3d289bf09ca11e435b910109b2170cb4195db13fd263e15f8a0124a246923fdc15122751d3e13a81da885f33d43d942bf931e40b44d9874f13ba029c15f89fd0a9207a44f686830d3a1fec4df842f08f25aea15fc2bf046d1d3e81689b3224e141c87589ed0e9e27d23fdc1e90c1208b413791eb0ff50afe8b2902d068640b44d9899f23fa43ac4f682bf13e9267e857902d136627744f280a71d3a369c16e899f04e635c274ec0b30162006c03381f293cb40b44d989dd014e3a744fe8551046e40b44d991270d46085c0f98597003602cc6ba810f13ca14144fa89ed034a363c0a2842f050a0bd274ec57703d24ac46cd9239016602c474e801900ca033408b8ec503223912816c7f7137e1e963d289ff064e263c116898313d9241e33982eb0d21210e135832305f51e9660688bd13da13fc19e89cf2ada267a217c99f108610bc23a88208e9f0ad47d68343057f2794342847b021e10bc15f874f0f4a44ba3f8c4792ba510be4cf8337085e22f44ff465782c63b22217c273066e263c42188210b1a10bc0a5934721e64e8c4d98657090627948a7810f24de27f40f48e44885f210c4108273066e263c54b858d0ce61a948d489e5205a3fbc23f8341184219942178907139d10be8d689f509f6133428287f10d1e14f421784bea35b06948638715299a066c05389dca3530cdc4c791a9249227d28d4d1fd13ba54141ee80a71366043cb5751a5a626263a8d1c06505e9467e134869d08f61fbe08787ef0e920afa8c6c27105d60aba10cc1f3042e0864348517386f24864980464b8cda09ac3254d119a223bb41fa8ef8a08f173c31847e7a08e1f9a886c26b17cd434e1c6886aa0a70da41c3503d8bf2184c3154f4381c6510279dc0b7286d3c4e09483b1093a132a786c0c328f939c682987dc8b7f170c2df96189bef153c338865e9a5f4a0435b4ce7abee1ada52ec6b70d961b348809330947f21e4941925892eb09c4155496b828652024b2c4e525e5255e10d82aa8d6f1adc40c880b09d24c9a35bc9570d6e20644b2495792ae1adc40c910b14b9259636586cd0cfa242a4abc81926251ade35b8c0c928f19bc2d291c927ee560c8fa868f079e05241ab42fd8c920bf235bc8191016249436586cd0cfa1adc485910c8d6f1adc45e4925ad0616d497f46b7928e202c190936b1032442c3ae935f0d961b3433e86b7124a239235bc517129617ec4b2910d0d6e255a4b2c94b0bf64f724a3c80b06424dac40c910b0eba4d7c88e86cd0c1a5a2c4a38a3e92af1a9430a83e308be59c448f822304ca01a4067940310663c342219427299a0c2c851494b867614024a3c6cb0d9a19f419d890a924b1834b4591531441242e306963d22a6291a483c3db242613bc9f74213842655ea040c081013d07be0f785a91bed234e11182151bed229e33581c719ce4f84469483387c6500c067908308851f3e2fb85ab0c5d12d634e966a86e30f941b84293852612d43e7455f899a474225ac4b525ee20cc2af91fd114d20ce1ee866509da11e48d291848abf157c41948a790a2157e199855e90d33d0c79d857d1e25212610e82f4908b11c493a46c7864e1b1c40987570dbe1abc31e903c8f9f1f3c1494821866e39c23e7c665005221a4b6d88368abf1994276918524f648c2149c7df0525125e2b69290852712d441082930986133449c86811092125c4b5877d145224944c0838f21a61e949454497805a00bc33485ef0ac2485c24b4293896a157c14947c3a88e1fca2afc7c3102e470c016802f0efa18544b586692602157c485859327e51f0e8fe910b1301))) (q (q (ReplayFast.packedGroup 6 0xa76195867123960a7494950718b5653543f5463b961245dc4de463789d24fbc83887bd0c7618dc94451778be6216a636c5930b6616ac3f58c6d22ee22ec5028052a0e313a483893ef89d214825efcbdf12d1237610d829c913355140c343e587ca105241ed50f1d591d164af88dd107a1d1444c4e29808638a29eccae9177e2f0c3c489f8a7af12b44b843e587ca531a9e9d027203e147478351ad89a20d5a757d6a70a0138966dc8e63032e3aba6bdd1ad12e135b66b68d7b032a38926b6c193032235b29a4c151269146b62568ce123594f4635d93a6a79f4894958d6871e0d46b67f393a5235920ae9ec882a8b070ebc2c14ed5aa723b52938c0c324e10aa695882a89a5f1394697472b82961caa89dc69d2b6d3d3e1648f4e97b313ac5ec47fb89d21fea4a3c5f9128d1d1619787448b1b0cdc2c64f93a2763e4a8f2c12323c9377e0958dde839707fc0e553c58c2a5972240c13922c50fa61f4848081fb17b407e4357879e0d5a2c0c6070b01160e0618582a12f1a9484b50a78bca429a9dccec51c8a06546cd53a7a34e33721d1c511074542861a48fe69ae711047cb84450092428213ec34704fa3f646b95399869235629c4c5111fcd4e068b382fea6f715f4a104e6f808239ba997c1d7067d2336466895d09da25023b1c7631edd3e5e2208f371f27177c2ec8444861b1a941864f6d89ca2eea743ce8709ca13cc5274e87949213b452a4e01a4960cfa300d26307961804adf4dff9d0e3aec0cb8dd29b3b02e40628d9c9a93352480c8d5107ea4002685cf6d1f25228e68588a29a5b34b41fb83f91f2d35266ff8d4307e635226ffc3f707f23fd2685d32f1a1537e6a7d834a99ff08f41208cfe85534efc0fd827505550a267008dff051237e20f0c2a903c14dde9728f00a3f747ec7835371891e25f29b7c16b1bc94d7e3468de4a6ab05bc6f253538182030c7bf534988f2244a9a3c3db00b94cde3958ebaa63f0f3c20846d18d461b4498f5331a0f602aa997c3f707e6341a993d3711dad4c7e32f83132b89452e1e58f0987821e2c2214e899d123c22727d14b1c9d4c6e1848d58a61b052426b5305817202fc674526f89ea139c5274e2794aa29242778a349be349bc2414d7fa0f601fa14bc2970d2135f66f88ef899370da4241460188221804931841507ca0e1a2e3c6650b8d2fbe64d8bee9adf35fc6b781931c4d35be6be81911add4c0e34880ed05354bfe34882c11e714bae1a78fa8a557486c48784e7129d49ce27389f0a43724044ae84ef128146a636885e692a7254c75c514b869e4dc26f2cde524353a7e06a83f09d233b8c9398eae9c8f4df40c34d798cde0cf43ce497d92fa35e40c981911ad522fe06a88bf07e138de7c38e2d9bfa123c7ba497192e238dc6c081951c5938de0c981911ae938a606783f0927724ec7824d899c8e549c74f4339867246a49554d7f9c6e36240cb8e909287452c751493b92763ae249ace291afe250c49a52e59d6e0644740429d853a49f296dc6652c1d4b5618487caa4a74e8c92952af850a0cfa03fc07f013d00d62eb8034a5570d0c8c682712c3d4a869ec928aa53b4a2c0bf91b49cdf00f4737528b8ba2177c207474f8ba2177c20b42a9a15a1d3c1544ef78cb6196477b528784ee42b208dc0e90235484e01e921286cf0f2c1b34e299afe38a280dc3cb06d2527a78bcf1720354a0e83d9394a50302c43b2527f844634d289dd423227549ee1e283a6a4f30f2c1c24f6d9eda0d4c77052758a8e15245e55267836a077a932d46b2702056a929d34703e53c564ca8323165e3c544e14f279e4e110a78bc3b907663faa161c01b1e2d07de10b82c303ed36c60ca8db0a42701049094ceb805600b40148cea9f3f00747cf52518626197a924c3e308851f4e1d787d29e2f007c0ad4ef781f63bda711c5531e2d35e66bc81951c4548fe22283a588820fa41d2523b83223ab2919c5870049280650081df0aaa197a916c01d0749359e01e8d66a4530334b6752279d9236840ca8e4aa2973b240c88e4a9ab336e477181951cc5355e6ab8d589acf00ec6b34d4f9b9a52846a74ddb818e376a6adcd5b1e8d34d60218d349ad34e0404f4d5b877a452a6abcd5b032606446ab4d5b9bb2065c6ad47658eca35a290dcec91ed60d3c7b251e1856e0b9a6f8cdc7032a39ea6f0cdf11bc2358a8edc043019601c26edc0b91b8d357e6ed8d5e9bd7086c11082ae9bbb0f246f546d78dae37742865169834e06a40384ecd8a3a3dfa71cc22b22d137ae06b91e09bbb186c98f4d619bd637740ca8d609bcb095c8ed8351069a3b326ebc12b1c7135666ac8de5032a375a713c1951c4d486610381e6a42f11ec39e5213807635b28f5c1870032027a8f2c0e302213a2674481951ba9478e120931a9bc306546f04e39825e048c71c4ddf824a04cc6ef4ddb832a376a8f0d381294d30be0208c2e905f1c1441751dd8bf659ca834c67120d1476609e84d6a39b051ca4051bb87de14028dcc3b529154296852946f1ae64b628dac5d10bbe104a8d6cd73022d427e86286731ae515ae2b5838a9ec7427c7b182071e45427e104820d1e353d3e84f82b29d1b3d3c1008f649c430844acd4d8d84f23fba250c67d094134be23c8d2e9aef008ca034d699c423a340ca8d768ecb1d940c981911ad135ce25482cc8e57363439581911ae5) (ReplayFast.packedGroup 6 0x25c2185c33905f632cc1858fad224e43ac18490cd27ad2206352894b0bf622042f3430b86720bec613830b234e252c596827919661a946368c11095a3b7416a4c6d84f21a941848c6d095a3b7416b96a1126931b67808eb726ee064c85295591b9d0c2e3529631094a0c2a613c2fb1966471a60acdcf03263ada608c1a51e012cb619c8b2d182a1294608830b8d4a5334b38830b27513056596833905f61a944bb8c119296469c5ecc34b1fc92cb61a59388964f12bc99b48dd89a2234c30895831a7e4fda453d00f276a3d7a368c68303d25aea243c1a51ce10ce617d84d10da2458c45386a3224e19bc85a90eb095a129446e832b04ce17e430986a30cde57146bc8fad219a0c8426183430672364413292ff249603742c995bf181a138c5938d6f1aae25f49a48487165a1ddc2268b76965b272c53e8a0516a92c9e6b7897d22ee2c9c57b825316152c9e34e91e9089a0f743da8aff13725a3c50e48a7914e1b42588d26512e11b463688c0d02de0bec0bd84d1099e19bc7148d7a8e53185492446d185f61ca426182570c6e0c84368940716411ca626183211eda2c9c7b68b371776281c23c81512702136a368c1a5184e448217dc2fb0d461b443098fad224e43ac1828309094a12b485a93a90cde2c42368c2fb09a2184c7d69127094a12b45ec866f1a3a17e439486d10c6216cc5964bd9914e0bea596c04d12e12c463199667277a4834474c501234e24d2453d127094a1e667d6833f18a20d0a31bc1a50f310f9e2ea85db0c610bee17d833b05f60f9c31b86c7175a1f244009039223a442c5ba915317551f26190930f26ae4eba363c4c3034a1b1c3cc84c316f6454c48f8bb7234e5052363c1a50642447440b88131032432c36f86e326d6148c9d7932d149d18de17d83e70a4e18dc36387afa18e596c40992848d8f2e0c8a9891f178623a45b04637899e134417d83e70a4e0f74b2d895d0c6e138c8d394350bf647243198bc3089619ec36780a71d0d18de1ee965b08f24de433d8bc310d629541c6876a8a4f130ca0343e786420cec26183e7177650445d743e7898611e41f38bc70cca13b42908b85123e508a290c4ed0cca11e48df885b0f6617ac3cb8bc1092a0dcc8e543e789863db40d2921d229a2e3448f907516d90bee3d784d1099e0c8426182f90bf2303427191c905f60f9c4a0829d0c6e2dd21f3d1c908f20f9c9bc852102a247cc8b384da8a43014c31b8b0887cf190c33d934911c90bee3d782f90bf2472460684e30642130c0d288e70a4619ec3de8c2711c90be6268832105f60be458d8bad0cca0f9c2908b75234e454c363860517550f9e58d8bad0cca182c88e86c710261b7cb0393ae85f31a6c26884cf0642130c1f38521234e0be21f3c3dd2cb62ca4ab991f285f71344267832109860bec1f381a50a4e1e6627985230dc64ca2293c4c316422dec613891f0f7a59421f3c1a5223a204c40c86df0dc64dac2918527129e138c22591a7083617eca1a83e70c5e184415d83490166430468942fb8642130c3cc82fb034a57048a68ce716050bee261891f05f51e6627287990bf6419a3d7c4d1099e2cb42fc87af16221f244b188a69623254431b8b7c8f9317e43d78c0d02de584c0bd81a50f9218544478c6d0c591f2628890df16211ebe2fc91c90f5e2cac5d787c917891ebe26187ae965b0c845968b81978e2cacac28bae965b130c7b68b81165a2c8a5c0c4c3164e130cb564b2d965a2eea354c6b50d521aba5afc67f26f127de5ad89f3154231045da499f8b56474a3b6c69b0cf64974885429d981a138c337833d09fe0a743b6899f15322ea44f58d7116a5267e305847923d24de43da87b30c7e19ec5af954113ed1db658d8a6f15fa1db433691bc914f2e1431bc6150c6e18b23e4c3dd0d3e19bc6068321067a13fc55389fb053a2d8c135822b178217d4aaf899e8f5f17e48e48c0d067a13fc14e8b810f922f643d7921d13aa229c5b347c98d3e2ee44f98b5b176a181c3e44bd9950e1fd45564b8196462c143fa8b308f3350bc2d28c1485f30c8423c82f90cca4c3c40388010f2e40e424a83732396442c3cc91532c691e6659e837916fd1db6ae58afc85f32d84594895d170618548a98bc30a92181433d82f9177e0cac2fb85ab265e18bc233807085f311e433483790bda2f643b6849505f212d43cc45218bf6247c5c18b7516121994276930f182220045669039221614845c0518396760de45bb463d96ae0de45d84637911e1faa290c86b0c2216940f7911108da18ba17dc5fb06420bec587904b0c6e19ec22588e50c22169431742fb89ca11e419095c30d6e297426c86e30f36204c2e583d70a421d5c22582fb2d4e18f48c146c78d8e1abc321880120ee37ec52454358bf616ac3f5846d013a0f92833c2e90f5e419cae18b02a8634e443174c1589ca50bc60a86112c8950be17496952b8619ec4724f6d89e63db2a12c4190c61508e5b185f10d66201c3cb849506e60de48e58bc0a8430bc403850d1a1a20ba287dc7eb0c59419e87d90670d5d39c616e8e70a82b19ec473541189e62c9aa03c1a5280b139429186e30d6d4fe64098a5ca7df09bc1358a62a5272bec4dd8b1d188229b22d7c5eb10b50a768c786710bee0a74a2685ae9a3717ac15f49ff8bde27fa5afca7f16ba2d4c5af826b0a8e346a8bbd56115f5)) (q (ReplayFast.packedGroup 6 0x1dc03d8ce89c3f011409d8e8f0239385e9d18311046203ec012484190823aea6a6cd4d1d6935563138621298121067c48d551c3e3f344208faa9a9b3e046a68e171f823e8c420cc7b268621021e3c6510c521a3a1d2c3a5078e537a1d2c615088a537c2d283a49cc3036c84a4db79b6e3ab40cb8e609dbf1694b6e4eab8bf650c24e7c9cf1ef5397e6e581931d69366601f803b1b3138ae72f923b1c553a06344865e9ce3131454a4e67ad823dba72fc1911cc137166db8e61032a3b821e3c3c7088136ee34b86930ce24f2a6bdc26925c101be1c5838900de515a6bcc48f1c3135ce73381951b7534661df83b3201126fe68c8f2b137e3d9a6b8c47b07ba4fb2687d58d24e650aa680cd011ae2343a692c6732785346668c8d2504863c6268cc241047a34626b8c57d1a1134fe06b807e83a7074c1554d1b8be6346a693ccdd19aa146c6314d138cfa57ea686c6692acd078e82e81e299b338ec777849d1df532c634f910c98db09c4175961f260d30f608487ca984f06546e248df91be403246ec8dd204d1f9e3f391249823449440986df26ad2f863ab86df22c92f161bc897c97570bcca104b818ca21a3a596c7eb0d1d2c9e236846900e12c2603696528f4b082c3d2494b841e1bba46fc8df1dfe146477c41e383c61f223c4c0d70101078e0f1878889c306fc19541e383c60ccc9d741e39296469c5cd8bc70cfa2eb423d91992be227e40f18b8307ba582c40b881321f213840a5818b0312026c08281070fa629541bf968f177d078e5cd867d0c2a0f8c22f91dd03c62952370c3dd23e2582a0f1c6cb0c1a1b8440b81e3219608dc8aa908321c9252e28788dd9e0e146c8124881865e281a3f1c5b120e11f4e2d894348f93143c8134799868e3f9a3c4c50f1f99129e30a845f094e247a200c4010c611b1e146823f132d1aee65c83f907e62f8232ace812b163ada2d4d011205615f47b0458b85863e7c07892328a4f49bc51984e91471112630885a90b150e8e76f8e5f03223aaa19cc61508910c2e1858ec701823432185c0c5017e349a182c7d31e2d0bee1e794ce85f30f4c1e7863284eb0f2c98f41838bf6509208ac11504ea1aec13a8183008601140bd816f17dd09f64aa83791201060e08a82750d76045413a85d90cb2196c32a85d10c9e06040b784ff030609f426884cf21d60be4893427d830205ec08a816f030609d432c86550c9e0cec32d84d1099e0bec7148fdb095a09f47f342fb8bb21744316829d8d1a334208ac115099e09d4a138cb90bbe153c2e88321053a25744aa85eb06f22404b53845f123a216c4a0429d84ea0a74267942709a20bec9d342f9895a3f6ca6782f924fe18c217dc5df0ba2193c17d940307e10bee2ec85d10c5a18c423693b085f3533c866862e809b38a40268630822b09d417c8305022a01140218055119a4e546008c5d032a30ca08ac2f904ea193c26784d12292045489384ad05f638a46598bee822b0be413a9149060a0cdc32c85510aa6193c26884cf022a38a465991ad1d3e3e4c0c390c50745045613a81150a4e1b1a182c337099e09d4a1385df0ba213440bd894b02de3abc14e830b08da4c8c02c826505ea334217cc27505f20c1417c827509a20ce417dc5d90ba20bea17cc2f9224e12b413a817b02de0a74368c04317dd0be613a830b05f20ce65e28cdc85f309d417c81148617133c13a94270cb214040c1829d2ba21444b624305919a337217dc62d0d1a3364668429d899e09d4a1385d90bbe174432784d10a023abc23691ad21f509d613a833b061609d414e804712ba250411b869908f225642a482fb224e1fdca3688c510e21b4444f42fba5ee258a14ec2fb099e1344185827519661a9414e86131f5a449c3fb8a2921d60c141848307219a129425684ab28da490c9d4886b23ee22048498339126a4ebc276936115ba2ea43c48a9886734f64552429d86160c84261829d06722eb44f586650be61f2479f852190022eac81c9153223a2dd219cc4c306160a7419c87c9095f200488f9039250a410a19cc2fb061609d4261829d0d4a27e419c861522a62f0c33d86052bf62d842fd897708be0f8c25584a7a982110a19ccb830672469c2fd88dd1786442c40b90cb265a295219ccb830c1611e460891e9046e1ed40f18a552196249a14ec321175e2f1c29089fb08f213b43328b852462201c3cb849506e6472c5e0837916c617ec22f83e31d5e477213ac275095a0a74606816f05f61344267866f1c522cb214ec275094a1e641858275095621ac1908b81053a41545d689eb175619943f1429d965223944de86650cf61814af642758616449c17d825709a2133c26182750cde17e46068e2911ba05ec0b78339235a0a745938440853b19bc9018321094e0a745ba8b0913b653cc59e44a796562ebc5c28df514ad09d617d8cb304ea0ce602280430022004c0ad933684eb0bec13a84e3178909d617d8c6d05f60c2c19f8673224e0c8419c88d3046e21ac25784a706924edc0f982751962197a31dc0430092110219cc3390c76309c61e930e98db18548c784d1099e0cfc3398e29235a35ca5e2c4d1099e23348d3833f0ce646b474f8bc4984f2eb423c8c119786413c5c14bc58bf64e44a1a862a8c772c6c31d8b2886732cac5d78bc7178a2e144fd822b0be65794918430b86160cec19c4b2d9966) (q (ReplayFast.packedGroup 6 0x16b1386d114b6050411f955505d60a848c58bd319720dcc2ef85d102ca105c0b380050cb2153c693827d10421b5c0f142a194b605a411fc23f083e062c52d82a10da208fc52d90c52c5e32e41b985df0ba2107c20b8141000a193c347967b107e469c0688934883f08fc2e88a5b02fa1b0436880d702820014327868f230e349c112883f205a018ca6e8933119a32fa11fca5b0da205fca1981810bc2196c18e81410ba2193c34786bd0c525adc648823f18fe107c389810514e9107e01f8cb9005e01140248c3118560d4461d8bd519fe107a389c83f01a23f6211fccb9005e328461f917717b631ac6408c77076e08fc01f841e8da3296ca198141000a32e41b9854f0ba215442aa85530da2059c0759555050a0baca0687132516506c360816504fa00948d38073198e31c45f28ca318fa0fd4413471394b605a4368ca5b000a32e41b985df0ba21b44209871303160a848628c5d181a469a389c6d1283e32bc3278a5b28661a3c11285510aaa1c4a368ca5b000a32e41b985d102fe4a2cb3d93a6875312242478c1e83d712dc08e404b99720dcc2e885551e290016b138c2917e6012c00285d102ce059465c83730bbe30a40b4841702825554175918b17a64d4436082f10c9e1a3c2c991d521de03ec65f85511dea13dc27688fa809730a4327868f03d6012c0c78225230e11c46418005068a0cfc1799264868b306461c41eb985211ac69f80048097001461485d10c9e14ac27d84fd02de1a3c8c38629044a47542388bf7297a018c61a804b01f732e42a788f906f224da025c64f0d1e15542a7821f22920ea465440058c9e1a4c61480050282193c3479187044a11c487780630da100163278693185217642f0800505d603ec0c392450a561b4c1a2400597c632e46148517005e17442a885550c9e504c07d81870a5613f434791870c5208948ea847117ee018c6098005186a2fbc02196e3281a012caca8cd4813f035c04f40fb9852035c32c865b0c9e1a3c8c3822500c603ec0f58bee985732f465c4bfb99720dcc6468c9f17b62fec2c18c9c9853193c3498a5b185205a42a24c29998245f452d94330a2e15442aa864f0d1e0894389cc5305d6503496c8c31185630b48bd80050c9e1a3c6218cb9005e15442a986ef0e261eb424d948518520d445f7934f192130a662d8c291e26315a629c64f0d1e43148d14c2d98a630fc0c88c2ca34708948d14a75932a4d9453a51a38bb217445f7934f0c6145f652d8cb906e64a740b2917d05d604140f592d917dd45f6862936317dd45ee63a81ff18fd45de629813319413c5610e92e88753196c84d854f132a29d478a83510751319e65c8ca1091a305a025ccb918ce012a389cc43197200bc3894c31986245da662d149067d1c4eaca871318b5310e65c83b5076e331261cc3372292016402b82f49833196c8a4830918710d161a28c1897c750f4a214713997200bc374959523263314621871317c533062a28caf8302296a60cccb9195e123460c4a5b99720dcc52d4c5d98ba31140c88c32948b1b3430686cb0cfa442c5224c039982300a8bbcc5b025230a2615c03f007a30aa633c2070402319a8b3c3e72c8d459630a8435298218c28acc4b318b12cd630f8b348ac717dc2fd8563283a18ca7f5c3bb1fd53cae593890c83f7175c0dc81fa9d1b3cac74651338d4a0c548d44ec3856e3b0a16cc2d905a935be49a897d07e635ba890c61f0c4a161a873cfc91f8614647de4cbd875a0edc65e4723a9121c8a870d0e7245607640118382a093184c30a8510a02b0eec8be90e0985f08146174ffd899a4c2a7fbc66f266a04543494fcb88ca14f2797c24d1edd377e89184bc83f707ec0f9490d8bae2432425c6151b9218c20fdc84b03f515667e58f2f1f6a27d42ac430f8d4a0c3a6ebcddf1bad0a0614080fa9ebf12fc02490489bb3194425d4dd79bae3d7c0948dd89fe73ff47fb901507723fca886c0e317e13ff61dd83b5077a3ff27f5c3b1076e3faa7fbc3b7077e3fda87dc3bb08aa45ec87050e589a2133c03845a38b4641a2870c3bb099540ee03391a29f57071c2f7824a9b0b08a415ec6830c120af25cfc26905ba3eaa4a3d03b22651f6e899903b1b091b6e3408b9e885f18444a341c3885e47a2028c0510dd21f6c36d81c30b31437e2fb9690870319c42d683808673010c0248338a16729445dc81e915c942963cb8c8ea0f3445c31550758a92182425a4af38d021a14579507389a6426215ec1e904d20b7415e4c4d8d0a3132822c22907ba1a7483986410c8a4114b05507387ba1a748df93790f6a18fc85950718c124b5a833c2590452091a2bac6710ae940ae23584158bf61052807d0732239403606195288edb15243b650098a8e41e22d3c67320110e5e2d38396a0132eac3494fdba0ee56a4b064fab8d0a07a48ac90e099eb205440995f319e90b66a9082d88b030e3c2c0430384d60c0a3a3c7472a693e8e39c86ad0be60afa1cbc3972b59086633893c8837706ec10c4f8f80460e822edc5d50bb618aa7c0c6510d213deeb6596469c5738ac7704f6d86a63da27b3c5f923813d7e6ef8dd71bd93cae101820d1e8d3c6698280b71b1d3c5e3398d252c493be665c8373236903e607c95169ddf08341078f8e9d7708740ec4d7798be3e7c94345759aee15d24f6c9ed1e0d3ab60da94f480f7) (ReplayFast.packedGroup 6 0x300e0028f669803001474042cd800a0b325fdc0051aa92fde0028f16894f00142534789800a1e225f9c0051a49162e002858a88030014200430d800a0c325f7c00528e50a5e002829697d300149814be5800a427a5f1c0051e9d0ace00282b297bf00148af4081800a02023cec0050f39209600288248b2f00142cb4853800a214a21ec00508792f6e002938697af001484e4bd5800a3b725e9c00521852e7e00295c48b0f00142c34af3800a5302558c005299925de0028976952f001462c4a5b800a51b2215c005085503de00280f6854b001415242c1800a0b0214dc005053524de0029498926700149ff490b800a4e9245fc00518a1227e00293aa912300149d94883800a4e7241ec005275109b6002826c906700148e0482f800a40da076c00501d920a600290a29043001485a45e7800a179a32fc0050cbd1ff62f985f113a91e9670190dd0ff91e8e0f48ec48f2b0e3c3b5474f8bf64fda389ccf5210d01762e5805c8887001430a85d70bca110a36bc5d70bba18aa368c11f023a006403280ac8d8f1d2c99d4443a2ca110a35fc1bf1135079608f89708147001435192508003043c34283790a8e0f642f886990cca11dc303838f1c060a843d1879f03ca470c3bf87870d7e1e546ae930122da0ff40519697254a08e42ca812f00011b0630590448d7b59f440446bb969e2b1c5a18a3916d22e7c54246b9ac422d3a32dca6303d22a7232cce7d1df9193e41e8ee08bc3194c34945df800a1a2442940fb876a03ea2ecc3bd08b517467bd84408b83145c68741fbacfe07ea2dfcffd1fed15560488f1884fb049c13e45538cfa2bca17dc52f05f51546328901a81fb19a407e454f8bde1ae21c8c3af0721149e077912e88c310bc485441f805646e21d4c685233d0dce01687a486731184419432d8b8216fa150c68127d50a762938e2684fb080c8f0423f8cd245ca111c139277503ee1fa80c328fe03768ca845a813703a4a57404d81ba0f3c84c404b84561672004d21b255646ac27a88fa800b177c0268cb906e6026c025805500b60024002853b01f6512cb6a833881f70024002809b0a76012c2e8967b009a010c022815f01f5026e04d827c81f723346228c33032e300204dc04b19720dcc945804d008600247c98049000a14c466b8cc918060fcc47a404b800a0024026817509c6178432d854f0ba2193c11186bd02c60c74029804b18d242b46c38c0f114a220c459882904de198c047c32d1561012e111800502f2012c004c27d000a0134a6e8049008a0024299846b013500260028517047e01340248043011e05c4004408f847e32e41b9928b009a011402494dd01f6023c65f423f847e09f602688a1000908fe002804d29ba0124022852d09f6026e61a80fa809b08fc00296df053a09f4026809a853b001411f81470c9e134c0d483f11d9d09f60268a97000a08fc0a3853722c600140ba8179009615542e8854f0cb642b40ef827d0c9e1af453a404b8d1a012c32c423f847e589a13ec65b215a3be465c83731902305c6358bdb191a1b1c64a423f847e32e466e848919a908fe327868f044a01342e886bd000a196c2a7855502ea2a5c63381db213629d2026c005009a051c08a823f0a764fa211fc2a1009a00144648ece844705ec002408f875232e2026c00502e6296a01cd523003203acaa2818a800b023c13e854f0aaa0a7432d800529ea0aaa004ccb906e633346618be91a8a160c603400580120014009952304fa4dcc327829d0d2218a4002800900863e4c0478cb906e6303c446804d113e088c444928b19720dcc2ef85d1082600e411f422384fa193c14e86910c521134666404d801209f4327829d0d2218a400280431f2622342a888ab009213348a28890801309f4327829d0d2218a4047804d0012026e65c83732516174432786bd274d002613e864f053a1a44314808f0ba21af40028cb906e6177c1119403082600249d8813d013605b477b4223809a193c04785d10d7a1402026c27d0c9e0a7434882230c5200141e9808f0ba21af42ec865b0aa2154c28b84cd09aa4db402696551d3e0aac5fd8a9714e90a7613e80050c9e05243468221053a50cc20f80dd2d6e0d5c8888cb906e6153c2a88bd717bd0a762e8827d19720dcc2ef829d280654fa14ec29d04fa023c87846599972153c6548ce317d2277463a434581aa35a214ec29d04fa17441108cb906e6177ca018264853b001404785d10c9e1af434682a10a6a140211fc16d0da1023e65c8373047e0d1432c829d068a00140b381430c9e09f42698e290bc21b042ef808f22ba2fba1a2c27d047e001408a864f068a4a843148691079e11ac9864345847e4f4411f800504fa17642e8864f09aa134c36081870d7618ac34880dd04420d1493246bb800a09f4360823f030e135432784d31c521744b3d85510aa604549b6868d0c523e4cb2a865b055e32e42a88cc501f6337435d88f51212123c1c78c1a8d83134c26a864f117d19660be874e853b08fc2e8967b234e08fc66e427dadc20a74002423f830208fa08ac4cd022908fe3278659047e1b043148690847f56e40b78659000a1b042a8855304fa04549b6823f0da332e46318ccd18ea30946248c99041220bc9bf46c199a21966002841f0a6a0f3c08a930c883f001434682a18bb21744315427d99be001211fd10518f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bc29a86330d1a14a489c46bb86961d8a24fc38f093d1ae62578529224e1e62257c4e3000213ec33284af0d721fdc8e893090d561aec193833114d91aee68d929314961acc01b880114fa3f6c54446ab932a18f668d863c895f000498491d109f6138c35584af0b8f2d7cad989d5150e28ec5b38333045253e491844af8cca13ec2718d1b0b8e12bc35946aba612474433284fb09c6021e624812114961acc4009039262627da000c0010ce62ff402886bb01fe000402886b92c9e13ec27e85430ce61a8c2718a290d261a3c17888530b261d2404384790d562c6456d8e3913cd1aae355815125e61ee48ad82ff136a277c3d28a028e932b8c5ca8b7b0f4a2eda07fc0010ce62ff402880ff0d7714ac893463d8cca312c39986b281ff01442a180010ce61ae4b2786a309f63eb4514869305e6214c07f8b2c810f0cdc1398a970b1a021c241802303b6226c0b4897081ff19cc34793930b261a4c17890630c7a03fa355c8e50faa2c2c51f8af68c7b19cc2718343066e09cc54b858d010e120c01181db113605a40bf924501be089c12b86bb0c7a1aac59c8b3314611aee3558abd1666284a31ecdef0d1e164c08786ab1e3a2ccc5a089c703d20ccc72140ff9a361a641a1833704e62a5c2c680870906008c0ed889b02d205fc922897d044e18f48c180ff14862d1c9788ad281ff0e3c3d28d6d1d7e342456089af0486340a000c00100a21ae4893852b01fe593c27d84fd0e92138c35d8adb15a22bc43ca8a1a8d7711e434e86bb0fb21ecc3d087b70cda1d423dbca8d152a380c55747518e964d2c99d8ba48e932b8c5ca8a9f16f62edc99d87511c051ae62328c288c870cc453045c7a41e0cc4199899682430cc4199899a80030144b2784fb23fa449c514852b0cca000409085c7157a298456283310b5d171e62583310666264a090c00109c6048407f84318862167453c8a7b14161e54541459d84d20cc42e344318d0a1a0c5a64121a41e00060008ac114c62b7c62089ae80031a64271800114fa2d545a3833104d2151c71e868525810006271800101ff169434b8c3f0c65000634c80ff0d060004090847714862e440f483311c7a0d8e407882280032a4444a8a8900022a6a090c6990862292a07fca9d17262ec434284772676023e6ae874880f3023c4f1405180f219cc27e864300a213ec5b68bbb17fa2f3c07f95bd2a665a3459b40ff89fa2bd43da90cb140e41c452f407989fa190c0288ab309fa190c02884fb16da2eec3ec84fd09f62db457a87b50f66470c3a5933b174e157c5e68737140d014632184fb09fa138c35c88cb15c6233c563847907b61f643da87b322021dfc3cb881922162bc42d2886b046e1a5c1c6940b042e474433982f515da29a409085ed06f2167443c926d24b2323c99e83fb06c601e41df81c501fe030c02846b989fa190c33f84fb09c61fbc23c9379185619cc5fe829311c211943be895b0b8a1edc5b492cb0c0a052c35c45c5abf617143028bc912f21672470cb4311c22e2a615cc3908ca1df44ad88ad150a2d945a788b18cda151c1d448ad8cfe57ec61585c5116222b42ce8aaa987311e433f9379168630ac54647ef8c8613ec27e8b590fde2a7c3398bfd176e30e419b92cb02d2317c44d82f105e606fc87785431886442c9468bb298732edc3028b2104de27c48ab915b296d1fbe32184fd0cfe46643368269187211943be895b17662e542a384770fdd30e627e864309f62d645bd92df102e20544f891c30e961cdc99d8bb30abe2e523dbc7b716052b6619989ba956b17c42f58b54945f3f7c7e9848d1c0d1aae3ec8c4b0f6a1ecc19083330efe1e5c07e82be8c8713ec2718a2f15b2312461c86650d56200483b92ef0c8619fc55a9157135d310e2af877d0a2930e657289f325b62c8a56cca2f09f6138c3d78c39188e312a517ca2f20fd2b265af89d5168a28de199885a89732b6451b43c3a31e41f41e1813b0d2e12e42138882946f483c56446bf98921afc271866518851afe2718b5b13e62ed41998c41220e2a8440492cb066e470c0b486bf260128be517852b09f6138c51b834b1bde31143328c43189317cc2f889ca98874bbc8878c42988b42cc7aa4c3fa33a490a564c66508f249d45648b6b16ce27543418333219e4ad40a592cb150d2d7e62583310666269415f8673147d28be2958a2f146f2ff42d282370ce618cc34b919d28ed28be27d84e3146e14542af8479241e30fc61a8a1316be28ba61fd2750ffa2d1451d85cd13a928de1a5852b09fa466427d877d0a0628dc19b8c44946f199423c920f146e30fc56ccad92095311618b92cb25fa05a448694f51135310e33f8ae0949728cc525898d1882283261fcac916d610c45434a379476284c51b8d7b1415125e24b8df698772c0c5a195d314711d1e19b8c5e8e67200488f873321162bda1e1d16f078652ec8cb907c886309a43a3843098732b2495c8b04986b1834b414c3390a61a4a618c879179930b67fd8a96811302242f3464b8646192a11fc1c7047d30ae336826908f20cb4afd45758d4217f42ba4c298a0e150a612c42f11c91bc62a486090de1307e193904c8f871f0c8b645818d02160260dd2b101a2489260cc151212100160029164982f00148ac4c13800a44ca59ac0051669303e00291208e470014391430f800a0c3a603c0051e6d) (ReplayFast.packedGroup 6 0x254443c8972849b183402380430d9a206c3b4835d06b2095c1268321066224341a58349063a4c240a58889112e4ab445242bb90ca21ec43f886d21fe2182090c31b05760b4c2d885b30b56048444d922f22d2069c02280150092377c25e821f281e1974481489b89f6048438d82d30b6216cc23585450a7a45a489b851482430c6c16985b3024202747b941218e3613e418d82d30b6616c426a91db099a130c15d859308d61d3c89b8ef50a2a226c49788c31236048448c489b809218623f1c04512e11c6e309966106360b4c2d988d285770aec18dc2d30b5613ec5ff42bb85a613e48c782bb06360114009804709f648bc346868705ae09e4138879d067e580a18dc2bb05a616cc235809d09f63f4215dc2d30b6216cc15d9168809f013c68f848d20150aee27d82d300ae0c6cb3080d308d61f8c15d431b81a6445c169c46b0e36176c27d902b11c211ac2ed84fb20561c6c467831b02ee03542fd862b0bba44ac47b865304ca057caf396e705a50c6e467871b08d6176c27d902b0bf618ac89584f911ce05dc2ee889b02be14c41a5831b14ea3eba47cc0d527bd239e38d846b0bb613ec81580d511ce19cc47bc68f20e61a42473c71b08d6176c27d902b11c30164469c0d504c9233e23584fb0a8a13342a0967122561452465ce1119de384c2c18d6291371a5c87e8544912b045434a48638d160b02419cbf304e22faa411cd9b056e35d2407c90b21a91ec696183dd0f621cd23dbc0010a7d1e9e21694ba8f3f1e7c6a580d923211e7e85b85331ee218aa3bdcfd517dd1d7e022915084a309446fd46c9865e541c36488728847108c3c395148e27050c109918c83af075c19542fda0ee054417e903e865b0cb43894751a3d21dec65d47499bf20c6a19ec8c7067a5ac43a488bd0642415453e47498c9600ca19ec33d00651686b588a6a867b19bc19e8afd09fa1e9a19ec1a5181a138c95142bd89c6239a127c14b1a5d00ce019854f169e07443af8af904d6153c5a7866f03a213f4931833d139100ce2a78b4f00660742122c1d10e92153c5a78b4707ba1d4457c89c9049e2afc34e8a311e1e183c11493f514f60af41978245169a16845a5475183a2153c5a787510ebf596453d475183a22d1c0a893410eba44048fe95711671153e2a78b5103a223e48fe8a29167228c45a38b4b0a8e17ac2e689c88e9347f459c454f968e30d4518447da39637dc8e883692aa10cf62a78b4a83a32d2419e8b51034a28c40e88b4f226a27220e8c47d067a2d440e893f515f107460e8874888fb2d2423e8b4f034a29ec33389c9223628c223ec47d09c6303219ec33d146111f653d847d118e2be223ec32304d64d245a3433d88fa0cf45a7447d9692069447c8a290ea22d2a19ec42f1f5a2d341278abf06864fd453d89c91e1e3612127c7f715f2074617b81d11e1e28c411688bd08fa2d44127945f067a29ea23ec8bd0642303423e8d1d169205bc0d293c7168d074657c8a31169e0c9c3af81d1169617ac787873910c620345a8876908fa0d6c0d28b4883a32d3c57c8a310f3e2d440e889c8849f18343ad915b2196206c885824f180a2d323cfc8f914511d7e57c8327146208b447c8abf21ae456c40d875f169644545148b508ebf2afc518950315f1022694a808901651d46331911b139111f651891fd1672029c15a88f7168e095457c9323068248e46dc425587ba183c0539321045a05446fa908d0eb61d7482d80c521961e1c38b847d04aa58e495e819f04020ebc0928bf08e932afc33f89c90e922d3c88992c48e930c943af8605085e2d32356c18b031250ec96c89348c3f08ac13583291a2d168630885a12cd1175633e88e68973069474b44af8be61ab2222c4451b9e122c6e54445aa7a064c75a848b1d6d0b661e985db2d910abe30a844484ff1a1c8f3412188ee4afc250879f0b86490207fc0870b4a03fc0f993f70bae09fc13c81210d2e4d74973412181fe09fc3fb80870b4a07cc9fb86330c22241c0f793f310d6520c28b8529099a134c26a8d35068a37241d0802102320abc16c812106620ccc4cc934513490b666d58d3b1f763ed407dc07501f50abe0b7933684ff021c2d280ff120e09fc34b935d132a1a9c19f8fb084ff021c2d280ff03e618cc9fb86112206241c0f793f310d61a9c29484cd09a6135469a83451b9209fc1d0802102123e7c0c241f38a6a11c42378e8f0d2d03fe043823710d6169407f85290a6a13349fb863311a65a840f98dc91f1d09fe8c78181067e09c4175890717e60abc30f86251e423ab42f34087897212bc294912709aa134c2668535231e13ec3a887b704f209fc16c8749010d0b6630a87a51066033c2ea80ab245a5a6a043c4c3010d09fe13c827f02de3b0410a960884ff09e48c7827f063e0b642eb85dd17de1a1c3154087810e1fbc7e6812106620ccc15f9259132d1fbe3398bef18d9021e68d84e306420cdc33286b3100240e45228d1b1592021a3dbd127231e1a9c1a48795132a0cfc7e647a58c2a48fa3cac67317de4eda3a8c6330d1a44e23a4d1cb0d734a446fb44b9895e14a426a84d3099a14d435c84fb09721d2235fca3b150e2d9ca8389d4897312e430a923f019e49fc05585db003a4db4b4d44b9a24e0d2c95b875102de0c5c25c832b21be3e6c89444b98d3212e435f4751a24e43341a587648e93)) (q (ReplayFast.packedGroup 6 0x7cc2a2805105de18cc11080ff2312138c04385c503d619cc330855f0936048428b82bb1fe60c3c69a8e8f016a03549fd963d13660e541bc839916f62a7c4f88a4f038e029c6ca439986f217b42a387d910f2496493687b50f66082c3bf84b50f2e08e4647884d2a990e565c38bb3057e29642fa86c0861f3fcc24d851707320f54149838d061e2ecc25d8bc8861f0de418783c30fb20e543da803f0b0a25e21e1d10b176d0c3e40b8813238643e43ec830f153d0aee15d838a872b0f6c23c87d9237a1ed43d991010efe1e5c40c8499025e132c3d683950bda21e493683fb07fa030c2b84395a2162f2215dc0692a7d07ce0f981eb099a089c39d8651285a1a5cb27846f08e214ac15d8e8f09ee2f6215dc4cd044e1a5c39d8651285a11bc2388e8f010e17140f586732312157c15d8bb315c62dec54f92df102e470c187c73713e10aee26682270d2e1cec328942d08de11c4747808703d619cc8c4855f05760c3c57642bb83e611c42e28227024213342af91890d2e1cec328867303d6021c22595cd0a5650b42378e8f05750c3e27588ac85774fec18782bb072a4be2187c30f13bd0e5609d90c5022e493c8f5430f95522a3215dc3db0c16108491a878283e71334113873b0ca250b429f854303e61eda043c5c503d61334113873b0ca250b48c4855f2c9e021c15d84710a8a03fc5dd8bcd171a281c52f85470bda1732043c1eb099a089c39d8651285a19cc8c4855f2c9e11bc1cc8545010e2eec5598bcd236249b215dc5c503d61334113873b0ca250b434b86732312157cb278e8f0002151422582bb17762f345c684eb0ea10aee27b8b5f16fa2ed45508cbb0efe2024198910683d7089c39d86732312157cb27812103d62d9c5b68a87057617ac2e28b4516b60cc442d41eb899a089c39d8651285a19cc33086530d2e46242af964f0242463c1ca85c5078618cc8ba846f08e23a3c3db81eb069602c46ac41eb8276165c0f5924f089231bc18743c3872a171426682270e761944a168697231204848c78221078604ec2cb82cb21de08dc2a284e3010e2d645b48b4308f2413a1e1c395044e1cec32884cd097a0e342e2942d0d2e462409083c30a8a138c07f8426878708841e1442796b22d0c3b58a38878711c41324395899a089c126c69721fa0932187c30f22822d645b48a85160611e433d860524bd0c3e8b8830f16ae2ad479f430f89da1ccc357424d899a089c34b81450c6645d4237846508e214cc691875f046e093215dc4cd044e1a5c0a2964f0242245c15d82370732085c3f690ef0c650aee11391892c9e04845b6873b0ce62a1c48b83310abe2d9c2f584cd0d2e0aec3f6846f0bb62d6c42d8b450a060e54b4d42bb844e133434b863322ea11bc23284710a66093674783c2844f089c09082bb049a1f7c5ac424d8b6609342d89169044e048415d855f16aa19a4b278b5b0b4a2d5c2668ab501fe21142d391cf14f90aee3ef85b3049a16c48b4830f044e1694266812108f2177c15d8b690cf6109c2a284e326f1109e11381210b4a112c21342bb861e16cc12685b122d20aea2efc30f0b6609342d891690b8a089c0908b43057703fc15d45c588ca256a15dc5b3049a16c48b482270b4a157c2668121057621142a285a70896109c53c8b4316822cfc33683310fad109e1ee965b16d219ec36780a714710c3e113824d0b6216cc2af964f099a04845b387df16da17ac8b480ff057621145a285a710b60cc454342278fbe16cc12685b122d2593c18785a5010e089c14985930abe30c421384bb8cf61712213c87917910c3e2d9824d0b6245a4b2784cd02420aec25d88450a8a0c3c31485b30b621f2c8588de4861f16c42d3833f0c3a188c31485b10b6601c42d2918f0102109c441830f060e061c8588762884f169c213865d0bbe43140898187253e1d8a32ecddf1ea657ac73c81868977133415d85b10b6616946de853f215641f215dc46529fd089e2d8824d0b6645a425d8503049a16942c9855f2c9e13341138545010e13f45dd8b7b17662edc8b6867b0f8a40e4b0542278976140c15d824d0b6216942c9855f2c9e1334090918f089611c42958c0d2332197444b8ddf071a0dac44182270f0a2ee45dd8bb516fa181c2f890088f0b1e145bb87c316f11e161ec860b08421e148b090e32d661fcc5d84897871657acafa465d849a16cc8778137097614ac15d81210abe16c41c584cd2be912ee12685b10b66133425d8dd922d2150c3db811321dd12ee2d8824d0b6613348c78693097611fc8b4824d0b66169426685430f6e119487794bb1d2912ee266865f097604ec1628bd28577593c2718c0d0b4a164c2af84f717762ecc15d8bb6849b16c42d985a50b26157cb2784cd0242463c0228043002e004402a80570ebe140c1f682d3049a14cc2958883181a089c18d865d09ee24d46da831524c9197634d88f51212241447d84ed23d2182c2a485eb1a290936090855f0b2613343af964f05a6011402484bd08ea140c2d2824d0a8a138c32e88f51212413c47d465d899a09342a284e30242593c2af859305a6011402484bd08ea16941ae91ff0f6a44048e18819221645b44b4435d928a252415dd69322150936090964f0abe164c266875f05a6011402484bd0cba377c16d8503034214b4606831b049a0aea18dc96f129e21e448742d3922e) (ReplayFast.packedGroup 6 0x3e0c1628dfd1efe3a8c2138f79097605c46958077012a1be43d58f1289770fdc223442781220b8c7c381f91f0614f41628dfd09123dd4751806b084d111e0b88d2a884f51240cb8da0879b05746fe42e382c605746fe82c59f0e122c14bcf8303f314c47c4412b8a5a3e22048c5331f1101ae7c18c9300d6392c96c90c517e612cc7c4406b80063b240ae8ea3027e3e1c24d810b0252039c80e8f891ede1414281806b252a58049be8f7f003201cc695810926a60fdc9228095068e1be415a870e80d714cc007cec900070b8c6958091034201ac4a192271c963e24a708f7f02620214213803d1ede04ac00180eb02d2059c7c383f7001e07f40a080eb2736042478f867303fe3d1c1638cd3247207e48a785091be2028a007c1e72736002a001c1a100d6250c9138f8929c218cc6fe806b1c9604ac7c481a1244e250c0428427058a53847bf8131007a000c3778709115202441128447052e003a001c06b1c96069417180910342489c7c4894329c23dfc0988085084e3dbc09581fd052e3e1c0b784bb1f1637f40718d2b099a040c384855f07de0fd428c8f751e3e002c1e6838b0aae000a2afc76f08b514661f783f526ce3dd225dc20b040a12ec78f44cd9ed637f41478f1f088e3e2c10284bb9e8e126616393be888f3dac6fe828f1e3e0a143468d292cf10a5e0358dfd05c602440d08f8912863dbc64984e3031e38b42458f830f8e1a34345829685c701ac0d0943b244d02460d0806b12863794048816b1a5502460358e4b1f1206849138943058a12646f28f6f0612059c6fe816f1f0e3d94a708f7f02620214213803d025602441fb82e3088e1bbc7c187091c6e22a430092ae85c70b8c91c82a728e112667b281a100d6250c91382c51c963e24a708f7f026202142138043007a04ac7668f8702d205bc6fe8d771ed63d0c384938d0dde3c7ca048e8c858b00ac0148dfd02ca34aa098c3bb075e0ed47c18f791eea03ce21c84ab242901ae7c481a502623e0c035849b096612dc7bc84991bfa00ac16283b1008204ac0799494858b031c05f80b91efe34aca148da081e704c40798f651d1a08447788f8b0ace1a4a079c06b096603cc649924d0ef20b147a3820518023e2a24ccc9308fb4b64224cbf3218901ae0358f7f29ee04c47c1946f01e6046409d8dfd1b42064c7518447834237940b780f589163e1a035cf6f02623e0c1dd80c701e6046409d8f6528de37f4015806500d6047c09581a105a23d1c746803f0dde1c2407a8da103263a8c9b780c71bfa00ac37686f9034234aca5293551f0d03d66fe812b0156006c0428ea326fe55e478f828503b103ce0988f83025600640788ea3032636847b7842701e610d47bf851f01ea4d6c07480211926242cb3c8671290e1a5a07acf83083603a40108c930936242cb3c90fb0ce230da079c0f11d46064c6d080e901ea03cc00c80210262324c05680692cf210c66fb8386826304ac649813d02623e247b78f6528ce1c9c42e94551d46007c00c80f301d20b445f981931bfa3a346d080b30056324c21a84391efe3de43ba870926fe3c7c6fb81de884f02d406380ad086a3dfa098cf6f26b612b47c4412b992604cc098812502563e0c7b28e4b1bfa4b64074946f058a1934254865e884313ac27b8bb2878702042fb94ee875336947d0841d1f390e567d08d331b4a160c7ce43638a324092187cd371c310aee0d08d7d0a3e577a150cfeb1ae60ed4126cc271ce909160d08e4e811f17cc51b407989ee441a01bc121006e01e404781f3048a2d7c543424583e604848fe87f70499023e03c803700a2048412291fd011e0a846258a790b5e2a02150c4ed241e29e450586430ed6434c218424d89da1aaa122d20f150d07ce2fb832b0ce204848c7899f08fa364493e4079806e01e490781f2844f1f643d9879724da0a3c64741f3811e47f4276866500a204842a783310c7a1fdc0f9885b157a1a142ce41f38b6e17ac1d48ac483d724d4184952c811f449c30991d10a5e437a03cc037024201e4198808f0efa2d143fe885a811f13b42e34079806e0cc462540378cca014409081eb23fa023c0f9803715222c4c1358078806f00dc5368a8914fa0c9c2f8910710023f6c50640378662089c883880910021e1c83b803711b62c1c5118a2907b2183c0538b1d084a2e241c6838f0b2652c201bc5f1006e4f044c6422791f62bec5198a29156a00da0f9c4f7088e23ec57d8a2916aa28cc3aa89ca811f1a6402881210fee07cc27b84470a9e23ec560847714521a1499d808f16a907ce3fb91fd0cca014409081f310d615cc1c6822708ee09145068a8914c629f41ec860f014e1a1408784250b92128a122cab506621acc40488070f0e1d2c99d8ac1142e4cec56583d90c1e4bb2113c24515222dbc5218b9106620f6430780a70d7a38f20f9c66503e609145c98a9114862b4c2f883310d0607a41b186b283e711dc0f98a0d0cb62a2454e8a630c1e0e3c08782a083e70cc40f986c7100e441c71e88fb14522d520f9cac115962b8450b910707b20e3c30380a70d7907ae332869900a204848c78b972102595c5ad8aa10be20cc43598809100e470c3cb81eb1772555c133847d176a0de45fa930083d72d6c4a88aa10c22440c5da8c4113e501462668227049a0142043d0fd0c65014626682270d2e1cec328942d2c9e))) (q (q (ReplayFast.packedGroup 6 0x11403d8dad0132014c2238d6480a70264048807b1b5a01144b88d5902de0c246e88053012d02660738da700aa425403d8dad02e635940bd8dd10132374a048c07b1b5a02440b9817b1aca37446e988a1013314c404bc48b1b99024602282f700ae015402c805b162101ee04c832701320ccc04b80911b1e01ec0bc8dd102e235940af805700aa01644169245091e09946e08ddd121902660488d8f00f605c46b2809702f219dc6e8815f00ae015402c848f1b82377404c88eb248a09944864099864a02446c7807b012e05e433b884e812f02446c7807b02e235940238d9b008a35d400a8059012e153417140978122363c03d81711aca0c840738da700ae015400a805900b63aec6b48d97240e0a3c19988b280f70264b178ce90122363c04c81751ba2025c6e083f902ba360403d80e71b4e011c6cd82850546209c6cb40978122363c04c815d1b0201ec67480e71b4e011c6cd801700b6044414282a31b2e0e0c12183ef012d0446b17809999d20c840248dc3008e366c0228d75002a359404c8d970222049c6c381dd211237542be858f11560cc44bd4127802e016c1c38d65008a35d414288a90e121e3c0238d9b0132365c0248dc30aae15a46ea82050afa0ecc2cc4111808a35d40238d9b19d202646cb801500b2472c0ed409984861532048c01500b202641718099008a35d409280491b86011c6cd805700b200b40ff81111b82049cb178d6501221c246ee87751b8d049e0238d9b013201146ba8ce9048615341e64111808e366c0ff802d008a35d409280491b860b3c1d6811119d24c1412181e70dd215341fc91931aca3744a1c81691b0104460888d65013258ba088c0471b3607fc01680451aea04940248dc300ae015402c805b01221c246b48775024e371a04cc05700aa016402d80991aca04449828ddb1bba04c46b44127880e049a098c4071b82049e2478dd082230a140228d75013235944548709005604940738da70092370c0238d9b002e30bc6ea81111b2e4e140988dc082230a140228d750132359445487090e4200ac09280491b86011c6cd805700b20b3c0ff81ad21ea07343ba86ef19d2155c6e383ad287e370204cc285008a35d409280e71b4e01246e180471b36005c02d82a31b2e049c0888ce9048643d4667871f075a1be46e0948d0131044602281a10221049e0d08045260a04460b2897081cf011c0228d75104609f421380e7058a3592073c17d19d200a40248dc3002e04446c7855501ce0ecc1d68dd51b824e14195948681cf09f402380451b3635d409382b301ce0d3c6c081671b590446674827d008e01144118d9b040635d40938057059e05cc0ae8dad1b02039c6e981110e160d3400191630a6614c46e38dcd07764e7a0bec17102fa11446c74453869a000a228c34f1b59111e0b3897084fb09f4213c285002a0164b178d65051a0b8e0ec8d9684fb0b8c21380451aea011c6cd82e3088e1d4c13e44478092370c6e383af008e0114411881f1aea374c24e8dcd1b36080c09382cf0eea1bbc6c78531118a114422988c30e522302213cdc70092370c022804705b635d46e9849d1b9a366c101812704fa0b5c3a98271103a1dd46c7853111410f36b178d6485c701246e180451aea12746e6805b00ae126c92a8dd2858b1c348f242b384060adc5f84131891a1a346e64091851e22a2035c6152831003e2ed969a8007024400780031d9204c4035901d052f033409f81aa8263000c764806b01224074098943b1a5504c66fe80031d9201ac048901d019a003c098817b272a0acc7c341319bfa003c0018ec900d6024480e8e4b10b23d947b58f430e061c24385813123ca126c0018ec900d6392c0488ea31f124074066800f28f206ac7c1806d28b641ac7bc4131801e000c764806b0122407472588591eca3e2415a82b71e8e53dc9df8f7f26a63c7c098938c81233e2414b8f8700063b24007815d1bfa02446d094790565024614b8f8700063b240358e4b02ba37f40af8d2b058a3dfc2478f7502c23dac0918091001e324ca528f6f09161be47c18707272a1f1c0819441050a3d94431903a858b000c764815d1bfa0a5c7c396df0567122c7c140918006024476442978006195a0fcc0d3272904aea298be528c103d6a3792d9218a12a45f9409180d6392c07380e3079a3a8a035c06b1bfa00ac09c800f192648a41678da11ede5b3ca5193bb016a034c1598f7f1a563d9409680f51d46058c8c58f8705a2529474686f9012238847c188911f1503d609c800f24523dbcb67806927763dfc0358dfd1926528c1598f65025a36840698d2b00ea02d401580e51f12515407a86f9294a3c34a3f8f3b1f0e0fbc7ba817b1ed6002ca2093670ad61c147c587231ab503d60358dfd19263dbc00794a305663d9409696cf02724eec7bf80b524520b3c01587071c4207e49bf95791f163dac78f828502f638dc2b4945880d701ac7b28c9301d23dbc9f892d902e22f940ba82d11a563e0c7c38f471d1a04d401f80f4812302dc014809081eb00a409c800f2d9e4eec05a80cd1efe3684048cd93294901ae64980e90272042433988531f11003e00782970122392c07a8dfd098604ac035946e81eb03d4095c00302563b220fccc932af231ec1478f6517be3c7a048c00f025602441628dfd03f24d4c22341f98a2e02441718f8703f2) (ReplayFast.packedGroup 6 0x52c004801700a64d1448d405380a603ec1ee83d908d623ea029c00923de204c87c80fb08964ff41e6886c802f253c6b889288027005407d853309c6015c02a805900b6499400982fd00a2005c498893d09de153a00bc0fb0a6614bc00b805b07060124021804500a649840ca8e7f091239b218dc93109da24f217ec46b01f5004e02b805500260cecb2c95db1879011e606816f1179005600a80fb00ae0154a4b80150296011c02280430739011e00486c501f6011c295845105fa25044ac867b259213744ae83db09fe240217ec0090d8a03ec2958511008e1144225905f034a18142929137129249ac484401585fa058c81340118cfa4f6a004c009002a0c6c07d846b08ca004c008801707da056c893852b01f611ac351805500263eb48938c13061214cc29786230f961a5c5c0829a86bb14cc223431b81f6010c022912700fb14cc4b8401580121f7c07d8009063614ac4c3807d06ba005448b435d81f611ac004431b80fa0bf60218045256101f600480fb0a7614cc3af893f0092011403e82c1ad86404203ec00901f614cc29d9024802b010c02283df12a1002607d80550086016c02980150012138c03e847309fe100c160891b014e21b2160d1cb0582112c021805305fa248449484090bd61efc904929885fb112c37342c192ba24744a085bd12a901f600480fb00ae004c00b90eb08be140490284830bf2584c351866f26164ce47d682c1281d002617e90eb00fa03ec225845f181a010c0298045121e257449e894f00124884742911f032a450a17ec07d0086014c6068929014e21ea03ec07d0086014c17e891d014e21c217ec07d0d4e03ec46680490086186c30b8959008e004c0088045114e409c36a84290c46254c609815a80fb13cc17e401592c6254400a898709d20bf400a807d01f60c6c2808403084d0c6e2d5807d92c6254400a898709d225cc94b8801223e46ec48b82e9226e24ba00ac95112c603ec22580550092011c00b805b09ca005427f8473122e0e0c1ed85f92c2611044b989fd06f249dc03e8f591fe224fc2be910912fd005600a80590cee498c42b81d9117625cc0e38f4085fb010c07d8057008a4eec1ce42d39fba10747eb41e989de30620e1c22920e903ee1ae82d303d20bf407d89290bf2584c81e8441111a164c49088c711ae281441a40fb86ba0b4c0f482fd0c26437c30b805700aa012400b805900b6070c09080510fbe0e146b4893d121e25ec1c780fb200d070e1ae82d303d20bf43098057038617ec25d863083870d7416981e905fa184c86f81c3121e241441885f92c26231c337888913fe23520e1c05700aa016c02c8d69002e0e1400a81db0a160d7416981e905fa185c02480131a8a138c07d90071e7a3fe41bc8ccb12de25a42fc96130afe042445291811c2a0a1c0e140fb8086014c024841d089a351c07d8ff085fb01244c3892f0bf21104435924b118e30343ef897312fe245c47984e312c617b430388570d3e08ac226900883d30b4c1ae804300a607a449780a710fd07a616981e90c26437c021805300ae015405388750636198c0d5812100a22184433921110d907a6024886b1246015c02a80470086011417e88d70fee219446181e9277239140d5810f00a2246217ec61321be2484193873910020bf448d450b8086014c02480471eb610747ae44bba2c60c6e02180491de6014c0228d7d032a107473942d386ba010c02485d10b2644dc2d582d3226e010c024831b0d4e1854823863b00ae0114283800922c614041ce431b808601242e88593226e16ac266831a8883584c00a801724c619d427f951886bb0124023804310d60d74220861920223d842aa89230afa205c2d491c30b56248428589290086012422084ba8a17492c8b688f486bb0d7436281210a99102648d90c712510d76024886b008610242e885930b56133418d835d12124bdc47d435da41e0d72266c043008a22f4606816f02f625c2204c04910d61b140228555102643e420484cd0a3217e445e866f181a584c44984e30a16045425e868f08ea164c2b488f523d223ea2b4d1ff06b9133620487df12520144204804910d61f7c802890f0c161332204c6c50812157e028851488131b1435384088aab442c88e89228a9b44dc28844098a02102228cc987009221ac4bd867b12ba146489b89292d2a253a28cc04910d625ec302867b121e1336afd894e89770124435892325ee246a13bc2771eed114628891090a1d111e02187e288870b24485924c884f17fc8344423831658ec0c742779b3e10747be41d3a4421a741ed82292c59006e00d82771756074a1fac66d2b550bd60a282f4879b182c0538422875b45c45424369adaa3f82196c2c10d250c6693d93930d1d0b8e35084ff23ba2ac422f885f1812110a162c33b2c990ace2748151211e0bf4400880484fb0fd480642439dd636fc0ca8e6a83ff3b6c6d88e5a83ab19cc9228d8d066e0ab435287ef05d60cdc99586a517e603bc98382ad0ce609e492290f70bae08c45f781d505ae0da42d1821283bb0c641a341cd831206340bec0d3035504c633684790cfe09a4196412792164a9a088d3090685039e45e85f90b5647442b691f5022a0bbc26b40998ce61a8c7d6912706860bac1388907261216c4448882105ae1c4c26b409785ba1b22048c5f1268d01ee07892a680a7)) (q (ReplayFast.packedGroup 6 0x53c0a685eb13c20cd496781c717da302c404880710020ddc1ba82330e82447c26c85cb1f5646ccb4c8095041e1be43768007020207020d8c1df039206c48f441dfa49606ba0e4c4e309da13946068bc682ab055402392f303631ed41199101101608e40d88e3d140e541c52f41b1866222020aac1af0a223adc27f92f30f6a432c2ab815506425ba49d181df1d3606c41988a8f134a4cb450841b1a3622aca0aac5111d6e4bcc880880b1d4e38f40bd84b9178d054e502875504560c8c13584790a8e1a7412f826103921bdc439837706ea1d0c39f824b046641dc37981011f56466c180815507c2054c37c87250362001a0e4c26104be17bc17293c104961d6c1bb94b2836307b40d841af87f606bc33581c907fa245448889d5160a17bc0e3826b065208ac1dc829123665a64107824b02024f8414a4291865209ac0e385ef0b2619ac39682330ee21d044048561052a0a4424782db259e47d45b6424b84560ca40e385ef0dda1be426f9509049507b62bd81ec89bf0f8404a415584560ca413581c70bde19ac468917f02aa02521dcc479077e0ee42ca85a316d613b42178b6c87c30ca403b83e109bd0ff60d78a7303922714ab681ae839307241fe40fd838e13ac39b8c890f9a052c3c0879b01f90ff61fe88c716d90ff64ea81af0aae13b4967880904661afa0e4c3fb035e171c42888550392231c50341c989d60de42f683db0cd60cc435980911012201c8e1877f0f2e4c041fe94cb0392071403b83bd018646ba2e3ca73035d0fee43c81af147625344ea41af835e2a1a0e4c47909d60de4647812f092906be2f684eb06f20f6c45a88b90a8e1f6443c925924da1ed43d991010b26082c1df877f0f2e202c1fd933d191e112c061812f0dd21c740d784b50c06072411cd69f156507262fc862a835f06bc11c81c88b8b236439b44df88f208ac13588d106021d6c3ae91c32202414424784de8b6f09a436445afa24e169c82e42278b5e47f411345af8b5e2c0c09082279652089c59045af839e2c3c18d8b2f0a8e17b459085cd1385089e34e831b165e089c58783dd039e0ba43da968f1385089e87586130b5e2c0cb4082268b5f43ac58c831b165e48843d987972061169e29685a68b53580c07b8188888f137403684468b4f14a4000454d8bf2300c2a6863089f313a435441cf839e28b42d4968b0b5e13e451281a51a3a169a27cc4f9143a073c51680511442344c51145af8b52287c0e78a2d223a204c36f8a2b0cca4a3c4c545a9839e0d247f381cf0b522884511850f039e28b43d78a2b09f228746898605184916a60e78a2d0b52140c5118a250f5e339c515924b143916a685081cf839e287c875831b144e073c50f8a2323fa2894510861b098a496450e85fb044f117c48f96710e9e0ce488b41cf9446073c512831b0e36289c50e87d9147e094c27591010ce628ac4058a09044e441a0e7ca2305d24404405851708363eb4893831b144e1fd450e850d039e21ac11b85a5095642a434b41cf8a2e026450481cf249628aa2d3c3491dc5168e33495690929167619e8b62858f0b1c4ba4599aa96062a2cbc3dd1d39162e07680f7030916160c5818d027e4eea2bfcb09277515ce6ec842d115d15ae3398bee8ad3143c28884b72c8d0e8629783a10c66008c85e45558d6e297488088130eae4c5432492c684a30f64053860f045a1a7c12c85f5265a094439a86470fc1153e48684bf22e91536068882e803714b407f40098012006a0eac00903a9147e004879e8a3300243db450b801230b2000c009000103fe00480fe809b002402644dd8012169a266c0091e5512fe00490e889770024793447380124392228c0091c2d1136004962a888f0024596444180122eaa0f1c00903c510de0048b26884f00242c5440980121f4a1f8c009250d0f7e0048e9e879b00248b443c78012440a1cfc00911910e1600483f086af00241ab437f801220fa1aec0090fd50c6e0048a28861f002433c42fd80123632160c00921e50aee004837e8563002487742a78012429a150c00921310936004843681f70024842407d80120ac2038c00920c1016e0048ffa80b300247f7405780123a3a02ac0091ead012600487ec808b002479a402580120092021c00900e1005e00483370561004e19b800904e619cc14285fb07de184c35180170026126cb279127182e2f5c830882915e620848ce916314522cb434783c710fa02d404e87d302d2375c02180451dfe0934150845b1c321e3438382a7115233e2022cfeb202a132c6b087a9091a1c144548e648087011402188a90e121bec6a7848d0576363ca508d068087010c73f4045861e37ca021ce410a3e39ea00bc6130bf659843168631123e0f44236800904e619cc35191270b4e0056410850c802709cc30993250ce617ec0909127001a4acc15486a3224e08dc286888b23ce129a004c0550026002407d8043008a13340248015002e14e418d89528093004c00480fb0086011403e804301f6004c0048049008a12fc29d933680ab004c00480fb0086011403e80090086011499b801301f614ec024804500a70b0481240178086011499b4015802600241ae80fa802703ec02b93bb088e00260238015119a00542718c0d0026005407d8043008a002402980171279014e27680fb008601144988017873e1d7a004c0fb08ca) (q (ReplayFast.packedGroup 6 0x6bc21181b38ce60d5c6f241af8082395c76b81ad82ca04ca09bced70082395c09ac16902670644754400988e657a4260879d08fe002402d40ef926e4e6a02fc0c700be3ef2074d215210641042a5940b28d1039608d9309218902e63458bdb101d017e05f80b900be34f46d6845d26c501be1e791d880bf02fc05c8d3d26fa36b2020cfcd00be03a47c881331d5201bc29884ad26ea1c9c702812d23da3ee402094651f7a039404a81f91a7903967c88203041a08441048f511ed63f3c0778f30812b107c8e68fb680df017c03780e51a7a030c04a8fbc81cb017c0bc81711c0a040c7e140958a66088a037cfc300be01bc69e817100be05e47e4848b1c0901be0748fc300de3ee425b81b328de00a47c88fc3026a57bc072944901c2520c6d686e907de535a037c1331d5201dc01480e91f223f0c09a805f027251546568041076204dc67686ef0dd61be438487bb012a0fbc23e8e052bde4dfcabc8f31050a4d9c03794091f9e155c7a8857d0b3504de0748f9104260384af7413380be519c0ae8fc31c0a042e0b1810389163f22074c05f195a214c3298fb117c64d6c164953b294614140ee40a58596085c9f2877880bf03a4081805f1f223b5c052810b23be3f0c28d8fc9035a04cc074811728de0614a148407059e0d4c1488f6a80bf029408591df0a2e03a465691190fa214342878de505a210cc02f8627084d042ea33810b26ea50ec0c2410ba8ce5442052c0e90206042c7dc80e9026e0294a24946f2bdd02960858fb9026e3f0c0d98ed701d2045c167946f014904de0858fb928ce3aa41e280e91dae064c39381af1b59042e76b810b28ce3aa409b8f9103261c9c6d6801918c20d4c001413781d2040a085c0e928de3f0c1d88ed7008203a408b80a502074d6c7d840a59c0a00ac76b8fc30266122caf78fc901c21bb4052878d07de100c22d8fbc81c33e44104810a814b3f0c70295ef1f2200ac76b81330dde1d4c38480e1014a4d9c34b40e182060b9c07082b5023d03a676b8117095a12dc7e18fb901d2381409b8f91050234f414a835309163dac7e482b71b7657ba085c10b1e610ade65683ef2bde100c2058fbd0b0610f46d642959f860ec40208ed70266477c28d8fc91bca0a4420195ee85233e44702802b0c523f3c10886eb0f7657bcae685570b3d0a0609b80e9095a38147e1848b1f9257bc2068dba826f0a046568853026e03a470284ad1f8612dc7dc83b100823b5c099849b022e122c7e495ef081a19cc26587ad0d1219c47e7806f0ae23cc2140c13701d212b48ef8fb1295a5244af7413781d20614a9d8fb0822f031c05f80b91f7a34f4a148dac81d304dc07484b3195a112408b4213826e03a46568203042208247a88fcf1e62159c41241b3877606cc9c18fbc835b0edc1df83b103663edc7e78fb91f9a100c1e087a70c52164200fd4d12126084c00f82c72a45063615a82b7277e3d42085cf91040608447a88f291f9d039602082cf28923ee201fd4f71b5900b61e5803f01ca00b201fc03f0a5e3ef41de868d1f9d00fe0a484d709561a347dc83b31f9d00b672b8e05031a042c2558fb90936052401681bf07961a347e7868b0416527c011835f050202d40d68d2305423b5c01f8f508503048c01e86dd221a1dcc15a83930aee15f4a068f50831b395c0858e0507963f240c6824b1dae06b408584ab1f72126c091803d05b600b40df83cb195632b46538bd50d161a341338fcf293e082c1af86dd221a12142488773072615e42be94ec84973f24091803d037e14c4024800302be41741038d3d001603040f384f709e227e20c6cfc909563ee40a483cb031214c4346905d1f9e469c0c6809d1a463d442c7937a81cb06fc1e58cad027a519c25684d701ca14a40c480e9218a4b64415897482170f2c0728ed7195a042c125814303223aa4075882b021219cc3488de504c349fc993424b9c0a0f2c0728ed7024a00f40df81ad195a072c3468fcf0aa21a2c2b8949f0cbe1c240c888a91f623aa414288630626388a0e5ce05037e3e44052938d1e9106b606380bf01723ef469e8dad080a0bea072c5311dc900fe0ba8e051e6206b401f8003005a05e40b18d3d00163aa498e80e500ee1be437a86d90e3e0d7ca7181cb29523eda11cc1631d5106ce1d883b71f720d947db40ef836603bc11c8f9129d63ec2077c567043632b4077948884730b6c00c802107e2502210fc0c7075e1bb4a9493a1083a36b2097c12f00560eec8db41b5836a087a10ac4eb09ee2eda0f6c21b00a9077e2ee808081af0f3c29d8ee480d710141e480d700d60f0a0e4c3cf2715071610a80548383357c6f341b1824600ac01e83b117b906be010945082ff19bc6194155952e2fcc1a3414fa23a4324996414d87ba054489e86450c7218fc3239552800f06bc0908557035e001c1718557035e001c0a6845f0c2a106c0e496e908f2053c0a892f32202202c11c826b1225053eb7485fb08f2155c4fe83ef166e2cac53b88ed11e217ac35981a5101220048a68803238608cc88f84c9098e13642e5814f236627120a7c257019218bc8bc8593038a54320a6c3e30bf61a94aa4850f094e1a945588231045e016c22f85fb18120e6c25b91312ba200940bf816d0501040622f86150bf641e448f4007839211e42ab89fd035e0fbc0aa81df03622a3c496892b171a) (ReplayFast.packedGroup 6 0x164c31585e918761f643da9101044e0f6c0d8822d196e1bc45c541b1a9e626420d6c879006606b45b441af831a2cba0d6c7d51685063652c95d3170d04dea379333030904d600d81350a5213f42d3930923a201ca09ac01b026a1a6c2d3852909fa13ec2718b5900a22e5423b867d0d96205c40a91c30f2e4c248e88a9f176619ac5f3837926020a1cb4b41358a5a14a427e84fb0a56138c28b81350a0603fc09b90050cfa4f541cb85a5046e00cc49c846117420e2c31995e71fe602d41cc4137a46e14b429480ff0d8a13f427d85a718864c245b28a8514721b2cafe950713a504d6362855e82670cfc53a802c824f47f430986d300a20c642d2823717fa10ec1d04125a7965734319411787b21602085c0b10c2a20ba081c0f72d12037a07dc5f107b607a2079c6d7063a03be329869081d307648fb80230706472a071c673088d038632981ba818f0c941284085860e0212061c5d703bd02563518126810b0c54228407790423e5a039cbcd000e2eea02fc5fb081d009e5428b03004e28e2020c39f01f614f201fc42b26f900b601f802d1dae045c7e6402d807e010472b802d1b5a02dc0cb81351a7900b60168fc301de38147e6805f02f2040a02fc03f1a7a030c09b403f807e36b40168fc30082395c0778e05264e065c0858ea8807f3f340168fc3035a00fc01680851f7253dc7de91df21ce058c0668ea900e6106c0bc8d3d012a017c01f802d1f8603bc70280411cae03840158077018e0d7c1c84073819a00b47e180411cae03bc702960126fa00740398d3d2bde025406380e183fa03840a28042818f00aca73948e812b03349c7803e810b00fc01680411cae021476b91df29c204ca042c4392699017e01680ef2bdd00fe0168fc3007e3ee40778e050082395c02f8ed703223aa49938fb129b2000c06381b080bf00b47e180ef1c0a122c7e48239007e3ee40168fc301de38142458fc92bde010472b8fcd0a5a06c40cb80e110b236b201fc03f0082395c0778e05005a3f0c02f95ef09163f24a4184031f7a0eec2068d3d07de048c26581630f5252ac754405f81de00b4af78fc31c0a122c7e49483081a0104656818501d241049938fcd0b160214258909702b500fe0168fc30082395c24e8fb9093603bc07495ee805b00fc04a8ed700be145c0208e5701de3814091802b007a4c9c0c88ea91f623f3409294d90a523ef40018fc9018e038c1a986ed1f221e3424781491f6e0f2c016868d1e623f3c10e85d923b60fdc69e40e3812a3b5c0208e5703223aa40928fbd1f9a4c9c1d783b51f7203cc7db40c7840208341038f511f221264798409583ba00fe01f8fbd0082395c0778e05024600ac04a8ed7264e06440638ea91f9a5364001818d20f6126c2558fb9075e038c3ba910d0e120ad4454828520763792071c20f041a038c7e7418d8082395c76b93270322495c75440e38d1a3e4204acfcd17a203bc70280951f92123c7db83cb1dca126c01f8fbd0082395c0718123005647b47dc83af031a47945f88711035e03820c6c03f1f7a47b47dc83af01de381404a8fc9091e3edc1e58ee5094a010472b81b3031a3cc412581ca831b0ad4656818d0d1a1a2c10e82a51e7106360208e57031a3e420d9c14701de073204ac147007e3ef40208e5701de3814091802b007a058c0bc8ea91a7a065c0618fcd1b5a47b48b188591f72000c7c883af041a072c37780951e621c4424d818d23c906be0208e5701de3814091802b007a012434680031f9e03241de894a807f06bc75480411cae065c01f8fcc835f5b7c092c041264e53847e640ef81de04947de80db027e525c7e6412581de010472b81b31d52049406681971b5904960928dad03663aa402081971cad049609281b31d52112c0d780ef02ea3f34298817112d634f47db84111a8a01dc06183b528fe00cc8c980ef0a6205c469e8029027e010472b803d021a1ba40fe916310b2010c00183d31ddd04960778175024a3f0c1dd8d3d01863f241fb844b21ce06cc754947d0dfe1e4422a841b1d5203bc0208e57032e4d346d641dd8a623f320d7c1af1f9906ce0ae80ee835f03bc0ae8ea90082395c0cb8dad035e140c9a641af852e03ba0d6c3bb026f53dc7de413582be3aa2092c17101df010472b8ed7026603bc7e18fcd0082395c76b8125007a03ac0b48fc902ca34f405f932729c253647de800307760fdc1a98f9127363cc4005921881df3b5c0208e57026604d47db8fcd01de14a40b287c7084603ac0208a972d124c9a09aced70082395c0d68fcd01de14bc7de85291f920fcc1da8ed700be010472b8125007a34f40c580eb264e536400183531f2231cc9cd8fcf0016083c0f340ef8082395c76b813502863f340208e571dae049401e8cad1f9206bc7de80c7026e194425284d712d60eac1e283d31f6e3ee47e78691005e0d841f980ef1e62082c3b0837a826f32b409b81dd1f2104de0d78fbd1f9204dc0a180411cae3b5c092803d195a06cc26b896b078a0f4c7db8fb91f9e2fa401783f3042219cc10f842283673b5c0a180411cae32b426781911d520594211867306a62fa41308f6a835f050c7e680411cae3b5c65683cf09ae12940ee81af2a4603ac09941af828606ca09bc1431f9a3b5c65681371f9214747de83cf09ae12940d781dd926e0a6a0d7c1431dae04dc7e4851d1f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a342d285b306ba1d8c022816b0612040a022c68d0ec61a1c3bd84e312e2032c0c3879d01da0cdc14f865f0906008ca0b83428083003c06384e31bca00e6269918f02421a34319847103661f2a007c041018e13542698045024256fc271918f00a2145c01c85310a760e7c0e2804901b2449c007823701620e9c02a8d490396123c46580f502ba03cc1a48db680ab449c0af954501e600641a481191b6d00e602080c7008a138c8c7812121e203d402a80ab007231b41a58d58815702ac09084e3018e134c26a804100aa463c87880f504ae011460680511f5a449c8fe87f7037214bc3398a97020a049c1c283df08ea37c4790848300ce02d40c582a90046076c0a58c130c4a033c27b84ed03ae00cc5608b3b021e04b472840cfab7e130c27181b1005a033c4518d011472274c5a18b5904761ec2067d21303463a24792837310d102ae8c780c70242138c02084d309aa43c407a8045181a02ac7d69127068614bc6368117084607bc1a240ab89c64e6402ad36329b2062a020c0c701de135409084e300a201549b190cd019e536405591fd008200642988119030e042419b83491d21015606384d509c6048402881ad28de4ccca8f80192a8a061c2988054835b031c0d684e3181a0cfc0dc81cd038203bc2718051008214c40ee830912e1077613c82d50eca1a343458157061a4cfc2e841cd818e06b42718c0d067e06e4077834b038201042988d588083134c26a80510a82010400741c180a2145402a41b9808a048406395bf00a247f43fb92b703d106b606384d5008a0484adf918f00a219cc19b81ad1f5a184c0938bef068621ac483827117e60bac12d862505ae06e42f391fd1e4106b619b84d506921e5495b81ad0a6205846db41ad8eca07b40b3848f038103a61a7802c818f03a406382ed05de0ac427181cc822f048402886c523fa00dc0d640c78d2e138c0f385450242119422585a50b2607740749309181a014428a86c5006e031c5ac8b7b176e045c5ca41df8916383a0eec0e909c614f429f847108de015c0ee41d789ee13b419989ca81d3075c237847103ca110427181df0a7e011409095cd08ca01449f194f703d20d2c0f6848901d107b672c8daf032a3b620f4c04509c6303409080510d8a00dc0f484eb08422b8c5278b7b06f2590c0538d6a83d300cc5638b65150a22c45ac41e58d2e075c2328051024218a427181df0a7e463ca7b86bb1f5a0d0c6f28309060e220c81981e483bf075c23781df03bb077434b41df83ae14cc893847108de11942718c0d024201440a28d23046e0e9c0ef803327c6014a0ebc1af03ae079e34b85b103bb16cc1e641d789c606bc0a281cd839a21141ae41cd810e06ba022c04523a103a66d98e5c808b011409091cb290621ac18d877d065616ac2718c0d00a21354269955103ba14bc01090df1602180c10d88f901d234d448395a31d3207340ff83f719ca33cc0ca8d04839b00cc2a981bb16862d144e386652bd906ee1698db8808b04848e5832b0b56138c0dd837d039a07742a0804503ae33f4077842283bf13ac27b8215172a2eec5278b7b1c662b8a0eec32b0a7607b458041cd8a7e1a5c10e83cc837755441c183c90a7904b6090805100660e3c5b484ed16ad0156077818d09a6048402885170a8205dc0dd839f01b20154af382a1043605cc00781fd046e0cac675934d074e56fc6cc8d4911960e5409681cb091e354480c87e9060a09f20e5cd431fea3fb42c18dbe837706342a084d50c6606a41ae40ef80a2119429780d701de518460d40ef80a20484269818d0a5e11c406b81bb030e4d8c0778e1f266d06ee23884d3231e03bc0d9c4410d161e72077c18d0a5e1354238835d00a2048415880ef01ae44e2077c0d7181a463c02686270c422fec3c480ef0366061c07a93368367059ca308deb26360cfa0c6c7df0a6e03fc29491270a6a138c261812100a206345dd8b6d174e11e48ff92590f662f343d0877d27aa2e3436d8bce831b14dc07f85350a52134c26a84c3024201440c6877d036611dc0dd800f8c66176c00782af019e5a840558237245906ee2c985a50f4a06c493f8605206a0f9cb4e41b3972a00cc92c8ba0831b14dc07f84e300a206cc5ca818d16e506ce29b80ff0a6a14a427184d309aa130c090805108ee06cc0dd8b5916f62ecc305866906f212543c9903921d906ee29b80ff09c60484b1e818d1a262d0a0d9c4772396437c2d5832b16020e0c30190cd0436008425080e90232241c395962115c506c65db8bc924b22da20d7c5450036150a0c6c18d0c82403c8df418d88f24de204ec06500ce138c8d3809d081210dc2fd93910c5504d633e847b2512200435a85b50b7649a2063c5050a0e031c1ed87f7026a291c0e78b0d02a21ee48ad82ff1321053613583f4826b04d428385050fee031c1ed82270c260ad40a6893904aa574c1918475117e2a520a6c14d0bd208b40a8847b161a58443d841358a0e14143fb80c716e62904587847b045a1cf419289de818f00cc23d87f71875006e29485a709f613f400d81350c26141c992831b018e063423c8c3a831b184c9928227035e11e40c641af8bda06c40a6956d26122a32063cb5916f6293c59080c713e106b68eb81ad16b22e545bd8a4f16422edc5d983d9014e0e3c307822d084a4584b5941ada282184c23c81af035a) (ReplayFast.packedGroup 6 0x40e08188b71dce122c6f4412b9fce47ec1a3812988861dec43b82cc824f0afc58e826b0d3e0a1411593c10eb61d648ad881b117a10bc7008bb116aa442c2fa8bb507ea449c5c885091da22dda08dc1510605045e137847b02a24c6438a8198820722dc244848f1bd903de1e880db008503ce1dd94e680c7059c03140efa79a47dc31640e3857e001c4f940a381d60a6a015c02b221901560718ad7057e0154577964f15ce43ac56f8acf05d21ed4865932d1431015601c8aed00aa2b9c05184ff158a339c56f40a380723034576403995be028c57780550071028e0718ad72c9e2b9c27480a2807300e457340e381c6069407180ef15da4a6c19982be81df10bc57586810a9230342fc80e32c2613fc4638a6715be2b1455c866d04d6496a071cae700aa2bbc893805515de038c5768adf08ee16bc19085f90a0e2b3c16282bf2bae2ae2071c05515de04848fe8ac5159e2b7c90087b52196286499682be8147286435882be80ab0144007812115ae2b1456f847b23fe440440c805515da10bc8858aea80ab014456b8121158a003c56f847b2c0a47fa01ccadf09d200e455c86c514ba204c3e086df02964b2c5339059057d00e63fd8ade803f002400f863326be002400f80550c6217ec31985b104e6243418e90bb27ea06bc98481571842028c26e809d0a0200e48759239073900e633980a30d2609cc004801f121a0c740ac850b0c66055c85d9309184216cc580803919a606f2051c009003e015431885fb16021a9433982730cbe5174319890d063a055c85d9309184206bc2d9814b27ea140424188df00463b7c0ed909b02ca002c15f89b1139a0ae44f540558012007c48690bb00aa4c2474c40558012243485d8273063a184c31985b316021a943468c5f055604ac01c401f81de007c13980e327ea00243528055063a175c2ee82650dae437c06a8ead05561a3460081af0a4e062a02ac0ef003e0024139810702d2059409b80a301e616ac636834b21760c5c75682ab0d1a31cc02a40f38146002436b8907069642ea051c0ef020e059400f813702d203ac00486730d4a004c30986d31f5a0c6c83194d901460c54241836f0bce008c1b68b350b9e53d4286800f03d6354c801902913ba3d0200fc2730ce61a9432f805900e211fc00f8013224e43ac73c8821166a1a3a00fc07d0ce609cc35280f3180e21ac1a5801f05d620ca077c0ef0c2609cc3698013213623e49fa818f00361402077c2732136002407790bb0bba437c75640f3a6120d2a077d32b069502ee05d91e281a31a94068810a81db143c232851481cb10a473c40d78a02013600d9126808b0574643821d21590026004801585e6041c62f4009802a0bc400485b30d2d005600482730ce61a9400a805900e2197c23f84370d4a0564347888306ba119c1f64015802a449c1588437117a00249dd8044807331b40ed834b062d005615880150086118c286401588ce1432004c2730ce61a941e78009215a426c0a4804d043a010c158846726561a348ba90bb1d320d2c00a86d28013050c33983570d4a09cc07a867301da197c0778143079e035c922815902ba05a401c8a5b180e11fc8938009069611b41878c6c80730f3ca8e84d7110600e434840d784e6050c1e7867304620c5402c80e501ae0724235809f031503be0a183cf0ce642ec18b82310a16135c238838506ba45d2072c1430582135a071c22112ad033e704828f1e65032e1ae8632818f11dc3fc838f098a436a062c0010d2d02de2098539082d02d601092a6815b1ae41c540aba5f63c8c1478f8c810f3e147e2834d1f4d018e0b481e280ab05a40ac850b03c5011628081e280830504aaa403fa9b20e7201ece3119e238d471f89dd1c5d00be0ef95f4800300bc000814503520d7401e82ed0562021a01ec001028a06a41ae803d001e048492188490c660cac29c85332b9a400470d848d204100be00081a901c500060d7847108de015c0008121007a00bc30e8623231e00fc3c48186807f06bc238846f00ae048401786890c3a188c28c8465231e01442c380f702b614547d68c131e42028a017c1af08e211bc02b803d005e08840318001007e003c1ce403f835e0484000851929c25562017c1af08e211bc02b8519000200f4028804129c24f8c0079175005e06bc8c781211bae387402a8efb1d8e3c0c107848d1dd2049402285f7007e0c2a02ac00f2046003c0908eb9091a01540c88e8280ab362410780c5008a400a020c03d035e11c42378057000200bc02a8040805f003c090802b005e0a4c705948310d501560d7847108de015c02893e28083000400790290002003c020820f0416081478d93bf1e89010600780011bae048428b80411b3a011400095f4808b520c0928e6f0aae34649ac40419bae3bec6b38ec71b160efc05d949519b2520c45b403d801e04840288141007a06bc238846f06fe0ac42208057089a0874000811b06560424aaa81250032010449a403d82ba04840b8805101ca0504007918f1a3a05d4422817306ba2e0434791d10536038c3298839004200641c48041008a29d401e8e52808b0c7487e9174807b00f47968fc71f7e34e47d98da9025202dc1b94041908a02b42328fcb087218cc110854507aa0f32007c0c709a6003c020853b079a16cc3194041801e031c26a918f00a2010407786330d0e)) (q (ReplayFast.packedGroup 6 0x3ea065c047007226c44da812b024e00b41988993003e09cc0048045034e06a413280ca8257011c01c89b1136a049c01683311326007c9228009034e06a41ae86d6824f011c01c89b1135e049c4d689b506420cdc4c9866725ba04844d441278072593c4d840fb81f626a2080c1a51e0a4d346e84039935e040409389ab21d600e2093c047136a0404092cc970636346a080c9af008e26dc4da810110022492080c047136a13a481c8a5c807326bc4d681251352040401c89aa824b011c4da92110cc60c6c15f410188be1d3c0254039808e26b44da831b1a3600e43318635135d03f6023813281df069488d40e7808e4eba056d02706c6407a025c5fb0c2a247c19c8100808f492c073804b21d6347433780ad0d4217e43098fad181a231c45e804706365ac42df84e30886045415f81250a9a4ce42c980ef178a272c4e38597137103be4cb88791335012e056804b13c6039c18d924b057e094c01940e78cde1a844638d1d008e05fc09540ada49602b402587df118e17e4b0981b301ce2d4c58d8a990b8a2ea2073c5f92c2606cc0928d1d117a19bc35081a5024e039c0e380ef15f60de40a08ebc81df1f7c2e2898f022a0742073c5f92c2606cc09381a5024a347453e83791dd902b646380ad0262339c07e96b1000e03bc3ef813701ce2cc209bd4f3015904c605687df29e65ac4537813114e62c92098c0ef0fbe039a094d543265903f609880ac81df5ac407780fd19ce02b207ec0ad01fa04a4098c253118e53cc0e041298372077a07ec0ad14e619b423c869d037a231c21781b900aa2cc45e5919b26961d62077d6b101de03f40dc81dc81fb02b4b5880ef01fa04a40dc805509d604c2094c7df14ca2a9c33f923681fb001c463854708f21a743ef88bd064203f45378ab70cfe072a07ec6690a8e17141158bf914c903beb5887df015a012c68e94f301de2c54549833b211203f45cc40efa9e61f7c68e866f0bea43ac0cc80ef0bfa587493190890dfa16fc19d924d20760d0c94040ef8fbe2a8c5928b7f065e0cec65385cd14a502b63ef80ad01de5ac453f40ef918e02b423c84e5025203bcb58931514d504a646380ad08f2168402587df03a243ac192822b2d62553c53c40ef815a5ac454340ad835a02b430f82850fbe03bc0dc8b5c81df1f7c47e88ff0cde02b4115826b0cda0cbc02581d10bde071c50281530e5e164c16d8895117902b602587df03a20a1405681b915fd02b633788bd022a1a3c2c9894d039d012e350849b009604dc09482850bf205342ab81cd0c2603bc3378d1d008e3eb405681c70a9a1dec0d28e2f1d16065c6c140ad809604dc0948c0d09c6231c21780ad029a492c23d819913a226e4340826b1962068a0e6c14d050a001c056414d850a05340e6924b03722d9a0e6c285037a07320a6c285029a07360dc82be829b06f421780ad0d3a48843d9828503722f2c463814d166104a60258137249619bcb5881cd015a1394262849b0d4217e421788c7008e06e468e81df224e04a45418681093e29e400281e5838a25c20e6d6b12496012c09b80ad118e011c0dc8d1d0399077e0038aac839b13140948a6b034a3a4a094c4c5244249643dc82bf14e2456c063c3252add02b692580ad03be073468e866f0d4217e421788c7008e3eb489396b1024a2a7454d8a7d14da1a0406383790d3e131423b96bf15124fbc094800512f902b60ef81cd0cde10bc4638c0d09c602b457d89cb13fe2d52056c477098a19bc056869f04d607944ff81bc83cb11dc26282bf13de1a04b5f41df839a5ac45508b5b13e62ed446385c5164504de0ef81b9026d077e09b804b0cfa131415e844e83af41943654137918e075c025867d026e1b2cb58881321f2126c536847b243e077a09bc66f03ae012c33e849b0d96204c87c81e508f6487c19e81372415079633e86cb102a1e5c337849b0bf2480cb09833d20622a6a0ebc04b0936075c0efd24b0679075e3258477098a19f42789237015b231c4dd823f1639012e24d87df0cde5ac405681cd03ba231c90181d70b3a012c0ef89eb1752171458d41df89361f7cb5880ad039a077446381d70cde480c2ce804b085e1a6c3ec81990f662c940a68bbc80971f7c44e899d15322a8c0258a6e83bb1f7c5d780071781075e3ef8744839b5ac40dc40adad621f7c337849b0d42347490195dd0ef607342fe967724c642242b685750dfa0cec1c180ad25220a0c196933112e107363ef866f240607740e68ba3139907360ee87df0cde480cb5881d7064a53cc0e68a7e83bb1f7cb58866f13d62a645d489ff03af126c3ef95dd0cde480c0eb834116362bf40cc8b2483af1f7c24d95dd118e0d0a0e6c7df045627fc5d4921716b9070e2fa81c2839719acb3a4117834a045a04cc673087602620e2c13d17dd06f60de924b035a070618d842f15fe23942fa81cf0a9218241148b1d096a54aa0d6c32f035906f61158c0d09c60c6c421875d22020bdc1429317024d05060a08a008373303427f81b38fbe22f42d591cb23a204549cb83cb21c105fe3ef86a10bf2231c68e88bd008e143c2888115000a05fc1a48764836304f4256812c835b0cec016402f805e57d46bc8ffe8347124c3ac8842833319bc51f4127824e2a6a0b5cd2d1a623e620a0d3fb279a3e02092c38b29ca049209bc32120a904b6999946f030d) (q (ReplayFast.packedGroup 6 0x4ca431b936b0992131c3718801101a149481c876926260d641ad820d04c5017601f8301102608c43b482b3034a4dac868920f248e200488f90432b3e170c0a586cd138a27844ea89e905822694071906f0ce200e413682fd2b69013609280e7054e01340ce80f500710136026803f137a0c6c0a889831a360172153c04d007e1fdc01c819d224e0c6c68d8c4b10b627344ed85fb0a124f74025419d809a00fc0d2823106021da43df8f4b2b8e47e429282e105be00ee06483010f7e14941dd82310e3219949b5920f21a2201c22b87970f1a461437694e700760672092d1fd2c9e013401f812513ae199496e8121138d0496092804c84eb203440d905684631ee440684f8845f184c89f863083f7254c9a6893a81eb026407e404d81ea01340edc7f701f9013607a804d01331fdc04c404d81ea3eb41a086a301fa19cc45f9309224e593c026800f0ef614c407c893a81eb03d401c899b05ba199c01f81db100e20343a5876903f63d2c4f541fb93364cecb2789e283b700fc18d8fa281eb00e407089bb0ce603d40ed86652cbe16e44f141db93d6069401f80e7261e307c40689e302571da408a92f506b103d601f802c81c300fc17d40b7859613bc4f5403f81c20b94190803f016e005435282eb26564c1c984890701ea0f4c09584d70582056428540ff8bf6002400a86a517e60bac9958c5501fe4e8c16082a70572326c20740ff8d4a2fcc0ac816902ca102415d82752b4d02de17280b701c200fcacb834b046208bc285850f1fcd03860ed80b781c2052c19082e50c26449c7d680ff016e0c6c19883331336346c94c40e186420b9430991271f5a03fc05b87f706620ccc187831903f6038418e4319846e00e44c489a1034a1e8a187c32105ca184c8938fad01fe02dc3fb831b007e0cc419994a324a608dc187831d0ca6099c7a6851f0b26189401c89891342000c1a692d2861f068419883330bae266c15f8b1f09d258fc40140ff8ce6007c690851f0bae491205bc2af007f0b94190803f0d8a013489380b7063200da05bc00f00020314422835d034e0c3a022cecb1d8638ea01fc32105ca076c007804501fe02dc1878f0505d649341a892cb007e000a022c3210089076e198833313361ebc4d240b782ae542a022c2730352069c05b92cb2b2e05640ab8c87008a175c11780250086076c2d6837d20d102de3528bf305d64cac62a815d02e249140ea82c10bae179464d80b6863314c400f430fa5d63c12172c32706660c3c4e287af05c90c3e1938333061e26f40d282c905ca453426181111f590c3e193830f02420732187c333064e483c4dd4185830a101c0c4430d982a3c02185c01d1e150c169cb8264854b251c98941f38ce204848c791cb065616ac8e883cb0d2207cc94882a48607378c0ba8e84860343e436f84f885ff19cc07e42f19516094c42d8a98848f0cdc00f41d38bea074a0e6cafb039a091c3d78b04848f091c1788afc848f091c01981cd23fa2bdc18d800f15f62bfcad8966e85e306941238033039a0c6c57f85eb09e64b8a123c1cd15f6449c284831b15ee16f457f418185e22c8c0c08ae504de07f4b1189f2830327cc0c0825914a106061238aa104e207f41788b23064e00b400182eb120e164c2d58bb50cc61ce44b688090302470c1788b23045607f419385930c5245b42ad8b5a85f70cdc01642f1848e2a8419b82f103f9091e12389f285e719c42d58694848f0bcc404823313e6091c52842f3a0b207f2123c1fd0be60cc412c950704522ed4270824685e3564401642ed9cee33ec7344131826208b2173c3d30292010a172c32715b10aee20882bb20a50b8e17189bd066608b2171c3270261011e02383ac813b011c04e40d7808e035a039c04700e5009e023802685ab011c8d04227808e089a169c04711d10b360238e708597011c2e042c9808e29d2163c0471d5d0b160238e86857b011ca15429d808e0a7215cc0470a4d0ade023906c8563011cac942af808e57c2154c04729710a8602391a6853f011c8cc429b808e2efa14bc04713090a560238bcc8527011c4c04291808e2bc2147c04715750a260238ae2850f011c56d4283808e293a140c047141d09f60238a8c84f7011c5d6426b808e2c82130c0471729096e0238bb684ab011c5744253808e2a92128c0471785092e0238bc6847f011c50d423b808e2b4211cc04715e908b60238b28843f011c5cd421d808e2d8210dc0471705085e0238a54842b011c5204213808e297a108c047174d082e0238b368413011c5e74205808e2e32101c04716d907fe0238a0683fb011c5dd41f9808e0cfa0f7c04714d107b60238a9e83d7011c4d141e9808e14020f3c0471685077e0238a3883bb011c5ac41d1808e2b1a0e7c047150907360238b028397011c5b441c7808e274a0e0c047132106f602389f08373011c4f341b3808e277a0d6c04713f1068e0238a028333011c5d9418b808e29620bfc047170d054e0238b64829b011c5554141808e2e8209bc047165d04ce988946f069242e2098c0472bc104ae13d957c824f1f9491c8e2a815702ac14440a38316063c07c80a281f707ac6da40cb9d66259c7584039808e26d401c84ed135d00e602380cb136e00e44d680fb136a20444d740fb808e19944da4039807201444d840cb935e032c02389a7136a0c9c01c89b10242) (ReplayFast.packedGroup 6 0x1a94156856b03e631b2079c0f301eb014401940f381ea421c07c81e703ba1b1464283dd01e6073207cc2b501ea421c40a874b2676073c40c87170f42043c33f86c503ba11ec64284a3039a0e3407992cb07ae052c0cf80a108ca591a07ac6c50b86077464281cd0fba03ce15a881510261d2c87c933b27fa5a340e740eb807e0c940e340e9803607a2072cd591fce15a422f851081c717ec1ff85e681bf0be426b40d5907a18ca005c02d0016351401f81c6819f1f441a0850e818751bc72340bb80b6047a05ac99b03d6269405d8988814700fc09a409f8a62098a02ac4c50371012e071821a8073012c01e831b011a015404f8255051208ec34e83dd047e0ba43da968f0071027e01f831b011a0154025803d224e14342f58739101a1da401681150cc6027c0d2808106b217ec16d80d7054236ec78281732be9027e5668c9715b902662fd8080811b00f404c81da810313cc01f86af1016203437187690431012e040804a8117035c1508ed281031fdc8fe80f4809747f420d91270636003428480550072012c14382a903a20a2404580812442020c11387b5046608fc58f9507048e07ba025c31b00aa00e48938509001a47f4025408ba24e1424006841b050e0aa40e882890522074c11f40838b4a21ac2168632809700fc331804b01de285c50992dd1429012e5618ad525ba2b72006d1270a12003402540819f5a0bdc1a1403dac9e00f43fb91fd224e169c0408247025e003c04180010d161a3481d8149184614bc1c2863281073b2c0418da3247203cc75281911c99020e0c981951d4a4464726403d807a02060d491270a62081a01ed1270a0e006c01e808b030e4df40c4964f0c261a8c04693f3013e03540fc889901860204339801d010624cc2fb81af038a49e449a93711aad027e9f98633013e07e400e801909062fdc4b8408d8d46184c893801b007a022c0468507030e4df40c4964f03f219cc051806517de25c2051c6732cc2020431181e5035d02360c3862501aa0484040408ba24e593ca37803d0036003c49d403d807a031489386a3003600f42a2922f1f3e0394441808b013e449c3518613003600f42a28623173e48bc7cf80e51106022c0ad80eb0ce607e40c7403d807a449c00d86130d460484046818f0b5243c434380b4811b593c07c8fad03f222fc1a1403da24e006c161816502ce1664046902b1f3e1a8c30985870bee49e429780eb2d12593ca308143019e303ca7a810901f2028c45f803d114603a40b5403d8066091401e810f051e00b2067d1270a5e18cc06f80cf1bc908660d292a9045d083e1ae8696841b420c21f93c50f15081e0d3835d018908063298279101d07de0fc82c91f5d06ee35283151105065e0f482a126ed02d6b338d3f0c65010634b8041290e02d46ef41339042143a009c01301ad04c60e882dd039d04be3628037025e145c893831b001e048416d813105ba0aa402a81d123d249b43d9828d214904c60a681cf24b2488c43c412f8d8a00dc091c1ed05ba0a2208fcf5f097a0e6c288411d84f6095410f825311620a6a082ce491d42065c6cf40f3823a047c03290d8813b003c04e402b824600aa078c61505b103061f180c081bb00fc79f4015866e0052061c5e30185033e11282e6818317ec25340bf8bf6100205dc7c1262502a62748230814b11dc9f3403b89e6199401f86af10161b8c0d2852309921494406876906b60d64106803a81370bac0994093898a570203ac273055501066048219218100a60b695cf03d1007e0b0802d0642026c014816d02ca007cb0180f128763562014c321013600a40c7801f1dc600fc0d28fe7003604c2014c02929b2010404d8ee3069e3e546a082a32a263ccc08280bf050a36e403a80930df21c7c87a8f550ef2356204dc02902ba38240b18fe501b2122c1b48fe6808301040ae809a80833b8c1a78f950082026e164801f9c1200a41908317003e026c7ca834f05163b8c0af8029007e44a4a8981ea81370c84014801f062e00fc11081d9019e07ac6529512803f317c87e801e8053000c1728d4104820b841908e671dc600a47f38517000603040248fe1003614cc7f28fdd07ee49c41dd80dc8053000c1728d41018200a417083211cce3b8c0248fe1028a425473080cd1fba0b3c6dc80bb0df21bd437f91930e021e447f380a5083606ec054812f01e6382404d8e62815332d4103820f04023ccc7f48f550ace16249c981f7105102961dd82cf0006030401480a904ba3cbc22b812f01e602941fb830285cb0b841908e671dc601247f081711c1205e42458fe485c3114c7ca42dfa33a342a15dc67100e50ae615d82ec80930ae4269853b0d1a012431942cb841208e4109874d04150a7612c829c816f0b2c05b81ac857b458c31942bb910e0fe41f98cf68567036c15942b9828e06ac06d80d90d1a18ca023c04706460732147c03f00720c9414742b381b2033442542a7801e3ea400183531e0a069c0d4835d29a5098e0079026819f033c016406382ba018a118c03f06024fe20ced07b060904960f482a1204d038e116827b0fe2085a05bc0b70579013602680e3030204944009039223a442c89289d913de454c4f1412581c6017401f80790242272a071c04d00ba1ebc01f8c4b0242275202ec04d00ba27ec3d789ea80bb01340d2803f01ce017441d88370302)))) (q (q (ReplayFast.packedGroup 6 0x4e8c0ec89f5009a07fc0de81b9162e06ca027c061006e006400e8035035604e4036909500e24a5402780e700d60b140af8259020901c603080370032007401a81ab00da425403885e1006a021c18e815f00d501c600e8019006a449c3e48019003a00d40d5817700c200dc036806b854217ec1f285ab1d55018600c801d006a2c7a02ac17b2d0900de00c801d006a425401b86290d2d00de00c801d006a425434b801d003200d484a81ab02721a94906857f006e013c09f80150b5618749e693ad22463f9c073805513ea02fc0358371010901560738161020a0964162404f810e058432a4037a24e00d40d5813f0272005484a86a502f6058c0bc840300c635349d18fe723960c44933834b05ae3b7c2ac8055055d00d60d48206803b006400e803d018a00040d7862901da44e200ec01900f2449c045801d00c251bc01a803708da11a420184051c3e078c0c3812d06120b7a01bc079224e0064038808b00fe00d490a80a3006e0074030946f2016221468f848b013e013c327935b05e60ea4052811900420e1ca728088814b4674044c35304ed013e0b796bd266603fc1d4919d055e3db201ac07100f2449c00c808b00fe028c01b8279003a0184a3785fb0112027c052804f014e4b9c327816d0069029ea37801905a24d6c11b8747205e0abc16389e4814b51bc352930908da11a41578e1f13ca018c0b783070c9d028e5b88b75170a4d1410d408989c6078c0818a2f0612111472f84891c1900de03c801d00c20064893808b00fe0d2c01b401d80f20064893808b00fe00741a58126803b17ec068937d0d4a09e4059810b0112007418580690862106204fc1e31e02027c18680c325c9022e0f482a103c6022c04fc3091fc5022e15081e9032e0c34a37955880f301c4b14850d0a1e1fdc18d800d0072091c00882af023a01e46258699100e2ea45c78c4d153101c68e2850d0a1e01c43fb800d054101fe352886e80e30064352850d0a1e1fdc7d6800d01ae091c46f94f70852119c0388321060e03ec441935b0d2d01c635687cb0376313caaa4055807e0b34197805480c7038c30e869680c3449c00c93370cb2018c6f08061091a090a030d127266e00646e2830903c607a40318ed508060d2c99589ed055d00de36891190c9d006603880192dbe4a0c090818d0efa14c4008809f2b7e352200cc01900e200dca30807f0242003c0c684650efa00446da95bf26c6018203fcfad0d4a143c42f81e905423f8a01bc01900e21a9401b82012a3e0c7c44f85d722ea02bc0ce40379f5a38ac287800f031a0e8a00cc07101160064232846308ce117c01b94cf019e4adc03f4083853a02da03fc4d705a6050c184807f05a900de038801908be119c2318465011600dc26b82a1028604f496a9376806f01c400c846508be07a200cc08b00e2185435290df0032217c0788011006e020c04f81e91a91027e30a936307d6212a041c615078221ac1064037831a150200cc0710c2a437c0458247013e04840078037031a135400895bf003206c445182b90846064418480ca8033185486f95bf0d4a4d8c00c815906265514041916704fe18ca00cc0110d4a35bc100951f28de515400c889901a9027e04580710a1e033c006809f01d2185486f93632296004406792b71afe35ba04fc0cf00e2143c0068011256e022c12380e9013e055c1849524813f061c4b595231ade0064998408b811614c4941408b80e20acc9ca818d013d01c6038803d001e063428a902680e34e5c83d8071027a099406f40718a1a4a0c83d93cf01624cda023cd49002100de2d884d3018900ce24b91ca804f562459540138ce60aea008c027039a004c01b80110406011c01c81dd05624aec3ae910105424bca013c0370022080c01c82b5004e073c0988269038e0c6c0a986c903bd009e00880370406004c023821d034a009c0198673066e09cc00b80711a42022a009c0370022080c013803321d600dc008820301d607340ef8047043a079c05380a300260a8408040a3806e073c19781c6804f00dc023821d0022080c0ee8039022e073418d8fad02a622c40e78337048e00540049163004d011e01b8011007a080a01bc011008e00dc05180e10399011e023801116c600ec5ad40a3808e0044ac48b5a808f00e401e82a103d2336c01f802d0cca1abc40687691002029401990eb008e028c0e64047807e00b418d803d066e346c0238c9700762cf2052c665007a0a8401f8699209a02940e68337009a282c0778a7e8147563c026404796a641bc53e40279a4224349224011808e004402680a3004e28d2051c011009a02a40138a32808f03d4023801109da011c0518010808f0144007803300221f9c4e54027807e09d437287310be618349898259045253f4833892722aa204c12494a10dbe1be439c871f289d00460e3802703a2004460e81cc8023011c0138011043a1b14965824f03b9011e008821d004e07440e781c7065e121a013c1df002208740d28027039e071c19782a4804f004410e81dd0542155469781cd02960752008c0510066004433e80f303a203e40e585a5120e011c01340f98022442c40990f9001e077415892f28023014401980f9039e071c1978109001e19f436581d703ba20540d0847b00222c5c3d089c103ce130c23281ae8213071c12c81de81f3014407981d1066e) (ReplayFast.packedGroup 6 0x84201bc00b041500c60058208804f002c1024021801607fa00ac00b03f90036006801502c600846ff8015001a05ec0ba816302f2433442c88408043009c0068007007a471400594a302f605d40b1848102f204e426686331602060c2d8838700421d249538349265607da013c027007a00c4006846d08d20ffc9068037044601040898057041d0106005834b01c900de6ec8bfd20f900c600580311fce00dc1a4403180624834958403d83d20032018c00b28de088c013800d231e4834018813b217e2c2434b80630b56187400e8427030a193c0da834b231a07e2018c223241a009c999864f26b61a5c3149138804f5b7c00a400d800e00349e988dd241a009c03792b0804f463c003800d27a623749068027022a4ac425480b91bc9003600680311cc2088cb6f912c8063528c01380070c662c0405681470d0e09342049063008d0036013918f000e003411193f10c66227c056400d8016003401580370f3100ae00380ad001600643cc400d804e001c01582ef009239840be8633204e0f9c2d29393082a0044029800c805700ac018804e80570bfc0154031813a409a015cd4b20f61a4a013c00b004e00c4015806101b212049b48d4b0692404a015c00b231e001c46e93d3003a2fec1a4802a804f009c018c007204e02740d28f072d9e32cc6ec8d4a804f002c0308798804706940034015a38a001e00580070a1e008c00c801d004e25841258baf12be2e74026803f002a2a9c33392dd0022002c125808f00fe2e1200ac03f0d4a0cdc00a80090ad63eec72a8fc122c63da406483bb021a097c0478458804f001c0138031171e27ac01f8c108063001c3d780278016008c00e850f04f6087c33e847b004e0cdc00a8009035605f48b18069019a0e9410d937909c601aa013c21f0cfa06b40d082af0fb6085a011c00b0046092c0138bae8047008c3d78b8f163644944098be100b9008e005827b043e08b4642811b02a20954129964101360c848f94007800e008c13d8031007a09448a9804a807b08b4302867b05c648f2018c02304f600f4129866d006100f635284790ce609cc19b807d058201640a581590a1600e4128867b246e1b840088ab1043500e6005823703e20d2a018c1ad055e094c352847900620944302910b0cf61db440b923704ce08cc8658011042e053c3ff950722aa086c16d829b0142117c179867100ed00c68a9821b029e085a011c6650f5e27ac01f85f3095e037429040078016092c5d79589007e2cac352804d0be6216c5c280070ce609cc160805902962ac40488010800f002c125803f09da48c440482330be6001c5e0832b037e419c52b400d89ea139c130400b811a00e4005884706363eb40068023005e010400580310636015416e803c80ab1a740f5827d00be0a0201ec69d063600c4005803d00aa06cc0f581c101ce09a415b84790ed654d41c6886b0345015602a8281042a062c134832f05d255744394055834a1a7402a827d00bf238c0a6405584b209a419786c906aa05fc3b390cb265901060de81990506048c2db81ec8063002c01e827b06360a6c0118547043606b42f785cd042d002e046803d00160c6c68d800d00463eb401c8847005e0abc17882690062216c5d489eb012e2922018c26913b62dfc04b8a3c8017002c011d1270a120032005c4f3001a002c339831b1a3600fc0d286b5005a04ac406400b81fa1994005912709e606940408f050bf603a2005c665007a002c04c857e8017002c7d6803d224e2c7c2798613004618c42fd80d703f5002e3fb8fad001a00bc01e94a305ea2c7c89386a30626002c25296df01a900be1238d21058100ae6e294610c9d0096015800d004a004448f850f19c225da012c02b25064e5c006802507de00bc2fb91cb06560f2c1b3955112d6135c09e803103d20a842878f9f26ed00c630a86a50e8e451c2f3402f87de003401584c32b7e00bc14d8141052a13c42ea402f87de0034015837903d20a842879000805700342618121001e1df400880190056060413081bd033209ac23b8325045617142a386690eee2fe40f68593120e0a22015d259057e53cc09b40258d1a00ac3198025031a539498640258d1a00ac31985db004a017c0088ca51a8900ae0a483cf0392135c2978262801b00347d6402582920f2c26b812103e656fa006c00d011a00941a1400d811a00ac0069127007a0d0c00e801929462c7c17a85e101d200bc0b9815d02e20c742c2890c805f023401e802b06860074a5182f5001a00648938dbb01d200ba015d127007a1432012c673007a007400c8273066e2c7c69086930a9e0c72011d2290902008c1f38568804704e40be84810c260d0404a92a70c62243432980210bf6158c02a8d450021002ea51815702b205740af816102c641243a3800b1f5a0c5c28881d9004a551c19583e9073602ecae692290975002e0ae874702c605840af814b29460c54189800b22d60bcc2888b1f28020784aa382a1015602d40118223096e459a011c9bf1ec6551c008915305e60ad424d82d703ea008c1c4804100620ae44e786c311de0eec015400b801614241a540418ae61a4a005c07b062a058c0ae816102be528c352851106361a5c0208ddf03c22c7c2d285b106d6220c20a800a806f036c01b404f80c2006400e8035224e06ac00a94a3009e138c0bd816302f2)) (q (ReplayFast.packedGroup 5 0x1a423380d9019a034c80b87cf123e3c248d28010802f003484a81ab1f4a04fc70c828b005a05ec0bb90232a8e0a82001c04b000e069400684a5095612b400b93951dc63194060801f0006020c0748f04803f03f4af380532a7e09e416b4017801a1854034806700ca119c07e86a50182004400b8ee300a609e413680d5068a4d3c68885d10aca452a00bccb328f2459a00ad0251e0e0acc9ca4013a31e004c123867300463c1c771804f04e201cc9844013802600540a281470d2d00569dd82bc8027003400a80171fce012c009801d890212dc9149166802706840098e2508720334a3c90951bbd005e00680170356458c15980cd111e459c02585d3096201aa00bc107028a051c3a38110802b528c00681a12dbe03dc25f8223020e1d1c08880131fce10d4712400d80920032009c01f1dc5002e8ee81792ba1001622f85fb000e463c06091d111be001425b8c09005225c2004c0090016463c2d58671065617dc0198691036e0a64a2681d880170024195800b277e08dc2d586710bee0e0400a91d10d22134416d944d086e010c580903b04ae004c0384015801216acb38812100be0032004c06d0042015c2a3800b008e005400b803d08f600246868036802f005400e82db00da002c0238051000e005c01b82730b1a0b0419b807518be01f461090af02d2057427281a50089005e02b80210016011c8cd826f0eb21d74880801500c219a400b401d80da015c01085470016011c012803d0cd211dcab3800b006e002600c833700120074031803502c6012c015402580a2001c0368057004217bc02c80550cd2009401b82c1066e01f454b814b02b2005402d81a512ca139401c95c90f6a1ee488f80310992470c38c87690f7a066c7a5856f0a4a02f4120823d046a097c645855d22764b42012c051000e002c7888046802f0144003800b008e0ba423c8027259a01e2009c02f002d002e00a8013007a0144005800700ee00dc35282fd004200945588041004e04a41744025802600f40108051000e005423c8011243e1ed402080250386009c03cd153006101de00a8013007a014400384e508f200540a884db0f72456c0638020804b04a43ec40138026001c00a812103e6002c0088a3f00ad004e28b801509ca126c02584c5002640840f481a50126487401b807f004d004e01281a5243a009a005c00b002501ce005813280e3002c165406f80160602036c00b00e501ae005815480c7002c965406180160a7a02fc00b0a250166005829680af002c14a405580160a4a029c00b0695013e0058346809b002c1a4404b8016143a024c00b0a21011e00582388083002c109403d8016) (q (ReplayFast.packedGroup 3 0x640c68004800f000c062800708e20d72003c003006a06ba000c00309aa000c0d381af000203140038629003644e2003c003035e00040628629054d00160268fe48007001c001803f001a01740d28005015244d413a876906b6095c48f801109ea441c4009039224a442c5219153149900160018007007601ba001d18f0006130c00680092ce2217c06085ab00960014604800a8013003430a8013078e454c00880030986002400382a103d2409c0d28f05002a066412d860506f2417c801844b1812418c00e88ae802b339c004401380960492001c00d0026002400381a5002a000c77f801f002e50140f6401f8c2a) (ReplayFast.packedGroup 0 0x300a2000c000800f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32242 : (runProg 6 (evenMask 217) (s32242,get4 s32242 0) p32242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h106 h109 h120 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32242 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R Z7812 u47 47),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z5182 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1954,Z6086,Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z7133,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4254,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5357,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6454,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),(R Z7287 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u42 Z456 42),Z4488,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1472,Z5527,Z1472,Z1472⟩,⟨(R (R Z2395 u106 106) u109 109),Z6780,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3382,(R Z7483 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z697 78),Z4729,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1750,Z5733,Z1750,Z1750⟩,⟨Z2634,(R (R Z6931 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3677,(R Z7679 u47 47),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3966,(R Z7843 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5226 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),Z6154,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2895 120),(R Z7179 u31 31),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z281,Z4290,Z281,Z281⟩,⟨Z1326,(R Z5396 u109 109),Z1326,Z1326⟩,⟨(R Z2212 u47 47),Z6550,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7340 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1500,(R Z5564 u109 109),Z1500,Z1500⟩,⟨(R (R Z2475 u47 47) u64 64),Z6821,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3493,Z7515,Z3493,Z3493⟩⟩,⟨⟨Z758,(R Z5083 u86 86),Z758,Z758⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨(R u120 Z2693 120),(R (R Z6981 u64 64) u128 128),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3719,(R Z7720 u47 47),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,(R Z5266 u87 87),Z1090,Z1090⟩,⟨Z2025,Z6270,Z2025,Z2025⟩,⟨(R u57 Z2921 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4324,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1368,(R Z5446 u109 109),Z1368,Z1368⟩,⟨(R Z2241 u123 123),(R Z6642 u47 47),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3208 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4624 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1592,Z5658,Z1592,Z1592⟩,⟨(R Z2504 u128 128),(R (R (R Z6855 u31 31) u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3566,(R (R Z7563 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z869,(R Z5110 u86 86),Z869,Z869⟩,⟨(R u68 Z1848 68),Z5842,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2727 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3762,(R Z7760 u47 47),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4208 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1196 32),Z5315,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2060,Z6342,Z2060,Z2060⟩,⟨Z2946,(R (R Z7262 u31 31) u47 47),Z2946,Z2946⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨(R u32 Z1400 32),(R Z5483 u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2321 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3335,(R (R Z7458 u31 31) u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z681 78),Z4671,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u1 Z1663 1),Z5691,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6895,Z2585,Z2585⟩,⟨Z3613,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R Z916 u86 86),(R Z5147 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1891 53),Z6006,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),(R Z7050 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3803,(R (R (R Z7790 u31 31) u64 64) u128 128),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,Z7823,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5194 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1966,(R (R Z6100 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4268,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,(R Z5365 u109 109),Z1299,Z1299⟩,⟨(R u42 Z2147 42),Z6478,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u124 Z3093 124),(R (R Z7292 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4496,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z5535,Z1476,Z1476⟩,⟨Z2444,Z6786,Z2444,Z2444⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z5057 u86 86) u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1763 u106 106),Z5742,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2649,Z6940,Z2649,Z2649⟩,⟨Z3686,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4128 u86 86),(R (R Z7851 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5230 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,Z6174,Z2005,Z2005⟩,⟨(R u120 Z2904 120),Z7184,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z304,Z4294,Z304,Z304⟩,⟨Z1335,Z5403,Z1335,Z1335⟩,⟨Z2219,(R (R Z6566 u64 64) u128 128),Z2219,Z2219⟩,⟨Z3175,(R (R Z7361 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u4 Z555 4),Z4548,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1505,Z5570,Z1505,Z1505⟩,⟨Z2481,(R Z6826 u47 47),Z2481,Z2481⟩,⟨Z3527,Z7525,Z3527,Z3527⟩⟩,⟨⟨(R u78 Z799 78),(R Z5090 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1817,(R Z5817 u109 109),Z1817,Z1817⟩,⟨(R u120 Z2699 120),Z6997,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3726,(R (R Z7729 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4181 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z5285 u87 87) u109 109),Z1100,Z1100⟩,⟨Z2029,(R (R Z6290 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u57 Z2928 57),(R Z7235 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4350,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,Z5453,Z1373,Z1373⟩,⟨(R u42 Z2255 42),(R Z6662 u47 47),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4632 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5673,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6871 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,(R Z7579 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z885,(R Z5129 u86 86),Z885,Z885⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z7027,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3778,(R (R Z7765 u64 64) u128 128),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4221 u87 87) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),Z5325,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2068 120),Z6358,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7268,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1423,Z5492,Z1423,Z1423⟩,⟨Z2351,(R (R Z6730 u64 64) u128 128),Z2351,Z2351⟩,⟨Z3351,Z7464,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z685 78),Z4676,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),Z5700,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6908 u31 31),Z2602,Z2602⟩,⟨Z3619,(R Z7649 u47 47),Z3619,Z3619⟩⟩,⟨⟨Z935,(R Z5164 u86 86),Z935,Z935⟩,⟨(R u117 Z1909 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z7074,Z2753,Z2753⟩,⟨Z3823,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z5207 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7155 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z228,Z4280,Z228,Z228⟩,⟨Z1310,(R Z5382 u109 109),Z1310,Z1310⟩,⟨(R u42 Z2155 42),(R (R Z6490 u64 64) u128 128),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7301,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨Z517,Z4509,Z517,Z517⟩,⟨Z1484,Z5541,Z1484,Z1484⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6792 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5071 u86 86) u87 87),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1787,(R Z5790 u109 109),Z1787,Z1787⟩,⟨(R Z2665 u123 123),Z6946,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3696,(R (R Z7696 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4144 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5249 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z6214,Z2010,Z2010⟩,⟨(R (R u120 Z2909 120) u128 128),Z7192,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4307,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1339,Z5411,Z1339,Z1339⟩,⟨Z2226,(R (R Z6592 u31 31) u47 47),Z2226,Z2226⟩,⟨(R Z3182 u64 64),Z7373,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4592 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1513 32),Z5576,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2487,Z6835,Z2487,Z2487⟩,⟨Z3534,(R (R Z7530 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z833,(R Z5095 u86 86),Z833,Z833⟩,⟨(R u4 Z1827 4),(R Z5823 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7003 u31 31),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,⟨Z3735,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4185 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1153 u31 31),(R (R Z5291 u87 87) u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2039,Z6306,Z2039,Z2039⟩,⟨(R u121 Z2933 121),Z7250,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4366,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R u124 Z2278 124),(R Z6678 u47 47),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3257,Z7447,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z615 15),(R Z4648 u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1620 32),Z5679,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6878 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3579,(R (R Z7596 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨Z890,(R Z5133 u86 86),Z890,Z890⟩,⟨(R u68 Z1863 68),Z5954,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3787,(R Z7772 u31 31),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4228 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1265 121),Z5334,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2076 120),Z6386,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7275 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4419,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1435 124),Z5501,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u42 Z2359 42),Z6749,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3357,(R Z7471 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z689 78),Z4690,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z5718,Z1706,Z1706⟩,⟨Z2609,Z6913,Z2609,Z2609⟩,⟨Z3641,Z7661,Z3641,Z3641⟩⟩,⟨⟨Z958,(R (R Z5170 u86 86) u109 109),Z958,Z958⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u53 Z2761 53),(R Z7079 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3837,(R (R Z7802 u64 64) u128 128),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7837 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5216 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,(R Z6134 u31 31),Z1976,Z1976⟩,⟨(R u117 Z2844 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4285,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1316,(R Z5390 u109 109),Z1316,Z1316⟩,⟨(R u42 Z2161 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7306 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4520,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1496,Z5557,Z1496,Z1496⟩,⟨Z2465,Z6801,Z2465,Z2465⟩,⟨Z3467,Z7507,Z3467,Z3467⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5079 u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1799,Z5796,Z1799,Z1799⟩,⟨(R Z2689 u56 56),(R Z6968 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3712,Z7708,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4158 u86 86) u109 109),Z88,Z88⟩,⟨Z1082,(R Z5256 u87 87),Z1082,Z1082⟩,⟨Z2021,(R (R Z6230 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u57 Z2916 57),Z7197,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4311,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨(R Z2236 u123 123),(R (R Z6626 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3204,(R (R Z7394 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z577 68),Z4613,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1533,Z5654,Z1533,Z1533⟩,⟨Z2495,Z6844,Z2495,Z2495⟩,⟨Z3540,(R (R Z7545 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z849 65),(R Z5103 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5831 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2723 53),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3741,(R (R Z7753 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4190 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1184 32),(R Z5301 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2055 u56 56),Z6326,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2942 121),(R Z7257 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4388,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1393 u123 123),Z5476,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2316 u47 47),Z6694,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3317,(R Z7453 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z633 78),Z4656,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5685 u109 109),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2576,Z6885,Z2576,Z2576⟩,⟨Z3593,(R (R Z7611 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5140 u86 86) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1874 53),Z5982,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z7038,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3797,(R Z7783 u31 31),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4246 u87 87),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1274 121),Z5352,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6422,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2981 121),(R Z7280 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z5523,Z1464,Z1464⟩,⟨Z2388,Z6759,Z2388,Z2388⟩,⟨Z3375,(R (R Z7478 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z693 78),Z4703,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u42 Z1729 42),(R Z5727 u109 109),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2621,Z6924,Z2621,Z2621⟩,⟨Z3651,(R (R Z7672 u64 64) u128 128),Z3651,Z3651⟩⟩,⟨⟨(R Z968 u87 87),(R Z5176 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1942,Z6058,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7091,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3854,(R (R Z7807 u64 64) u128 128),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R (R Z7814 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z5185 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,(R Z6090 u47 47),Z1961,Z1961⟩,⟨Z2806,(R Z7134 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),Z4256,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1282,Z5358,Z1282,Z1282⟩,⟨(R (R Z2131 u106 106) u109 109),Z6462,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3014 57),Z7288,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4490,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1473 u31 31),Z5530,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2432,Z6783,Z2432,Z2432⟩,⟨Z3412,Z7484,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z698 78),Z4730,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1760 u106 106),Z5736,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,Z6932,Z2635,Z2635⟩,⟨Z3682,(R (R Z7681 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3967,(R (R Z7845 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5227 u87 87) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),Z6162,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u120 Z2897 120),Z7180,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u15 Z290 15),Z4291,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1328,Z5397,Z1328,Z1328⟩,⟨(R Z2215 u47 47),Z6554,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7342 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4536,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1501 32),(R Z5565 u109 109),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6823,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3495,Z7518,Z3495,Z3495⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5086 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1814,Z5806,Z1814,Z1814⟩,⟨(R u124 Z2694 124),Z6988,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3721,(R Z7724 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R (R Z5277 u87 87) u109 109),Z1093,Z1093⟩,⟨Z2026,Z6274,Z2026,Z2026⟩,⟨(R u57 Z2922 57),Z7217,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4328,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1369,Z5447,Z1369,Z1369⟩,⟨Z2242,(R (R Z6650 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3209,Z7419,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z587 68),(R Z4626 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5661,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2505 u128 128),(R Z6860 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3568,(R (R Z7566 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z873,(R Z5113 u86 86),Z873,Z873⟩,⟨(R u68 Z1851 68),Z5845,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3763,(R (R Z7762 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4210 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1205 u56 56),(R Z5319 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2062 120),(R (R Z6346 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2951 57),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1405 32),(R Z5486 u109 109),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2348,(R (R Z6710 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3337,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z682 78),Z4672,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1680,Z5692,Z1680,Z1680⟩,⟨Z2598,(R Z6898 u47 47),Z2598,Z2598⟩,⟨Z3614,Z7639,Z3614,Z3614⟩⟩,⟨⟨Z917,(R (R Z5157 u86 86) u109 109),Z917,Z917⟩,⟨(R u117 Z1900 117),Z6010,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3806,(R (R Z7791 u31 31) u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7824 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5196 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1967,Z6102,Z1967,Z1967⟩,⟨(R u53 Z2820 53),Z7148,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4270,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,Z5366,Z1300,Z1300⟩,⟨(R u42 Z2149 42),(R Z6482 u47 47),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u124 Z3094 124),Z7293,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z493,Z4505,Z493,Z493⟩,⟨Z1478,Z5536,Z1478,Z1478⟩,⟨(R Z2448 u109 109),Z6787,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3422,Z7490,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5059 u86 86) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1764 u106 106),Z5745,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2660 u123 123),Z6942,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3690,(R (R Z7687 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4134 u86 86),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5233 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,Z6182,Z2007,Z2007⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7185 u47 47),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4296,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1336,Z5406,Z1336,Z1336⟩,⟨Z2220,(R (R Z6567 u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z3179 u64 64),(R Z7366 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4549,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,Z5571,Z1507,Z1507⟩,⟨Z2482,(R (R Z6828 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3528,Z7526,Z3528,Z3528⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5091 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1818,(R Z5818 u109 109),Z1818,Z1818⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z6998 u47 47),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,⟨Z3727,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4182 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R (R Z5286 u87 87) u109 109),Z1101,Z1101⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4361,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1375,(R Z5456 u109 109),Z1375,Z1375⟩,⟨(R Z2267 u60 60),(R (R Z6669 u64 64) u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7440,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z599,(R Z4641 u109 109),Z599,Z599⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5674,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6873 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,Z7580,Z3575,Z3575⟩⟩,⟨⟨Z887,(R (R Z5130 u86 86) u109 109),Z887,Z887⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z7028 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3780,(R Z7766 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4222 u87 87) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),Z5328,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2070 120),Z6362,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2955 57),(R Z7269 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1424 124),Z5494,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u42 Z2353 42),Z6734,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3352,(R Z7465 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z686 78),Z4685,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),Z5701,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2606,Z6909,Z2606,Z2606⟩,⟨Z3620,(R (R Z7651 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z941,(R (R Z5165 u86 86) u109 109),Z941,Z941⟩,⟨(R u117 Z1913 117),Z6030,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z7076,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3830,Z7797,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7834 u47 47),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5210 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,Z6122,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7160 u47 47),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4282 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1312,Z5383,Z1312,Z1312⟩,⟨(R u42 Z2156 42),(R (R Z6492 u64 64) u128 128),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7302,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨Z529,Z4510,Z529,Z529⟩,⟨Z1485,(R Z5551 u109 109),Z1485,Z1485⟩,⟨(R Z2452 u79 79),Z6793,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3430,(R (R Z7500 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u15 Z707 15),(R Z5073 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1789,(R Z5791 u109 109),Z1789,Z1789⟩,⟨Z2666,Z6947,Z2666,Z2666⟩,⟨Z3707,(R (R Z7702 u31 31) u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4145 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5250 u87 87) u109 109),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2011,Z6218,Z2011,Z2011⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z7193 u31 31),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4308,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1340,Z5417,Z1340,Z1340⟩,⟨Z2228,(R (R (R Z6598 u31 31) u64 64) u128 128),Z2228,Z2228⟩,⟨Z3183,Z7384,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z564 4),Z4596,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1515 32),Z5579,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2489,(R Z6836 u47 47),Z2489,Z2489⟩,⟨Z3536,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z840 65),(R Z5096 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z5826 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7004 u31 31),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,⟨Z3737,Z7744,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4186 u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1154 u31 31),(R Z5292 u87 87),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2045,Z6310,Z2045,Z2045⟩,⟨(R u121 Z2934 121),Z7253,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4374,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1389 u123 123),(R Z5473 u109 109),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u124 Z2285 124),Z6682,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7449,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z618,Z4650,Z618,Z618⟩,⟨(R u32 Z1623 32),(R Z5680 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6880 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3585,(R Z7597 u31 31),Z3585,Z3585⟩⟩,⟨⟨Z892,(R Z5136 u86 86),Z892,Z892⟩,⟨(R u68 Z1864 68),Z5958,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3789,(R (R Z7773 u31 31) u47 47),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z175,(R Z4230 u87 87),Z175,Z175⟩,⟨(R u121 Z1268 121),Z5335,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z6394,Z2078,Z2078⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7277 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4420,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1436 124),Z5502,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u42 Z2360 42),(R Z6755 u31 31),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3359,(R (R Z7473 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z690 78),Z4692,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨Z2610,(R Z6914 u47 47),Z2610,Z2610⟩,⟨Z3642,Z7663,Z3642,Z3642⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5171 u86 86) u109 109),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1935,Z6046,Z1935,Z1935⟩,⟨(R u53 Z2762 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3839,Z7803,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,Z7838,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5220 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R Z7167 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4286,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1317,(R Z5391 u109 109),Z1317,Z1317⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7317 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z543,(R Z4524 u109 109),Z543,Z543⟩,⟨Z1497,(R Z5559 u109 109),Z1497,Z1497⟩,⟨Z2467,(R Z6803 u47 47),Z2467,Z2467⟩,⟨Z3477,Z7508,Z3477,Z3477⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5080 u86 86) u109 109),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1802,Z5800,Z1802,Z1802⟩,⟨(R Z2690 u60 60),(R (R Z6970 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3713,(R (R Z7711 u64 64) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4159 u86 86) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,(R Z5257 u87 87),Z1084,Z1084⟩,⟨Z2022,Z6234,Z2022,Z2022⟩,⟨(R u57 Z2917 57),Z7198,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4312,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1361,Z5429,Z1361,Z1361⟩,⟨(R Z2238 u123 123),Z6630,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3205 u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4614,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1536 78),(R Z5655 u109 109),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2498,(R Z6845 u47 47),Z2498,Z2498⟩,⟨Z3543,(R (R Z7551 u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5107 u86 86) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5837 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),Z7011,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3756,(R Z7756 u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4194 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1185,(R Z5302 u87 87),Z1185,Z1185⟩,⟨(R Z2056 u56 56),Z6330,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2943 121),(R Z7259 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4392 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5479,Z1394,Z1394⟩,⟨(R Z2318 u47 47),(R (R Z6697 u64 64) u128 128),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3319,(R Z7455 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4666,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5686 u109 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2581,Z6886,Z2581,Z2581⟩,⟨Z3594,(R (R Z7617 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R Z913 u86 86),(R Z5141 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1879 53),Z5990,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),(R Z7044 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3799,(R (R Z7784 u31 31) u47 47),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4248 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1276 121),Z5354,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),(R (R Z7282 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z436,(R Z4484 u109 109),Z436,Z436⟩,⟨(R Z1469 u31 31),(R Z5524 u109 109),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2389 78),Z6760,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3376,Z7479,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z694 78),Z4704,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1735,(R Z5730 u109 109),Z1735,Z1735⟩,⟨Z2622,Z6925,Z2622,Z2622⟩,⟨Z3671,Z7674,Z3671,Z3671⟩⟩,⟨⟨(R Z969 u87 87),(R Z5177 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1945,Z6062,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7093,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3861,(R Z7809 u47 47),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R (R Z7817 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z5186 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6094,Z1963,Z1963⟩,⟨(R u53 Z2817 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4258,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1288,Z5361,Z1288,Z1288⟩,⟨(R u42 Z2143 42),Z6470,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z3015 57),(R (R Z7289 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4492,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1474,Z5531,Z1474,Z1474⟩,⟨Z2433,(R Z6784 u31 31),Z2433,Z2433⟩,⟨Z3413,(R (R Z7485 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z699 78),Z4731,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1761,Z5737,Z1761,Z1761⟩,⟨Z2639,(R Z6937 u31 31),Z2639,Z2639⟩,⟨Z3683,(R Z7682 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u86 86) u87 87),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5228 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),(R (R Z6166 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 Z2898 120),Z7181,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z297,Z4292,Z297,Z297⟩,⟨Z1329,Z5401,Z1329,Z1329⟩,⟨Z2216,Z6562,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7349,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4545,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1502 32),Z5566,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6824,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5087 u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1815,Z5809,Z1815,Z1815⟩,⟨(R u124 (R u120 Z2697 120) 124),(R Z6989 u47 47),(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,⟨Z3722,(R (R Z7726 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4169 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,(R Z5280 u87 87),Z1095,Z1095⟩,⟨Z2027,Z6278,Z2027,Z2027⟩,⟨(R u57 Z2926 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4344,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1370,Z5448,Z1370,Z1370⟩,⟨(R u42 Z2243 42),Z6654,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3211,(R (R Z7422 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z589 68),(R Z4628 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5662,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2506 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3569,Z7574,Z3569,Z3569⟩⟩,⟨⟨Z879,(R Z5114 u86 86),Z879,Z879⟩,⟨(R u68 Z1853 68),Z5846,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),Z7022,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3775,(R Z7763 u47 47),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4212 u87 87),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5320,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u120 Z2064 120),(R (R Z6348 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7266,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4402,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1406 32),(R Z5487 u109 109),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u42 Z2349 42),(R Z6722 u31 31),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3339,Z7462,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z683 78),Z4673,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1689 65),Z5696,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,(R (R Z6900 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3615,(R (R Z7642 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z926,(R Z5159 u86 86),Z926,Z926⟩,⟨(R u117 Z1903 117),Z6014,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z7053,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3808,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R Z7827 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R (R Z5200 u87 87) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,Z6110,Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R Z7149 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4272,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,Z5371,Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z6486,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3098 124),(R Z7298 u31 31),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u15 Z500 15),Z4506,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1479,Z5537,Z1479,Z1479⟩,⟨(R (R Z2449 u79 79) u109 109),Z6789,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3424,(R Z7492 u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z5065 u86 86) u87 87) u109 109),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R Z2661 u123 123),(R Z6943 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3691,Z7693,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5234 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2008,Z6194,Z2008,Z2008⟩,⟨(R (R u120 Z2907 120) u128 128),(R (R Z7187 u64 64) u128 128),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z4305,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1337,Z5407,Z1337,Z1337⟩,⟨Z2222,(R (R Z6568 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3180 u64 64),(R (R Z7367 u31 31) u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4551,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1509,Z5572,Z1509,Z1509⟩,⟨Z2484,Z6831,Z2484,Z2484⟩,⟨Z3530,Z7527,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z5093 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R Z5821 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2706 124),(R (R Z7000 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3729,(R (R Z7732 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4183 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R (R Z5287 u87 87) u109 109),Z1135,Z1135⟩,⟨Z2032,Z6298,Z2032,Z2032⟩,⟨(R u121 Z2931 121),Z7244,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4362,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1379,Z5457,Z1379,Z1379⟩,⟨(R u124 Z2274 124),(R (R Z6670 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7443 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4642 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u32 Z1617 32),Z5675,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6875 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,Z7586,Z3577,Z3577⟩⟩,⟨⟨Z888,(R Z5131 u86 86),Z888,Z888⟩,⟨(R u68 Z1860 68),Z5862,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3782,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4224 u87 87) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1244 57),(R Z5332 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2072 120),Z6370,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R Z7271 u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4417,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1429 124),Z5497,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u42 Z2354 42),Z6744,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3353,(R (R Z7467 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z687 78),Z4686,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1700 65),Z5707,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,Z6910,Z2607,Z2607⟩,⟨Z3627,(R (R Z7657 u31 31) u47 47),Z3627,Z3627⟩⟩,⟨⟨Z942,(R (R Z5166 u86 86) u109 109),Z942,Z942⟩,⟨(R Z1919 u109 109),Z6034,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2759 53),Z7077,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3833,(R Z7800 u47 47),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,Z7835,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z5213 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z6126,Z1974,Z1974⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7162 u64 64) u128 128),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4283 u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1313,Z5388,Z1313,Z1313⟩,⟨(R u42 Z2157 42),Z6494,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7303,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z535,Z4511,Z535,Z535⟩,⟨Z1487,Z5552,Z1487,Z1487⟩,⟨(R (R Z2453 u79 79) u109 109),Z6798,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3462,Z7502,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z710 15),(R Z5074 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1796,(R Z5794 u109 109),Z1796,Z1796⟩,⟨Z2669,Z6951,Z2669,Z2669⟩,⟨Z3708,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4148 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1078,(R Z5251 u87 87),Z1078,Z1078⟩,⟨Z2012,(R Z6222 u47 47),Z2012,Z2012⟩,⟨(R (R u120 Z2911 120) u128 128),Z7194,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z334,Z4309,Z334,Z334⟩,⟨Z1341,(R Z5423 u109 109),Z1341,Z1341⟩,⟨Z2230,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2230,Z2230⟩,⟨(R Z3184 u64 64),(R Z7389 u47 47),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4598,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z5580,Z1518,Z1518⟩,⟨Z2491,Z6842,Z2491,Z2491⟩,⟨Z3538,Z7542,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z843 65),(R Z5100 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R Z5827 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R Z7005 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3738,(R Z7745 u47 47),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4187 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1155 u31 31),(R Z5296 u87 87),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2052,Z6318,Z2052,Z2052⟩,⟨(R u121 Z2939 121),(R Z7254 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4376,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1390 u123 123),Z5474,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u124 Z2287 124),(R (R Z6686 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7450 u47 47),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z619,Z4652,Z619,Z619⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5681 u109 109),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R (R (R Z7604 u31 31) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z899,(R Z5137 u86 86),Z899,Z899⟩,⟨Z1865,Z5970,Z1865,Z1865⟩,⟨(R u117 Z2740 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3791,(R (R Z7779 u31 31) u47 47),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4232 u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),Z5338,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R Z6398 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7278,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4472,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1441 u96 96),Z5508,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2362,Z6756,Z2362,Z2362⟩,⟨Z3372,Z7475,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z691 78),Z4701,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u42 Z1720 42),(R Z5725 u109 109),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2611,(R (R Z6916 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3644,(R (R Z7666 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R Z966 u87 87),(R Z5172 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z7082,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3840,(R Z7805 u47 47),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3910,(R (R Z7839 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R Z5223 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u120 Z2891 120),(R (R Z7169 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z269 78),Z4287,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1319,(R Z5392 u109 109),Z1319,Z1319⟩,⟨Z2198,Z6542,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7331 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4528,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1498,(R Z5560 u109 109),Z1498,Z1498⟩,⟨Z2469,(R (R Z6805 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3489,(R Z7509 u47 47),Z3489,Z3489⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5081 u86 86),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1805,Z5801,Z1805,Z1805⟩,⟨(R (R Z2691 u56 56) u60 60),Z6978,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3715,(R Z7715 u47 47),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z5261 u87 87),Z1087,Z1087⟩,⟨Z2023,Z6246,Z2023,Z2023⟩,⟨(R u57 Z2918 57),(R Z7199 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4314,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),Z5443,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2239 u123 123),Z6634,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3206 u128 128),Z7403,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4616,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1545 78),Z5656,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2501 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3550,(R (R Z7556 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z859,(R Z5108 u86 86),Z859,Z859⟩,⟨(R u4 Z1837 4),Z5838,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z7012,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3758,(R (R Z7758 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4198 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1187 32),(R Z5305 u87 87),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2058,Z6334,Z2058,Z2058⟩,⟨(R u121 Z2944 121),(R Z7260 u31 31),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4393,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),(R Z5481 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2319 u47 47),(R (R Z6698 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3321,(R Z7456 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z679 78),Z4668,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5687,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2582,Z6887,Z2582,Z2582⟩,⟨Z3595,(R (R Z7622 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z914,(R Z5142 u86 86),Z914,Z914⟩,⟨(R u53 Z1885 53),Z5998,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z7047,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3800,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4250 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),(R Z5355 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z6434,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R Z7284 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z440,Z4485,Z440,Z440⟩,⟨(R Z1470 u31 31),Z5525,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u78 Z2390 78),Z6775,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3378,(R Z7480 u47 47),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z695 78),Z4706,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1741,(R Z5731 u109 109),Z1741,Z1741⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,⟨Z3674,(R Z7675 u47 47),Z3674,Z3674⟩⟩,⟨⟨Z970,(R Z5178 u86 86),Z970,Z970⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R u117 Z2784 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3866,Z7810,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R (R Z7822 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z5192 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1965,(R (R Z6098 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2818 53),(R (R Z7142 u31 31) u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4266,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1296,Z5362,Z1296,Z1296⟩,⟨(R u42 Z2145 42),Z6474,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z3092 124),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4493,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1475,(R Z5534 u109 109),Z1475,Z1475⟩,⟨Z2435,Z6785,Z2435,Z2435⟩,⟨Z3415,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z700 78),Z4732,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1762 u106 106),Z5741,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2645,Z6938,Z2645,Z2645⟩,⟨Z3684,(R (R Z7684 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,(R Z4126 u86 86),(R (R (R Z7850 u47 47) u64 64) u128 128),Z35⟩,⟨Z1023,(R Z5229 u87 87),Z1023,Z1023⟩,⟨Z2004,Z6170,Z2004,Z2004⟩,⟨(R u120 Z2901 120),Z7182,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u15 Z301 15),Z4293,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1330,Z5402,Z1330,Z1330⟩,⟨Z2217,(R (R Z6565 u64 64) u128 128),Z2217,Z2217⟩,⟨Z3158,(R Z7359 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z554 4),Z4546,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),Z5567,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6825,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3505,(R (R Z7521 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z797 78),(R Z5088 u86 86),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨(R u120 Z2698 120),(R (R Z6991 u64 64) u128 128),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3724,(R Z7727 u47 47),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4170 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z5283 u87 87),Z1098,Z1098⟩,⟨Z2028,Z6286,Z2028,Z2028⟩,⟨(R u57 Z2927 57),Z7234,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4346,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,Z5452,Z1372,Z1372⟩,⟨(R u42 Z2253 42),Z6658,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7430,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4629 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5672 u109 109),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6868 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R (R Z7577 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z882,(R Z5127 u86 86),Z882,Z882⟩,⟨(R u68 Z1854 68),Z5852,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3776,Z7764,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4220 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨(R u120 Z2066 120),Z6350,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2953 57),Z7267,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1418 u60 60),Z5488,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2350,Z6727,Z2350,Z2350⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z684 78),Z4674,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1692 65),Z5697,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6902,Z2601,Z2601⟩,⟨Z3617,Z7647,Z3617,Z3617⟩⟩,⟨⟨Z930,(R Z5163 u86 86),Z930,Z930⟩,⟨(R u117 Z1907 117),(R Z6018 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7073 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3809,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R (R Z7829 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5206 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,Z6114,Z1971,Z1971⟩,⟨(R u53 Z2822 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,Z4278,Z225,Z225⟩,⟨Z1305,Z5372,Z1305,Z1305⟩,⟨(R u42 Z2154 42),(R (R Z6489 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7299,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u15 Z512 15),Z4508,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨(R (R Z2450 u79 79) u109 109),Z6791,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3425,Z7493,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z5067 u86 86) u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1782,(R Z5789 u109 109),Z1782,Z1782⟩,⟨(R Z2663 u123 123),(R (R Z6945 u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3692,Z7695,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5247 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,Z6206,Z2009,Z2009⟩,⟨(R u120 Z2908 120),Z7188,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z330 u87 87),Z4306,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1338,Z5410,Z1338,Z1338⟩,⟨Z2224,(R Z6582 u31 31),Z2224,Z2224⟩,⟨(R Z3181 u64 64),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4552,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1511 32),Z5575,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2485,Z6833,Z2485,Z2485⟩,⟨Z3531,(R Z7528 u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5094 u86 86) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1825 4),(R Z5822 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2707 124),(R Z7001 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3733,(R (R Z7738 u31 31) u47 47),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4184 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1151 u31 31),(R (R Z5290 u87 87) u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2034,Z6302,Z2034,Z2034⟩,⟨(R u121 Z2932 121),(R (R Z7247 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4363,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1381,Z5458,Z1381,Z1381⟩,⟨(R u124 Z2276 124),Z6674,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3237 u31 31) u47 47),Z7445,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4644 u109 109),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1618 32),Z5678,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6877 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3578,(R (R Z7587 u64 64) u128 128),Z3578,Z3578⟩⟩,⟨⟨Z889,(R Z5132 u86 86),Z889,Z889⟩,⟨(R u68 Z1862 68),Z5868,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z7031 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3786,(R (R Z7768 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4226 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z5333,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2073 120),Z6378,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7274,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u124 Z1430 124),Z5498,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2356,(R Z6745 u47 47),Z2356,Z2356⟩,⟨Z3355,Z7470,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z688 78),Z4688,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1703 65),(R Z5717 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6911,Z2608,Z2608⟩,⟨Z3635,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3635,Z3635⟩⟩,⟨⟨Z952,(R (R Z5167 u86 86) u109 109),Z952,Z952⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨(R u53 Z2760 53),Z7078,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3835,Z7801,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R (R Z7836 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5214 u87 87) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z6130,Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z7164 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4284 u109 109),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1315,Z5389,Z1315,Z1315⟩,⟨(R u42 Z2160 42),Z6526,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7304 u47 47),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4512,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1495,Z5554,Z1495,Z1495⟩,⟨Z2454,Z6800,Z2454,Z2454⟩,⟨Z3465,Z7504,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z716 15),(R Z5076 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1797,(R Z5795 u109 109),Z1797,Z1797⟩,⟨Z2670,(R (R Z6958 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3710,Z7706,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4157 u86 86) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,(R Z5253 u87 87),Z1079,Z1079⟩,⟨Z2013,Z6226,Z2013,Z2013⟩,⟨(R u57 Z2914 57),Z7196,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4310,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1349,Z5424,Z1349,Z1349⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨Z3203,(R Z7392 u47 47),Z3203,Z3203⟩⟩,⟨⟨(R u68 Z574 68),Z4600,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1532 78),Z5586,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2493,Z6843,Z2493,Z2493⟩,⟨Z3539,Z7544,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z845 65),(R Z5101 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5830 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R (R Z7006 u31 31) u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3739,(R (R Z7747 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4188 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R Z5297 u87 87),Z1182,Z1182⟩,⟨(R Z2053 u56 56),Z6322,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z7256 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4380,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1391 u123 123),Z5475,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2290 u106 106),(R Z6690 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7452 u64 64) u128 128),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4653,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5682 u109 109),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2560,Z6884,Z2560,Z2560⟩,⟨Z3591,Z7608,Z3591,Z3591⟩⟩,⟨⟨Z905,(R Z5139 u86 86),Z905,Z905⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R u117 Z2741 117),Z7037,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3792,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4234 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),Z5339,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6410,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2979 121),Z7279,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4477,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5521,Z1447,Z1447⟩,⟨(R u42 Z2365 42),Z6758,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3373,(R Z7476 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z692 78),Z4702,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u42 Z1726 42),(R Z5726 u109 109),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2613,(R Z6923 u31 31),Z2613,Z2613⟩,⟨Z3649,(R Z7670 u47 47),Z3649,Z3649⟩⟩,⟨⟨Z967,(R Z5173 u86 86),Z967,Z967⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7088,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3841,Z7806,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5224 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,Z6150,Z1990,Z1990⟩,⟨(R u120 Z2892 120),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z277 u86 86),Z4288,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1320,(R Z5395 u109 109),Z1320,Z1320⟩,⟨(R Z2210 u47 47),Z6546,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7339,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4530,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1499,(R Z5561 u109 109),Z1499,Z1499⟩,⟨Z2472,Z6808,Z2472,Z2472⟩,⟨Z3491,(R (R Z7511 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5082 u86 86),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1808,Z5802,Z1808,Z1808⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6979 u47 47),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3718,Z7719,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4162 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,(R Z5263 u87 87),Z1088,Z1088⟩,⟨Z2024,Z6254,Z2024,Z2024⟩,⟨(R u57 Z2920 57),Z7200,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4322,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),Z5445,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2240 u123 123),Z6638,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3207 u128 128),Z7404,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4620,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5657,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2503 u128 128),(R Z6852 u31 31),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3563,Z7559,Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z5109 u86 86),Z864,Z864⟩,⟨(R u4 Z1838 4),Z5841,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),(R Z7013 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3759,Z7759,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4206 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1193 32),(R Z5312 u87 87),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u120 Z2059 120),(R Z6338 u47 47),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7261 u31 31),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z384,Z4396,Z384,Z384⟩,⟨(R u32 Z1399 32),(R Z5482 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2320,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2320,Z2320⟩,⟨Z3331,(R Z7457 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z680 78),Z4669,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z5688,Z1659,Z1659⟩,⟨Z2584,(R Z6892 u31 31),Z2584,Z2584⟩,⟨Z3596,(R (R Z7629 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z915 u86 86),(R Z5146 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1888 53),Z6002,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z7048,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3801,(R (R Z7788 u31 31) u47 47),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4252 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5356,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R (R Z7286 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u42 Z450 42),Z4487,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1471 u31 31),Z5526,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u78 Z2394 78),Z6779,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3380,(R (R Z7482 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z696 78),Z4708,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1744,Z5732,Z1744,Z1744⟩,⟨Z2633,Z6928,Z2633,Z2633⟩,⟨Z3675,(R (R Z7677 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z973 4),(R Z5181 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1952,Z6078,Z1952,Z1952⟩,⟨(R u117 Z2785 117),Z7124,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3868,(R (R Z7811 u64 64) u128 128),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32242 ok32242)
