import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25147 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 17046683702) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 1153025967741452302) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314385) (lf 1153035867104346182) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1646737) (lf 113258757996598) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 8855473096552094679118) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 8117396137233185439766) (lf 1761367) (lf 1761367)) (lf 13872496543862660726840)) (node (node (lf 10403111059) (lf 126452897874022) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 124807858618438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 23623073880) (lf 882806692772347960) (lf 23623073880) (lf 23623073880)) (lf 3260685)) (node (node (lf 10805747853) (lf 837765192095285294) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 1153002877862707212) (lf 13624729795) (lf 13624729795)) (node (lf 1007725) (lf 999903582021468198) (lf 1007725) (lf 1007725)) (lf 3342663))) (node (node (node (lf 1335431) (lf 119855827861534) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297806) (lf 855771900063236116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111830139851395718072385586) (lf 140753059430504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476885643) (lf 927843786880041018) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 15235022971) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1153035863883120662) (lf 118211661586583) (lf 118211661586583)) (lf 114852565098911132447113276)) (node (node (lf 1253525) (lf 1135002771930857502) (lf 1253525) (lf 1253525)) (node (lf 8389107765) (lf 1022424878693253158) (lf 8389107765) (lf 8389107765)) (node (lf 128108474179749) (lf 882809991307231294) (lf 128108474179749) (lf 128108474179749)) (lf 3326231)) (node (node (lf 34636696870935) (lf 8855364992568851546158) (lf 34636696870935) (lf 34636696870935)) (node (lf 98530627489893313900199942) (lf 7674674273965792755724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 140752387964976) (lf 1958059) (lf 1958059)) (lf 3359067))) (node (node (node (lf 1351813) (lf 927837189810274350) (lf 1351813) (lf 1351813)) (node (lf 846773498378748044) (lf 13825409102) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728595) (lf 8560145015501272629268) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 927820697673220230) (lf 15436144742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916265447589) (lf 1022408384810631188) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 999900282681229338) (lf 119311374549144) (lf 119311374549144)) (lf 141304358756543)) (node (node (lf 3825410069) (lf 927843783054671902) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 140749837393976) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394310) (lf 990906277968969808) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506479)) (node (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 720658413281001486) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 7674737348549831868472) (lf 7584211047) (lf 7584211047)) (lf 3457383))) (node (node (node (lf 204817) (lf 927840488345157684) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 15301804132) (lf 105015240155303) (lf 105015240155303)) (node (lf 14832787605) (lf 855771900197453846) (lf 14832787605) (lf 14832787605)) (lf 8121147479)) (node (node (lf 11879456909) (lf 1135020364855738446) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407757334) (lf 1044959918186889238) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 828753601639153702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 12550627475) (lf 1135020364117164062) (lf 12550627475) (lf 12550627475)) (node (lf 17047216314) (lf 1044959921408114758) (lf 17047216314) (lf 17047216314)) (node (lf 66527500738633) (lf 1153024869706203172) (lf 66527500738633) (lf 66527500738633)) (lf 3522875)) (node (node (lf 127005338427555) (lf 8855464075059188760628) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 1044923084010487822) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 1153035866433257532) (lf 16040911023) (lf 16040911023)) (lf 3424633)))) (node (node (node (node (lf 548871) (lf 3539327) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 117655797940278) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 1153035863346249742) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107210014928) (lf 1153042464174211142) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7379454317793767374980) (lf 126452897726518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879702697) (lf 9298140915524447191126) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419557713788950) (lf 7674692293861860409366) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1007707)) (node (node (lf 14161240211) (lf 1135039056553410672) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 15235530912) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 990893083829436472) (lf 843875) (lf 843875)) (lf 3211535)) (node (node (lf 14832377997) (lf 95665565122606) (lf 14832377997) (lf 14832377997)) (node (lf 1613893) (lf 792721504743063564) (lf 1613893) (lf 1613893)) (node (lf 909355) (lf 140752387883046) (lf 909355) (lf 909355)) (lf 3178833))) (node (node (node (lf 1597579) (lf 131950455947294) (lf 1597579) (lf 1597579)) (node (lf 11879669925) (lf 126456320278586) (lf 11879669925) (lf 11879669925)) (node (lf 7583965263) (lf 122056529313812) (lf 7583965263) (lf 7583965263)) (lf 2007219)) (node (node (lf 147335631970308) (lf 102263507845178) (lf 147335631970308) (lf 147335631970308)) (node (lf 837768498751226002) (lf 1022407284762116108) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571270) (lf 828750302701617178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 927840484519739422) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091067) (lf 1044959919260631078) (lf 16980091067) (lf 16980091067)) (node (lf 9003056068993060733092) (lf 990896382364319806) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408159)) (node (node (lf 1288063580369010702) (lf 8855464071760653877294) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 118211393151171) (lf 8560136003903971360780) (lf 118211393151171) (lf 118211393151171)) (node (lf 1663147) (lf 7674692312553558081592) (lf 1663147) (lf 1663147)) (lf 3539291))) (node (node (node (lf 188423) (lf 95666438078510) (lf 188423) (lf 188423)) (node (lf 1062952877562298508) (lf 126458199326806) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1794259) (lf 1153040261795479572) (lf 1794259) (lf 1794259)) (lf 8389566565)) (node (node (lf 1187857) (lf 1106040) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 1044959918052671508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388745191309338) (lf 1153024869035114522) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445881521099734106334)) (node (node (lf 10805780631) (lf 13825064990) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148511) (lf 1022431477373730878) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870067985174806694) (lf 122060287508568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359031)) (node (node (lf 88255274414891845003001860) (lf 131953475846196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 1153006176531857422) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 999913478834225208) (lf 8523735143) (lf 8523735143)) (lf 3391851))) (node (node (node (lf 598057) (lf 1035926879402246196) (lf 598057) (lf 598057)) (node (lf 131404458762415) (lf 15436021862) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836757) (lf 972865490509299734) (lf 14832836757) (lf 14832836757)) (lf 8523800631)) (node (node (lf 14027202705) (lf 1035945571099918422) (lf 14027202705) (lf 14027202705)) (node (lf 3825655849) (lf 1022424877887946778) (lf 3825655849) (lf 3825655849)) (node (lf 1810651) (lf 122056932065318) (lf 1810651) (lf 1810651)) (lf 3514795)) (node (node (lf 14698373275) (lf 1035953265466703902) (lf 14698373275) (lf 14698373275)) (node (lf 4228358193) (lf 1044959922079203408) (lf 4228358193) (lf 4228358193)) (node (lf 108807751488355205487591464) (lf 1153049058962374692) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440961)) (node (node (lf 1035923583082487942) (lf 1080962874669400116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893198019) (lf 1153012773601722382) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 1153049060572987452) (lf 1974385) (lf 1974385)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 95666571690014) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 1135026961187029046) (lf 12416589993) (lf 12416589993)) (node (lf 113813078204559) (lf 1153042460416114702) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 999920077514702928) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812062219) (lf 9060679734) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 1035953266674679908) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 999903580947726358) (lf 119311441748119) (lf 119311441748119)) (lf 2056411)) (node (node (lf 1243006692703223812) (lf 139646903238776) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227824150620029082) (lf 1022408385884373028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 855787294031331388) (lf 1859747) (lf 1859747)) (lf 3227925)) (node (node (lf 14832607381) (lf 9371783754641110941742) (lf 14832607381) (lf 14832607381)) (node (lf 1459221259480481796) (lf 882793497290637324) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 109412288176133264657432618) (lf 7010609521500759752752) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 139647037456414) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12685025445) (lf 139650460008506) (lf 12685025445) (lf 12685025445)) (node (lf 12396716465226540187664) (lf 1153012774004375572) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023603)) (node (node (lf 43433863553039) (lf 1144016568860000314) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 1022425976460066828) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 936836693758705690) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884832141422)) (node (node (lf 83573018345606) (lf 102258474139678) (lf 83573018345606) (lf 83573018345606)) (node (lf 1564735) (lf 1022431476434206768) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 891820489096872004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709)) (node (node (lf 2617548835) (lf 9372080992216517935150) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1153030365653811212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 1153024871048380472) (lf 8389501029) (lf 8389501029)) (lf 3408225))) (node (node (node (lf 1237127) (lf 1144009971790233646) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 139652339056726) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1153049057888632852) (lf 14430134467) (lf 14430134467)) (lf 2072821)) (node (node (lf 3288473613) (lf 17046757502) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 124805308399638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610379350219) (lf 1153042461221421082) (lf 122610379350219) (lf 122610379350219)) (lf 9408965512754617893054)) (node (node (lf 12416393365) (lf 15435874334) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705567) (lf 1022431477776384068) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731273498665) (lf 127558248300648) (lf 57731273498665) (lf 57731273498665)) (lf 3522871)) (node (node (lf 15369412773) (lf 8486430114392524308532) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 846764700405825550) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 1153042463234687032) (lf 8523735087) (lf 8523735087)) (lf 3441009))) (node (node (node (lf 1384583) (lf 98964972961844) (lf 1384583) (lf 1384583)) (node (lf 105015105904783) (lf 139654083887216) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832672917) (lf 140748227002390) (lf 14832672917) (lf 14832672917)) (lf 17114783975)) (node (node (lf 1812111379) (lf 1135026961925505114) (lf 1812111379) (lf 1812111379)) (node (lf 94300641405253634983526424) (lf 124805576917028) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 140202699612375) (lf 855780696961564720) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 12684894363) (lf 126451891093534) (lf 12684894363) (lf 12684894363)) (node (lf 175926021685304) (lf 140752723837016) (lf 175926021685304) (lf 175926021685304)) (node (lf 1080992019110461640) (lf 7674674288259443916838) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195205)) (node (node (lf 3288670247) (lf 963872580610506806) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 7010591488410552565774) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363561) (lf 1153035866567475262) (lf 141303419363561) (lf 141303419363561)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 1089566) (lf 1204357) (lf 1204357)) (node (lf 1433771) (lf 1135032458745249846) (lf 1433771) (lf 1433771)) (node (lf 131406606491791) (lf 8559964871516177481748) (lf 131406606491791) (lf 131406606491791)) (node (lf 958515) (lf 140752388292696) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 139647037456438) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 9298240003512342544486) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 7674737329858134196246) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675347548)) (node (node (lf 12147925139) (lf 95661135872030) (lf 12147925139) (lf 12147925139)) (node (lf 1548349) (lf 1044959919126413348) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 990895282852692028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162391)) (node (node (lf 990895282853200020) (lf 11677925422) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1630279) (lf 1044923083876270092) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 1153030368069730352) (lf 1941675) (lf 1941675)) (lf 3539287))) (node (node (node (lf 303109) (lf 95666571755566) (lf 303109) (lf 303109)) (node (lf 15906349233) (lf 1026922977675739194) (lf 15906349233) (lf 15906349233)) (node (lf 1080978823360086160) (lf 1153022669609173012) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1859795)) (node (node (lf 81605370723237347941498886) (lf 14630838362) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93091568007182266614972436) (lf 1022431474152505358) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882121) (lf 1153018271965249562) (lf 66526426882121) (lf 66526426882121)) (lf 141304358953183)) (node (node (lf 1253401) (lf 8053506078) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1044959920468590648) (lf 8523341883) (lf 8523341883)) (node (lf 135805324288199) (lf 990900780410830918) (lf 135805324288199) (lf 135805324288199)) (lf 3227943)) (node (node (lf 11476983971) (lf 981883680853508148) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 140752387670028) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 999903583229427768) (lf 16980484325) (lf 16980484325)) (lf 3457381))) (node (node (node (lf 204807) (lf 837768495663366196) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169870) (lf 138553095848026) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836819) (lf 747685509140365334) (lf 14832836819) (lf 14832836819)) (lf 2007221)) (node (node (lf 10805715087) (lf 1035941173053407310) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 1022425977131155478) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 855774099891798052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249059068)) (node (node (lf 14564139161) (lf 17046683678) (lf 14564139161) (lf 14564139161)) (node (lf 69823216607263) (lf 140752723673156) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500754985) (lf 6789194542823244169252) (lf 66527500754985) (lf 66527500754985)) (lf 3359035)) (node (node (lf 88858040197222780681601030) (lf 9298122882434240004148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 936836692953399310) (lf 14027399365) (lf 14027399365)) (node (lf 16175194319) (lf 7674701321951836094524) (lf 16175194319) (lf 16175194319)) (lf 3424627))) (node (node (node (lf 1384581) (lf 1144013270325116980) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 9298122896727891165262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269854691476) (lf 7969786155846221561878) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 13872496543863466164312)) (node (node (lf 10134659219) (lf 1135032459349426276) (lf 10134659219) (lf 10134659219)) (node (lf 12416516248) (lf 124807187529788) (lf 12416516248) (lf 12416516248)) (node (lf 139652943790294) (lf 1044931881311469616) (lf 139652943790294) (lf 139652943790294)) (lf 3326217)) (node (node (lf 14832328853) (lf 98967723868206) (lf 14832328853) (lf 14832328853)) (node (lf 1597507) (lf 140753059471464) (lf 1597507) (lf 1597507)) (node (lf 1080992019110232232) (lf 7010609516003201613862) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3162439)) (node (node (lf 3825541157) (lf 14630469686) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 7010609502809062080526) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 1153049060707205182) (lf 132507057856721) (lf 132507057856721)) (lf 3506557))))) (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (node (lf 11342766245) (lf 1080977167783411766) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 1153029266276384782) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419314353) (lf 999917877820325958) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1384601) (lf 117656804573238) (lf 1384601) (lf 1384601)) (node (lf 7583703087) (lf 1035941172046774350) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587159) (lf 999900282412793878) (lf 48934106587159) (lf 48934106587159)) (lf 13872496542763149099064)) (node (node (lf 12013723795) (lf 1135033558861054054) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 124808529707088) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 23623073872) (lf 891813892027105336) (lf 23623073872) (lf 23623073872)) (lf 3293453)) (node (node (lf 12684894357) (lf 11677384750) (lf 12684894357) (lf 12684894357)) (node (lf 14161600707) (lf 720658413146783756) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 1153025969352065062) (lf 893003) (lf 893003)) (lf 3359055))) (node (node (node (lf 1597575) (lf 125353251864606) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 117660227125306) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125265038) (lf 882793497827508244) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023669)) (node (node (lf 13624369291) (lf 1080966172666970117) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 1022398488668962828) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1153042460952985622) (lf 135804653068487) (lf 135804653068487)) (lf 141304224522429)) (node (node (lf 1482901) (lf 98959670804510) (lf 1482901) (lf 1482901)) (node (lf 12685107381) (lf 1022425978204897318) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 891817190561988670) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162395)) (node (node (lf 34636696870927) (lf 9298122879135705120814) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 8560117989505461846028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 1153049059767681072) (lf 1859787) (lf 1859787)) (lf 3391835))) (node (node (node (lf 1613957) (lf 1026916381478387758) (lf 1613957) (lf 1613957)) (node (lf 1062952877965000868) (lf 138552290541646) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107619411) (lf 1153025968144105492) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 7600842263877932630150) (lf 16107217008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 1022424877485293588) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 8560117997202043240474) (lf 1794139) (lf 1794139)) (lf 140204310388959)) (node (node (lf 5972893717) (lf 963872580610506782) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 140754334187576) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 122059750637648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 55528894308389) (lf 119858847760436) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 7305586271203111387150) (lf 7047028807) (lf 7047028807)) (node (lf 8523751535) (lf 8117459206319666413624) (lf 8523751535) (lf 8523751535)) (lf 3506535))) (node (node (node (lf 335889) (lf 1026919680013271092) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 14161584277) (lf 882793497961725974) (lf 14161584277) (lf 14161584277)) (lf 8121147447)) (node (node (lf 14026940557) (lf 1144027564110495822) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 140752723296278) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 846768000148668454) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 14698111123) (lf 117655797940254) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044462) (lf 140750776721478) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500738601) (lf 1153025969217847332) (lf 66527500738601) (lf 66527500738601)) (lf 3350935)) (node (node (lf 783718705347707014) (lf 1026919679140855860) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 140748226936846) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 1153040264479834172) (lf 17114718415) (lf 17114718415)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 9060139013) (lf 155659) (lf 155659)) (node (lf 11879653541) (lf 1135024762163740726) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 999917874062229518) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014896) (lf 1153049061244076102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1138699) (lf 131950455947318) (lf 1138699) (lf 1138699)) (node (lf 11879702673) (lf 8486529212276024311894) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713690646) (lf 8560136009401529499670) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1007675)) (node (node (lf 7748434236364146507923) (lf 1144046255808168048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 127558583844968) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 122058140024888) (lf 1876195) (lf 1876195)) (lf 3244303)) (node (node (lf 14832607393) (lf 1135002771930923054) (lf 14832607393) (lf 14832607393)) (node (lf 55530236715075) (lf 828750301762093068) (lf 55530236715075) (lf 55530236715075)) (node (lf 811083) (lf 1153049059096592422) (lf 811083) (lf 811083)) (lf 3211601))) (node (node (node (lf 1335443) (lf 9060679710) (lf 1335443) (lf 1335443)) (node (lf 12685025451) (lf 131953878499386) (lf 12685025451) (lf 12685025451)) (node (lf 5436465169) (lf 1044923084413141012) (lf 5436465169) (lf 5436465169)) (lf 2056439)) (node (node (lf 1155211) (lf 102263642062906) (lf 1155211) (lf 1155211)) (node (lf 1482805) (lf 1022408384273760268) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 855771900465889306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513899808129212)) (node (node (lf 84022336846697872777953286) (lf 98964099989534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548469) (lf 140752723427366) (lf 1548469) (lf 1548469)) (node (lf 9003074083391570215076) (lf 122058542678078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789)) (node (node (lf 1288063580368977934) (lf 1026916380605972526) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 127007486173379) (lf 1153024868095590412) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224444023323630321834) (lf 8117414170323392626744) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3244381))) (node (node (node (lf 319495) (lf 95666572296238) (lf 319495) (lf 319495)) (node (lf 1062952877964951692) (lf 131955757547606) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1728707) (lf 1153042460818767892) (lf 1728707) (lf 1728707)) (lf 8389566517)) (node (node (lf 1140973581) (lf 16912523388) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 1130531059751780372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584816600607743361050) (lf 8560145018799807512602) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445881521099734106302)) (node (node (lf 12416393367) (lf 14362001438) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1044959920871243838) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 140751985180760) (lf 1908841) (lf 1908841)) (lf 3408183)) (node (node (lf 12148056227) (lf 12080578612) (lf 12148056227) (lf 12148056227)) (node (lf 5973352521) (lf 738678309348737038) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 1153035866164822072) (lf 7449927759) (lf 7449927759)) (lf 3285391))) (node (node (node (lf 79791760605869320014184452) (lf 1080962874132037637) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 138553901154406) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449541) (lf 990879889018814486) (lf 16443449541) (lf 16443449541)) (lf 7986798679)) (node (node (lf 7674638256168252850316) (lf 117656804851798) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655833) (lf 1022425977399590938) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 140748629737510) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 981886983751221386) (lf 125352379449374) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325425) (lf 140752723771472) (lf 4228325425) (lf 4228325425)) (node (lf 132506789404901) (lf 6789194543922755797030) (lf 132506789404901) (lf 132506789404901)) (lf 3522881)) (node (node (lf 1035923583015338118) (lf 1135006070466347060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 7674638246268285353998) (lf 14698537163) (lf 14698537163)) (node (lf 62129454063665) (lf 999907981678657598) (lf 62129454063665) (lf 62129454063665)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 98965106622494) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 1144034160575987766) (lf 15637815465) (lf 15637815465)) (node (lf 122609439694991) (lf 140752387686414) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818463007429755056) (lf 1153042464845299792) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9597722763) (lf 138547391594550) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 9298194966416557129828) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 8560145016600784257046) (lf 122610110881991) (lf 122610110881991)) (lf 2056379)) (node (node (lf 10182836929063844724740) (lf 1144052852743716988) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150619963546) (lf 1022424878559035428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 891816091050360892) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 14832607373) (lf 113261375242286) (lf 14832607373) (lf 14832607373)) (node (lf 13490495683) (lf 936836692819181580) (lf 13490495683) (lf 13490495683)) (node (lf 1958125) (lf 1153024870511509552) (lf 1958125) (lf 1958125)) (lf 3408215))) (node (node (node (lf 1089541) (lf 810743599364210734) (lf 1089541) (lf 1089541)) (node (lf 11879620749) (lf 9298122885732774887482) (lf 11879620749) (lf 11879620749)) (node (lf 132505178595473) (lf 1153018271562596372) (lf 132505178595473) (lf 132505178595473)) (lf 2056419)) (node (node (lf 43433863667727) (lf 13825531982) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661720085) (lf 124805308334094) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 122056529362970) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544902529086)) (node (node (lf 963853893275631750) (lf 442398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341815) (lf 140752723509296) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 936856485370658884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 11208532131) (lf 12080037940) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8117504218126684389388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 7305766438277950718008) (lf 16175177957) (lf 16175177957)) (lf 3440993))) (node (node (node (lf 1368199) (lf 1144009971924451374) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 126458467762266) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 720660612841160726) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 5435957261) (lf 963883579015348302) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930791) (lf 1022408384944848918) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 140752387784730) (lf 122610379350171) (lf 122610379350171)) (lf 141304359002353)) (node (node (lf 14563877013) (lf 16107044894) (lf 14563877013) (lf 14563877013)) (node (lf 34638307647519) (lf 1022435875822960708) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642343) (lf 17181687968) (lf 66528037642343) (lf 66528037642343)) (lf 3178809)) (node (node (lf 8412526037914533249156) (lf 8855364995867386429492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 855771899660582926) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 1044957171689521208) (lf 7449731119) (lf 7449731119)) (lf 3457393))) (node (node (node (lf 1646727) (lf 98964099989511) (lf 1646727) (lf 1646727)) (node (lf 105015105872015) (lf 16912449656) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443285653) (lf 7674593214670058078230) (lf 16443285653) (lf 16443285653)) (lf 17114783959)) (node (node (lf 3422724115) (lf 1035953267681312868) (lf 3422724115) (lf 3422724115)) (node (lf 12416614568) (lf 124805711134758) (lf 12416614568) (lf 12416614568)) (node (lf 140202699612367) (lf 936845490254381104) (lf 140202699612367) (lf 140202699612367)) (lf 3227913)) (node (node (lf 14832378011) (lf 1135033558256893982) (lf 14832378011) (lf 14832378011)) (node (lf 175926021685296) (lf 127558584352872) (lf 175926021685296) (lf 175926021685296)) (node (lf 1080992019110461608) (lf 999900283486535718) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227973)) (node (node (lf 3825541159) (lf 102262634922038) (lf 3825541159) (lf 3825541159)) (node (lf 981897982089117834) (lf 999900281875922958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419363537) (lf 999917877283455038) (lf 141303419363537) (lf 141303419363537)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 1105950) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 126451891093558) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297862) (lf 792721505279934484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 1153049062452035672) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 12483338298) (lf 10403045515) (lf 10403045515)) (node (lf 3959857203) (lf 1135033558257041510) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1153030366324899862) (lf 119311441649815) (lf 119311441649815)) (lf 14020088513050675347516)) (node (node (lf 1220755) (lf 837765192095219742) (lf 1220755) (lf 1220755)) (node (lf 4094124085) (lf 140752723410980) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076771388835266596) (lf 122058408460348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211543)) (node (node (lf 990895282853200012) (lf 138550143057966) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 56630151028807) (lf 140748226920460) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 1153035865627951152) (lf 1958115) (lf 1958115)) (lf 3178841))) (node (node (node (lf 565253) (lf 837765197262700590) (lf 565253) (lf 565253)) (node (lf 15906250893) (lf 117661569302606) (lf 15906250893) (lf 15906250893)) (node (lf 131955422773392) (lf 7674692292762348781588) (lf 131955422773392) (lf 131955422773392)) (lf 1859763)) (node (node (lf 113811198713999) (lf 15301910628) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740197) (lf 140752723230734) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495359512) (lf 6936804518712649908250) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 141304358953151)) (node (node (lf 1677910037) (lf 138546787041310) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 1130531062167699512) (lf 4228309039) (lf 4228309039)) (node (lf 128108608413863) (lf 122059079548998) (lf 128108608413863) (lf 128108608413863)) (lf 3260711)) (node (node (lf 12013854883) (lf 1135006070465806388) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1153049057351761932) (lf 1646665) (lf 1646665)) (node (lf 1941733) (lf 8560145035292481929272) (lf 1941733) (lf 1941733)) (lf 3359079))) (node (node (node (lf 335879) (lf 837768495797583924) (lf 335879) (lf 335879)) (node (lf 97318524510375) (lf 139652607492186) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352197) (lf 792721505414152214) (lf 14564352197) (lf 14564352197)) (lf 2023543)) (node (node (lf 11879456911) (lf 1080977169192976462) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 1022431474689376278) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675162) (lf 936838893184614436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304291885296)) (node (node (lf 1269787) (lf 963883575726948382) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 1022431477910601798) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 8560081973902582349860) (lf 66528037642341) (lf 66528037642341)) (lf 3391803)) (node (node (lf 88859811084653856798556166) (lf 981883682867068980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 972865489972428814) (lf 14564270277) (lf 14564270277)) (node (lf 16175194287) (lf 1153025970828460092) (lf 16175194287) (lf 16175194287)) (lf 3252619))) (node (node (node (lf 1646725) (lf 102263641554998) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 8486529207877977800782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098997070428668052) (lf 1153018271696814102) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 13872496543863466164280)) (node (node (lf 10403094675) (lf 1144039658604183652) (lf 10403094675) (lf 10403094675)) (node (lf 101716906541208) (lf 124807321747518) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943790286) (lf 140749300826160) (lf 139652943790286) (lf 139652943790286)) (lf 3178765)) (node (node (lf 12684845197) (lf 7600869301964008489006) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 720654015100207116) (lf 4765294659) (lf 4765294659)) (node (lf 1080992018976014504) (lf 8560136018197622521894) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3211591)) (node (node (lf 7046766629) (lf 16107044918) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 7674692289463813898254) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419347153) (lf 1153042464039993412) (lf 141303419347153) (lf 141303419347153)) (lf 3539325))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 113257751363638) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1153030365788028942) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 999920076843614278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1646745) (lf 119855827861558) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 9298194954321929224270) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 8560117995003019984918) (lf 48934106488855) (lf 48934106488855)) (lf 1024123)) (node (node (lf 14161207443) (lf 1135033558995271782) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 124809066578008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 23623041104) (lf 936849888300892216) (lf 23623041104) (lf 23623041104)) (lf 3326221)) (node (node (lf 14832378005) (lf 927837185984872494) (lf 14832378005) (lf 14832378005)) (node (lf 14161633475) (lf 8559964867118130970636) (lf 14161633475) (lf 14161633475)) (node (lf 892971) (lf 1153030367398641702) (lf 892971) (lf 892971)) (lf 3457359))) (node (node (node (lf 1204363) (lf 125353386082334) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092016033906830) (lf 936836693356052500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007267)) (node (node (lf 7453250302387237781643) (lf 1080966172666970119) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1022401787203895308) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 140752387751958) (lf 122609976533143) (lf 122609976533143)) (lf 9445872513900345131228)) (node (node (lf 1237015) (lf 837768490630152222) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1022431475763118118) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229092) (lf 936853186835775550) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277083)) (node (node (lf 34636696838159) (lf 9298140893534214635566) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217821732469624815622) (lf 1153022669072302092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 7010609525898806263864) (lf 1859755) (lf 1859755)) (lf 3440987))) (node (node (node (lf 1105927) (lf 1035923580867362862) (lf 1105927) (lf 1105927)) (node (lf 1062946280492531852) (lf 119861129461846) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5839151123) (lf 1153030366190682132) (lf 5839151123) (lf 5839151123)) (lf 8121131109)) (node (node (lf 927837190414786694) (lf 16107233392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702322458773) (lf 1022425976996937748) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388745191374922) (lf 1153022670011826202) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 140204310257855)) (node (node (lf 5973155865) (lf 1080966172666970142) (lf 5973155865) (lf 5973155865)) (node (lf 8523341855) (lf 1022424880169648188) (lf 8523341855) (lf 8523341855)) (node (lf 8781695141208057757862) (lf 1044949473497514064) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391797)) (node (node (lf 10773132748219717271556) (lf 125356405981236) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416069) (lf 1153003977508569102) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 999907981276004408) (lf 7584211023) (lf 7584211023)) (lf 3260777))) (node (node (node (lf 598033) (lf 1026919677798285319) (lf 598033) (lf 598033)) (node (lf 131403519221927) (lf 139653278580836) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832836805) (lf 891800697216483350) (lf 14832836805) (lf 14832836805)) (lf 8523800679)) (node (node (lf 11879587985) (lf 1026938371710943318) (lf 11879587985) (lf 11879587985)) (node (lf 3825655861) (lf 124805308432410) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 855775199403425830) (lf 8389369947) (lf 8389369947)) (lf 3293443)) (node (node (lf 12550627467) (lf 1135024762163740702) (lf 12550627467) (lf 12550627467)) (node (lf 17047216302) (lf 140752723689542) (lf 17047216302) (lf 17047216302)) (node (lf 66528037642281) (lf 1153030367264423972) (lf 66528037642281) (lf 66528037642281)) (lf 3375425)) (node (node (lf 8486285992611741450374) (lf 8855473082258443518004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1153011674090078222) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 1153042463503122492) (lf 17114718383) (lf 17114718383)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 125353386082309) (lf 286731) (lf 286731)) (node (lf 12416524453) (lf 1026940568519524406) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 1153040261392826382) (lf 122609573945487) (lf 122609573945487)) (node (lf 8892402629997261095088) (lf 999917878491414608) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1006739467) (lf 8926462006) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 9371972930014716657754) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 1153024868766679062) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072827)) (node (node (lf 1220629) (lf 138547391594616) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 17181728928) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 1044936279357980728) (lf 1892579) (lf 1892579)) (lf 3178773)) (node (node (lf 12684796045) (lf 102266258800686) (lf 12684796045) (lf 12684796045)) (node (lf 1459205866317692932) (lf 846764700271607820) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 811051) (lf 8560118009296671146032) (lf 811051) (lf 811051)) (lf 3244369))) (node (node (node (lf 1597587) (lf 138547525812254) (lf 1597587) (lf 1597587)) (node (lf 11879669901) (lf 12483231802) (lf 11879669901) (lf 11879669901)) (node (lf 7583965257) (lf 140748226986004) (lf 7583965257) (lf 7583965257)) (lf 2023651)) (node (node (lf 1187981) (lf 1135009369605242938) (lf 1187981) (lf 1187981)) (node (lf 33538930286629) (lf 1022418279878557708) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 882793498230161434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9335178535360133824700)) (node (node (lf 84023517438318590189256710) (lf 1135006070465789982) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 140754334040102) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1044939577892864062) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 10805772432) (lf 8855473078959908634670) (lf 10805772432) (lf 10805772432)) (node (lf 127008023044291) (lf 8560145011103226118156) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 999902483717783608) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 581639) (lf 1135002772535476270) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 14362280022) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1044957169273602068) (lf 1728659) (lf 1728659)) (lf 7852564533)) (node (node (lf 3288473615) (lf 16912539772) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 140752723279892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 1153025968546758682) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 9445881521099733975230)) (node (node (lf 14563877015) (lf 14630469662) (lf 14563877015) (lf 14563877015)) (node (lf 34638576082975) (lf 140754334236734) (lf 34638576082975) (lf 34638576082975)) (node (lf 62129454243941) (lf 122060555944028) (lf 62129454243941) (lf 62129454243941)) (lf 3424567)) (node (node (lf 15369281699) (lf 138550545711156) (lf 15369281699) (lf 15369281699)) (node (lf 7047094345) (lf 792721504877281294) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 999917876880801848) (lf 7449927727) (lf 7449927727)) (lf 3375473))) (node (node (node (lf 1187975) (lf 1080962875541815348) (lf 1187975) (lf 1187975)) (node (lf 105015105904807) (lf 16107110512) (lf 105015105904807) (lf 105015105904807)) (node (lf 14564237461) (lf 122056529330198) (lf 14564237461) (lf 14564237461)) (lf 7986798647)) (node (node (lf 1204243) (lf 1135024762902249558) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 1022431474957811738) (lf 8120639543) (lf 8120639543)) (node (lf 2072797) (lf 828759099197292592) (lf 2072797) (lf 2072797)) (lf 3383707)) (node (node (lf 10805797013) (lf 1135032458745249822) (lf 10805797013) (lf 10805797013)) (node (lf 4094107697) (lf 124809469689944) (lf 4094107697) (lf 4094107697)) (node (lf 132506789404841) (lf 8560081975002093977638) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 1384489) (lf 9372080995515052818484) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1153018271159943182) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 1153030369009254462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060139038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1035953265466703926) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491847) (lf 1153049057485979662) (lf 131406606491847) (lf 131406606491847)) (node (lf 974965) (lf 140752388227152) (lf 974965) (lf 974965))) (node (node (lf 10403029131) (lf 138547525812278) (lf 10403029131) (lf 10403029131)) (node (lf 1080961229026295952) (lf 9298240002412830916708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804653084887) (lf 1153025968278323222) (lf 135804653084887) (lf 135804653084887)) (lf 2072701)) (node (node (lf 1243022085866012676) (lf 1144052852877934716) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224218816401005428890) (lf 1022425978070679588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 936852087324147772) (lf 57731139018789) (lf 57731139018789)) (lf 3293461)) (node (node (lf 846764701211852940) (lf 117659421818926) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15369543875) (lf 972865489838211084) (lf 15369543875) (lf 15369543875)) (node (lf 1941731) (lf 1153025970023153712) (lf 1941731) (lf 1941731)) (lf 3424599))) (node (node (node (lf 106501) (lf 810743599498428462) (lf 106501) (lf 106501)) (node (lf 15906250917) (lf 9298140900131284402234) (lf 15906250917) (lf 15906250917)) (node (lf 131955422773448) (lf 7674674278363839266836) (lf 131955422773448) (lf 131955422773448)) (lf 2056403)) (node (node (lf 81604190059559036492267526) (lf 14362402902) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337380) (lf 1022424877082640398) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 140748227035162) (lf 1777753) (lf 1777753)) (lf 1720444884832141374)) (node (node (lf 117657945956486) (lf 113254932594718) (lf 117657945956486) (lf 117657945956486)) (node (lf 4228341807) (lf 1022424879901212728) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 1044942876427747396) (lf 131407277777095) (lf 131407277777095)) (lf 3162407)) (node (node (lf 11476967587) (lf 927840484519755828) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1153035863212032012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517101) (lf 7674701319752812838968) (lf 16980517101) (lf 16980517101)) (lf 3490145))) (node (node (node (lf 1630343) (lf 98964972421172) (lf 1630343) (lf 1630343)) (node (lf 25841409253391) (lf 131956025983066) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569923) (lf 8559982887014198624278) (lf 14698569923) (lf 14698569923)) (lf 2007269)) (node (node (lf 5436219409) (lf 981897977524863054) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 1022418280549646358) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066907) (lf 1153049058291286042) (lf 122610245066907) (lf 122610245066907)) (lf 141304291885296)) (node (node (lf 12416458905) (lf 983070) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672815) (lf 124809469526084) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243881) (lf 140753058922600) (lf 62129454243881) (lf 62129454243881)) (lf 3277113)) (node (node (lf 1368103) (lf 927840487338524724) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 882793497424855054) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 140752388030520) (lf 16175194343) (lf 16175194343)) (lf 3482023))) (node (node (node (lf 1187973) (lf 1135006071070359604) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 17046683768) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269854691524) (lf 1153012774138593302) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16577781975)) (node (node (lf 5570207763) (lf 125353252028516) (lf 5570207763) (lf 5570207763)) (node (lf 12416614552) (lf 124806382223408) (lf 12416614552) (lf 12416614552)) (node (lf 140202699579599) (lf 972874287273410608) (lf 140202699579599) (lf 140202699579599)) (lf 3260681)) (node (node (lf 10403094669) (lf 138546787581982) (lf 10403094669) (lf 10403094669)) (node (lf 175926021652528) (lf 17181728990) (lf 175926021652528) (lf 175926021652528)) (node (lf 8855486620552901755048) (lf 8560118003799113007142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260741)) (node (node (lf 7046766631) (lf 13825065014) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 8560117990604973473806) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 1153040264614051902) (lf 132507191877809) (lf 132507191877809)) (lf 3441021)))) (node (node (node (node (lf 1138823) (lf 113258757996574) (lf 1138823) (lf 1138823)) (node (lf 1532075) (lf 138546787582006) (lf 1532075) (lf 1532075)) (node (lf 8191291231262545068174) (lf 828750302298963988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974899) (lf 140752388325468) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 12482723847) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1135039055815180400) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 7969930271034297679894) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675216444)) (node (node (lf 12147925139) (lf 11677319198) (lf 12147925139) (lf 12147925139)) (node (lf 8389107771) (lf 140754334023716) (lf 8389107771) (lf 8389107771)) (node (lf 130307766132901) (lf 1044938478381236284) (lf 130307766132901) (lf 130307766132901)) (lf 3227927)) (node (node (lf 990895282853150860) (lf 8412643134799017001006) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 56630687899719) (lf 8560036924712169029644) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056431) (lf 1153040263674527792) (lf 2056431) (lf 2056431)) (lf 3211609))) (node (node (node (lf 1155205) (lf 11678031918) (lf 1155205) (lf 1155205)) (node (lf 12684927117) (lf 125358150811726) (lf 12684927117) (lf 12684927117)) (node (lf 1080978823360086160) (lf 8560136008302017871892) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1728691)) (node (node (lf 113811198697611) (lf 15301927012) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995749) (lf 140754333843470) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 7674674281662374150170) (lf 14564384969) (lf 14564384969)) (lf 141304358887647)) (node (node (lf 3825410071) (lf 139646432886814) (lf 3825410071) (lf 3825410071)) (node (lf 4228309023) (lf 140749837197368) (lf 4228309023) (lf 4228309023)) (node (lf 131407143297191) (lf 1044943975939375174) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 12013887651) (lf 102266661453876) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 720657313769357326) (lf 4899528773) (lf 4899528773)) (node (lf 2072813) (lf 1153025970560024632) (lf 2072813) (lf 2072813)) (lf 3408231))) (node (node (node (lf 598023) (lf 12080685108) (lf 598023) (lf 598023)) (node (lf 105015240155307) (lf 126459138850916) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352149) (lf 828750302433181718) (lf 14564352149) (lf 14564352149)) (lf 8523817079)) (node (node (lf 14026940559) (lf 1080977169327194190) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 1022435872735952918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 1044925284241702948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249059056)) (node (node (lf 50031738740763) (lf 1080977167783411742) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819316910) (lf 1022435875957178438) (lf 12819316910) (lf 12819316910)) (node (lf 62129454227529) (lf 1153018272636338212) (lf 62129454227529) (lf 62129454227529)) (lf 3440955)) (node (node (lf 88859811120682653817520134) (lf 9371927873127721943092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 990879888481943566) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 1153029269363392572) (lf 17114718439) (lf 17114718439)) (lf 3375481))) (node (node (node (lf 1253521) (lf 1089590) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 8855464089352839921742) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269451923604) (lf 6936804516513626652694) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 13872496543863466033208)) (node (node (lf 12013707411) (lf 1144039658738401380) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 138001461280830) (lf 1531963) (lf 1531963)) (node (lf 139652943757518) (lf 846777895753318456) (lf 139652943757518) (lf 139652943757518)) (lf 3195149)) (node (node (lf 14832328845) (lf 8043591159733843034158) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 1152999579327774732) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 1153024869840420902) (lf 909421) (lf 909421)) (lf 3227975)) (node (node (lf 3825606697) (lf 983094) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551566) (lf 8560136005003482988558) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 141303419347121) (lf 1153049061109858372) (lf 141303419347121) (lf 141303419347121)) (lf 3359103))))) (node (node (node (node (node (lf 286727) (lf 3506559) (lf 286727) (lf 286727)) (node (lf 12416524455) (lf 981902372551442486) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 8117504219226196017166) (lf 122609573945543) (lf 122609573945543)) (node (lf 141303419117745) (lf 8560280150977884684358) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1646761) (lf 125353386082358) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 9372081009808703979598) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 1153022669743390742) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1040507)) (node (node (lf 12013756563) (lf 1135039056419192944) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 124809335013468) (lf 105016045559987) (lf 105016045559987)) (node (lf 827491) (lf 972878685319921720) (lf 827491) (lf 827491)) (lf 3162383)) (node (node (lf 12684894349) (lf 981880382318624814) (lf 12684894349) (lf 12684894349)) (node (lf 8338874188302428700867) (lf 720660612170072076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909387) (lf 1153035864956862502) (lf 909387) (lf 909387)) (lf 3490127))) (node (node (node (lf 1335435) (lf 126452897726494) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 125356808634426) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 972865490375082004) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 1206973497100812292) (lf 1080966174210916410) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824083) (lf 124805308317708) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1153049058022850582) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131196)) (node (node (lf 47830836387863) (lf 12080021534) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548475) (lf 1022435873809694758) (lf 1548475) (lf 1548475)) (node (lf 8707908163813707907236) (lf 972881983854805054) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359007)) (node (node (lf 1288063580369010710) (lf 8486529190285791756334) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 127008023060679) (lf 7674692288364302270476) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056395) (lf 7305757431078695960632) (lf 2056395) (lf 2056395)) (lf 3490139))) (node (node (node (lf 122887) (lf 1080959577141149742) (lf 122887) (lf 122887)) (node (lf 1062952877965000844) (lf 125358687682646) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1761491) (lf 1153035863748902932) (lf 1761491) (lf 1761491)) (lf 8121131061)) (node (node (lf 927837190347636870) (lf 1089656) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 6936804533563976614036) (lf 1022431474555158548) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388745191374874) (lf 7674692296060883664922) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 140203773386943)) (node (node (lf 10268893333) (lf 1135009369000722462) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 140754334220348) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 140751448309840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565)) (node (node (lf 10773348921001831055364) (lf 126455917625396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973286981) (lf 720660612304289806) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 1153030368606601272) (lf 7584210991) (lf 7584210991)) (lf 3309929))) (node (node (node (lf 598041) (lf 1035926879268028468) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 131956831289446) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443482329) (lf 936836693490270230) (lf 16443482329) (lf 16443482329)) (lf 8523800663)) (node (node (lf 14027071633) (lf 1026938371845161046) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136309) (lf 1022408385213284378) (lf 66524279136309) (lf 66524279136309)) (node (lf 191323345494106) (lf 936839992696242214) (lf 191323345494106) (lf 191323345494106)) (lf 3416479)) (node (node (lf 14698111115) (lf 1135026961187029022) (lf 14698111115) (lf 14698111115)) (node (lf 4228358201) (lf 1022435876628267088) (lf 4228358201) (lf 4228358201)) (node (lf 108807751456828358694338600) (lf 1153035864822644772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408193)) (node (node (lf 1035920284480454790) (lf 1035926878395613236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 7305658328797149446158) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 140752388063292) (lf 16040714415) (lf 16040714415)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 95666437472286) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 119854821228598) (lf 15637749925) (lf 15637749925)) (node (lf 122609439695047) (lf 999920073085517838) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818464107209818288) (lf 1153040265822011472) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812045835) (lf 8053506055) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849705) (lf 9372081016405773746266) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441748167) (lf 7674701301061115166742) (lf 119311441748167) (lf 119311441748167)) (lf 2089211)) (node (node (lf 10182836929063844724740) (lf 138547525812344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 17181925536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 140749837697080) (lf 1859779) (lf 1859779)) (lf 3195157)) (node (node (lf 14832279693) (lf 9297996778346138517550) (lf 14832279693) (lf 14832279693)) (node (lf 11953940559313576148996) (lf 855771899526365196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 1153022671488221232) (lf 614443) (lf 614443)) (lf 3342673))) (node (node (node (lf 1597603) (lf 139646903238686) (lf 1597603) (lf 1597603)) (node (lf 11476967565) (lf 138550948364346) (lf 11476967565) (lf 11476967565)) (node (lf 7583965201) (lf 8560027921910960783380) (lf 7583965201) (lf 7583965201)) (lf 2023635)) (node (node (lf 1171471) (lf 1135009369739460666) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1022424876948422668) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 891800697484918810) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 84023517546404981246148614) (lf 1144013269854748702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2072765) (lf 1022424879364341808) (lf 2072765) (lf 2072765)) (node (lf 57731273252903) (lf 140750240350270) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 1335331) (lf 1035923579860729902) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1153025967607234572) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 8560136028093227171896) (lf 8389533805) (lf 8389533805)) (lf 3375457))) (node (node (node (lf 1171591) (lf 1135002772669693998) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 138552827412566) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 140752387735572) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 5435957263) (lf 17046741118) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 140754333892628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610379350227) (lf 1153035864151556122) (lf 122610379350227) (lf 122610379350227)) (lf 9445881521099197104318)) (node (node (lf 10805780629) (lf 15301640222) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705583) (lf 1022425980218163268) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500755045) (lf 140752253616220) (lf 66527500755045) (lf 66527500755045)) (lf 3473719)) (node (node (lf 12148088997) (lf 139650057355316) (lf 12148088997) (lf 12148088997)) (node (lf 7047159881) (lf 828750301896310798) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 1153040264211398712) (lf 8523735119) (lf 8523735119)) (lf 3408241))) (node (node (node (lf 1253511) (lf 1080962874132037639) (lf 1253511) (lf 1253511)) (node (lf 96218744414351) (lf 138554572243056) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449493) (lf 1044923084547358742) (lf 16443449493) (lf 16443449493)) (lf 7986667575)) (node (node (lf 1543675923) (lf 1080983766396960858) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 140754333941786) (lf 8120639541) (lf 8120639541)) (node (lf 122610245099727) (lf 846773497706807344) (lf 122610245099727) (lf 122610245099727)) (lf 3178761)) (node (node (lf 10805797005) (lf 1080990361923141662) (lf 10805797005) (lf 10805797005)) (node (lf 1441185969646010416) (lf 1044959922616074328) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 132506789388489) (lf 1153018272770555942) (lf 132506789388489) (lf 132506789388489)) (lf 3178821)) (node (node (lf 2751782949) (lf 12482723894) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 6936804512115580141582) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 8117504245614475083838) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 102263641554974) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 125352379449398) (lf 3959808043) (lf 3959808043)) (node (lf 122609439662223) (lf 720658413683654676) (lf 122609439662223) (lf 122609439662223)) (node (lf 958547) (lf 1153049061915164752) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 139646903238710) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1135032458745413732) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 7674728322658879438870) (lf 122610110881943) (lf 122610110881943)) (lf 68727329366109)) (node (node (lf 1243022086067363844) (lf 810743593928343582) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9224227823600260169882) (lf 1022431475628900388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 972880884343177276) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326229)) (node (node (lf 990879889287708812) (lf 119858445107246) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026930679425286276) (lf 122056529248268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941707) (lf 1153029268558086192) (lf 1941707) (lf 1941707)) (lf 3490135))) (node (node (node (lf 172037) (lf 95666437537838) (lf 172037) (lf 172037)) (node (lf 12685025421) (lf 9371927876426256826426) (lf 12685025421) (lf 12685025421)) (node (lf 114912791167120) (lf 8560117993903508357140) (lf 114912791167120) (lf 114912791167120)) (lf 2056371)) (node (node (lf 81605370651179753903570950) (lf 14630821978) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025198314593337364) (lf 1022425976594284558) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901719) (lf 8560036932408750424090) (lf 8120901719) (lf 8120901719)) (lf 1720444884832075838)) (node (node (lf 117657878806662) (lf 117653515976734) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228341791) (lf 1022431476971077688) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777063) (lf 140750643003460) (lf 131407277777063) (lf 131407277777063)) (lf 3211559)) (node (node (lf 12013838499) (lf 963869282075590708) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1153042460281896972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974509) (lf 8117423177522647384120) (lf 1974509) (lf 1974509)) (lf 3514795))) (node (node (node (lf 139271) (lf 98965106638900) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 14630715482) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 738678309885607958) (lf 14698569875) (lf 14698569875)) (lf 16443547829)) (node (node (lf 9731956877) (lf 1026933973664432206) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 1022424877619511318) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 828752502127525924) (lf 122610245001371) (lf 122610245001371)) (lf 141304291885296)) (node (node (lf 14563942553) (lf 16912449566) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672799) (lf 1044959921273897028) (lf 69823216672799) (lf 69823216672799)) (node (lf 66527500755017) (lf 1153012775078117412) (lf 66527500755017) (lf 66527500755017)) (lf 3309881)) (node (node (lf 56628540203047) (lf 963869284357554228) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 891800696679612430) (lf 15638012103) (lf 15638012103)) (node (lf 17114734831) (lf 1153049060304551992) (lf 17114734831) (lf 17114734831)) (lf 3359091))) (node (node (node (lf 1253509) (lf 1135006071204577332) (lf 1253509) (lf 1253509)) (node (lf 131404458745999) (lf 139654889193596) (lf 131404458745999) (lf 131404458745999)) (node (lf 990910679371776148) (lf 6789194535126662774806) (lf 990910679371776148) (lf 990910679371776148)) (lf 66527500640313)) (node (node (lf 1812127763) (lf 125352379449351) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 124806919094328) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610177982670) (lf 122057603153968) (lf 122610177982670) (lf 122610177982670)) (lf 3293449)) (node (node (lf 12684845205) (lf 139646433427486) (lf 12684845205) (lf 12684845205)) (node (lf 175925887434800) (lf 17181925598) (lf 175925887434800) (lf 175925887434800)) (node (lf 1049465172316979368) (lf 1153022670817132582) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661)) (node (node (lf 3288670245) (lf 14362001462) (lf 3288670245) (lf 3288670245)) (node (lf 44535523139599) (lf 1153022669206519822) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419347177) (lf 140752388079678) (lf 141303419347177) (lf 141303419347177)) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 117656804573214) (lf 1204359) (lf 1204359)) (node (lf 1400971) (lf 1144052852273938486) (lf 1400971) (lf 1400971)) (node (lf 8781587041621250719886) (lf 846764700808478740) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 679987) (lf 1153049062720471132) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 12483354682) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 1144052852273938552) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 999913476552523798) (lf 122609976631495) (lf 122609976631495)) (lf 14020088513050138345532)) (node (node (lf 12147957909) (lf 963865983540641822) (lf 12147957909) (lf 12147957909)) (node (lf 68723570860085) (lf 1022418281623388198) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644005) (lf 140750106132540) (lf 134705812644005) (lf 134705812644005)) (lf 3277079)) (node (node (lf 17044242358287) (lf 8486430111093989425198) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687948871) (lf 1153018271025725452) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 1153042462697816112) (lf 1958091) (lf 1958091)) (lf 3277145))) (node (node (node (lf 1220741) (lf 11678048302) (lf 1220741) (lf 1220741)) (node (lf 15906349197) (lf 126457662455886) (lf 15906349197) (lf 15906349197)) (node (lf 131955422724240) (lf 1153024868632461332) (lf 131955422724240) (lf 131955422724240)) (lf 9224480056518695862450)) (node (node (lf 783705509597364358) (lf 15435874309) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 99517816152213) (lf 124805308383252) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 8117396139432208695322) (lf 14564384921) (lf 14564384921)) (lf 141304358887615)) (node (node (lf 5972893719) (lf 12482723870) (lf 5972893719) (lf 5972893719)) (node (lf 8523341879) (lf 140752723574840) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 140750777221190) (lf 135805189808295) (lf 135805189808295)) (lf 3359023)) (node (node (lf 8338730055520019054755) (lf 113261777895476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 1153002877996924942) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 1153029269094957112) (lf 1957999) (lf 1957999)) (lf 3424615))) (node (node (node (lf 598021) (lf 12080701492) (lf 598021) (lf 598021)) (node (lf 97318524510351) (lf 131956697071716) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832787653) (lf 846764700942696470) (lf 14832787653) (lf 14832787653)) (lf 8121147495)) (node (node (lf 10805715085) (lf 113258758340686) (lf 10805715085) (lf 10805715085)) (node (lf 93696104703966975552176150) (lf 124809469149206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9224362949183415074970) (lf 140748495519780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17249042672)) (node (node (lf 10404368998033136959498) (lf 113257751363614) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 139650796044462) (lf 124809469542470) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227497) (lf 8560118002699601379364) (lf 62129454227497) (lf 62129454227497)) (lf 3506491)) (node (node (lf 88859811120685952419553286) (lf 8486529193584326639668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 122056529264654) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 1153030368875036732) (lf 16040911055) (lf 16040911055)) (lf 3408249))) (node (node (node (lf 1384593) (lf 1105974) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 1026933972792016974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854576788) (lf 7674674279463350894614) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 113643491687329514818043960)) (node (node (lf 14161191059) (lf 1080990363466727526) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 124807724400708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241853521) (lf 855785095008075832) (lf 6241853521) (lf 6241853521)) (lf 3244301)) (node (node (lf 14832607387) (lf 9297969756748374245422) (lf 14832607387) (lf 14832607387)) (node (lf 13624713411) (lf 720657313635139596) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 7674701309857208188966) (lf 893027) (lf 893027)) (lf 3293511)) (node (node (lf 7046832169) (lf 16912449590) (lf 7046832169) (lf 7046832169)) (node (lf 12322920480632667160590) (lf 1153024868229808142) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057660081) (lf 999913479773749318) (lf 132507057660081) (lf 132507057660081)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p25147 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x390a115c22b0b551e163ea87849e87134c0b54f418ff61bac1b74ec18d0a3b0434d4f3f8e9e3cea791c03d00823c8a79ec03d00820a3410c82449e770a6417282da9e7316843074f378c7a11ea39fc7ff0e7d3cd60f78b289e373c6c0354f3384be099c18b4f3180d63c6c0544f2f864e22b2791c21d1e453cb62eb86ca9e5717542a14f298082010c66b8d0d0a2a3402793ce610ec93c96274847c9e470c9c12447b98faa1ee2790c5c90a611bce3ed86f300d51e363c6806a9e1301ac78481c49e3f052c0444f1d84c2079238cc7eb0e313c3e0aa8f0e8877139421d46f58dea01aa387c7ed0e1d3c6e37e86f09e3303bc0964f17829a04c278ac2dd10061d363f1874c8fb31f8c3ec86208e8b1fcc3a247078fd61c1a789c78b0dfb1fb437e4f1182ae3c3e07280889e1b039c0444f0b815a091a784c72d0de11bd637a81110f961c4a3c6c6f30fb61e32397c7db0e5d23f647d88fd01113c1e06e80889c5b38b41b74f0582b20222781c28d1e03176c13e4efb86063bec266447f83ee071223bc4770c4e11fa778c69109ba136c2cf8ef09dff0e0c1be84749dfb039c0d6808508791f2619387c89d771a3c2f28eba9df71d843b687a89df31a3c33885dd0d95390634686511c813bde07281ac9dbf3b7c36547958fc61e523c3c7b70f0d3bd63b687608e9f1d3c3e0c7d50f813a76345834b1d393bce73087ee9de318bc3684eed8d160ccc74e44cb8d160cdc0ae8eed0602163c2654eef88861312776c3371c5d3bae3f987b08f071ffc3c14ee98cca17243584ee781b60302772c5a30c72137a771c39f0a613aae3768eaa9d67084417d4e258d26388c18a8e25054a0a9c7594ee18b6a1b72391c7eb0e453a3e747806a9c471a4c2d48225044e388a3abc7ad0ead122622184889dbf18c41874edd8b861ac276dc5d70d913b0e1f58ec29db3176c13c4ed78252329276ac6730d913ac6349863d054a0a9c75884e09da71a4c26d863d062d1b9e37387f09da308842d54ecf8c5218f423c4ecd8d2608841ad85e5061e18c43684ecb896a11e23d0c7ff0f413aae34484c9098e161c75546b78d0e1ada764c5cf0d6d1ff63f887f30ecd1ed633486b48ddb1a143fe88010dda1b9c3f787a31d911ba637487b49d93132426385830c2e1a62763c101026d3b1633486b08963112c2268030895712c431784aa8d671744343866906aa1aca761c5d90b550fb61f683e900613b063df8ebf8d0e19942e486b29d7b14342ef83af0cea152275dc35b0d953ae610482030a493ade286851103c934f62db8d3d04860a340f247a78dd21e9a21dc68708761a643f786ed0f421ff43b5443b87ce173c34386150c2e1ac421d84c49d6b1fcc3d14eb387e23ac61f78030887710ec3d14eaf8c7e0e160518385021200c2756c59110053aae30d86b09d53143c28880309d4f199c35847cf8fe21fcc3e74ea5888e12ba751c6870d6507ae0dd81ea9d43088413e4e958a1616ec73c47bf9d2a1ff22c8c7e30f7d0bd617a85909d3f038414a4e9d853a0bfa74dc58f07f93a6610b829d06091ac634386b09d2f1e8474ac7ff0fdd3a4e0f185e103cd3a4602981e30bc23992747c7cb0de914de1be83b284cb014c29b826503c90b4602082030366074a163c2c70c520b42746c053040a09840f140ff889e136a07ec0ff01fa18fa745c29f061d3a26318863d095133e67448ced040233e2744c1fd03fe3432743c03f02a20222742c53b07ae128a29ec50d0a7a16aa741c65905953a0620184369cff348c1e18d2c9cfb39e42d5869102d534f61028203048534d673e8d35078a3512698cd311a7a0ef469a4d3187860f24698440f881e0e041d84e7d879a0f246994e7b881e15ca73cc693043a16aa000c00f00020e32251c053094539de0298207011139d626b85aa8947079c01783b4893f128c24f863e9ce70f4c203843c9ce301541eb80889cdf3554736c5eb1a8d39ae286868f0ce218fa734c2f9010a15e2396c7ed0e591de602987789ccb080c7324e6782aa06b2732c0530366079a3bcc1e7003602220f4c053040a07a23acc7eb0ef11a8634287590ebe1bb437487ef0f4e131c26486170b061a820d4c34d016606a2265c61f0995398e1f080888b1b1fbc37687590fae0bfc2c686208aff15fc2c2862105fe1f643f1875c9cc31ffc3ac4e5f8d0e0a7433483051c921aca21dc6e7100110d621a808108753976343834f0ba2085c35b8e490605396e17283709cb30a7c1674e578ca216f471fc68d065e38fa291c50b0a45395638e87db0e15394e09181988ed71a1c2e783e70d62186c26246eb8dd61daa728c15d0609393e71587ae834f04a40d34e4d8d22113c27783eb09b1392e348844f09de0fac2704e458d0e392a3adc6871c8a1bb43f78e3b0eb61b9c4008e4b8d6a1adc30a857d0d3538ee18086191c7539264008e478fe61d6a722c6870eb21ff4180861d0d69390e14d82fe9c8313b43524e3f89da1ab271ec5bd0ca21a9a71dc3030b0a1a6a71cc3dd0af138de34387a10f461bb437387ef10021a642be86b08f93087418942f58fe61f22179c2f501060bca71ac2a503cd38ce25b86611c63191c177867c9c5f1a240ae83029c5b1d94715c7ff0ff938a632886ac9c4f1a3427685bd0d59389626f863d0629388e26f845508ae00c22b9c381077115c62b880870ae5) (q (ReplayFast.packedGroup 6 0x1afc35d8eaf1cf13fd604081ac9fe7196409184789fe30f441cb4fef88f211dc7f6c655072d3fae2c784cc9fd3111c23c4fe79d2e13227f2c15505f13f8e03e843e9fc30a7c1654fdf868a3b227bcc3271ef13f760a481309fb707447ecc5bb0a553f5e2c186989c4b05a47124fd58b7a0cbc3564fd388fa055c1ed84c09fa308741874fcf853e18fa7e6c3151f9708841b2478d8f1a10c27e4c7a7100e1ad27e3c65d0c863ee27c3c1211f0d3f162d886490d31027604e80c69f8708747454fc1844a3efe11384b09f7b072c1214fbb8ce217743644fb99c6e13142c185870d321efc3584fb39f6614027dbc3450d693ed625b85009f671ec43d786e71c563eae34c857d0d613ae671584c50b0e1ac22a3c5410a8e164c2f08eb91f56078a7d8c44908e93ebe3df869a9f5b17842a04fab836614927d4c1d5073215227d3c29b063e3e8a7d2c37d07613e8e34d8fa19de60c027cfc0b317ed3e762ee867107aa0f8c2a04f9b8bba19c42a485411f3308242bd4f97873204942574f959a8e34fc1fc8be29f2708240f14f91871a1d8c03546a58b72193c3524f8f8fda19e47c6c7ad0fb93e2e6a58d3f090a31c27c4c09b017d3e1e07c81309f0b1b9c3ef4f83841a0be27c0c1011eff052c0984f7d82b213027bdc6450a9e19ea7bcc21d06293dde19283149eeb1bc439a81d89ee708841874f7185360c027b7c09b018d3db627484d89ed708040f987da9ed319542914f6781363b9a7b2c09b01813d8e22484d89eb717947494f5181ba03127a7c5e31d253cce25b8e189e63039c21f4f218926130278ec7af0a013c6610985749e1f0f9c2624efb820204c2777c21706093b8e10985789dbf178c3644e9981b6031220ec59f0839397e1be83b49ca3153c33c4e43806a3cc271dc68b1df534f610682f68fff013c7ad458180a634f22bfc5810afd1fce3428e3a8fdb19ac77147eb8d1e3b7a3f1c68b1ca11f861a58e5e8fb714247a847d78d263cca3eac68b1c851f4e0248f188f97142479047c780a63c723e2c2111e1d1eee3448eee88ff00e423f4347868e3a623dac6870f691ede1e3800086071a2c18145178a0e145a298c5090a61071e01c81c6839300e40e441c5807207121c8c03b07210e3601d838c871f00ec1c740a7806a029a054c035015104be024812e825b0124096412b809204aa089c037022502d602380b48173011c05c40b7808e02da0edc04b03b5077602581dc83b3012c0ec4117806e045a0efc04b03bd045601b8114822300dc08843a3809a0e8a1d2c04d07490e8602683a08d6b1a1c35a45338a1214ca310c7ff0c411eb63ff87ba8f231ffc3c847498ffe1d22393c7ff0e4d1dd63e587748e771f2c39d47318f961cc2380c7cb0e011df63e587c48dc71f6c37147738fb61dca39cc7db0e711c763ed871c8e231f6c388476d8fb61df23a8c76d0ea11e5e3db87968f1f1f543e947778fc61f823a3c7e30e8d1d8e3b187768f031d8c3c747718ec61e023a1c7ad0f8d1cf63d687428e6b1eb439e47338f5a1cca37cc7ed0ee11b863f586e08def1fac39a46218fae1882035c6f900d51bc637b806a8ddf1bc403546e58dde01aa00ac6e500291b8e37180148ec31d843b688091d451e8e1a8815d0602187c34383030b1e18742c48ea310021fcc3d184cc9d931a1c76442ff8d160bfa182c68b06090c0634583008d331a1434c469f8d0a1a7a264c6890991133634484cc898b1a2426244c78d12131a28cc5070a31146e283851a9e93013c7a74f2d8a1e3d2278bc0511e2d3cae3478f2c9dcf013c7734f038a1a3caa3e4c6930f913b6e10c8f029dab1a3c76d4e938d1e3b520f5c05303d5099610282649d23080c7484e2980a63a4a346c68d1c5138f63468e3c9d73142c75c453780aa14da763c0511d8d3a9e2e78ea681ff1a4407f4e8b8d263a2a73dc0551cf5103e02a840e9d0b082474241e380a6078a0f2c05303c9079e02981e6876b01541da43b980aa0ee21d9c05507650ec602a83b0876f01541db457380aa15ca366c68f0d991b2e34786ca8d9f1a3c36746c98d1e1b22368c68f0da138d60298e3489bb1a4426e44db8d22136a18bc693062d138634884e089b31a4426c44df8d22137a354c68d0d5106fe28881be870f143c1c340c3809e030a063c04f018d1526286854882670144099413780a204da09ac0510269031602780c4817f013c05f40c1809e0302098c0510261149628585248a53142c29445478a1a151a2a2c50d0a89150e28685428a8314342a041d38082074a1cbc043072d0c3e349830e86231a4c18843138d260c4a18ac6930629149e28585268a57142c29546ad8d1a1ab2355c68d0d551a9e34686a68d4b1a343524405809e1012775c0411dd53cf62db8f3c9dcb1a447724eb780a63ada7b0c4b70cf11b8637080149ebf03546824f5d9cde33ea7adc0bf013a3d6604f85aa821f01ac087870f0de13d5e6c585eb1b0d3d5631f810b01493d4e2d28227044a18fc229c45108a600c2052c5a50b4602947544f518b9214ca202c0dd080a3d3e04f80c09e9b013c029827a9e970874193816f048d3d261ea83db070d3bae038802103a532b66918bd307f234925eacbd518c6067c65645cd8a1217343368f488fe33bac3f84f4983ae14ca7a3c6490b621a6e342869a9e8b01dc03a81ac8d3b1a1434e4e43842e) (ReplayFast.packedGroup 6 0x10e469383bb15f62bf415f848f072218fa247c48f09810e4602f8cd9057b0af415d86e0857f017c66c820f0872349c57d8afd057e348422d85210c7e0e2e0db81d2857f017c66c820f2136010473882bf18420f1469280dd17a6023421c8d272136019c03283bb014e1bfc388811101de3184162c49b09810afe02f8cd9008210e4693909b00ca0eec57d8afd072232ac047846d08ba11bc69083c9077a0f146968d231a4a029c10780550dfe02243b9838b0a720b1431f81b7057e1f2415442c5841e00ac07e82c50a3e074a370cd1106da33fa23fc5210af50e4602f8cd92136048c0bb8d1106da34f467f438b8e06144c1c88379076610cc2bc405fa19234841de8d23217e1b8485e8c21218e082467281b1042a33fc21c8d272136019402f805d00d202a437f872f08fe071c156838b1a22046c0bb8cab011e1b8c07b90baa19342f4610843908da349a863c03f0872349c84d8e711a460ef42368d20a183044c00580a6a14f019c032800d0022429a85ed0bf2136431c03390c10e2642f2859d0b317a5430603290c0a18f019c0348209042a339467f81b10562045c862d0a9038942fe21c8d2700ce019403483bb1a5a39fc1e48d2106fa11b461090bf0dfe029c005800d02220e5c38985130e62071a85fc4391a4e0f24690846d1842426c0338711022203b407790bb98c242e624d81328dc31b846968e7f079a0f246928d2101ba2f4c046837d077642e428983968dc342fc69083c51a4a03745e9808d00ca42ec03f90bf1a420f1469280dd17a61b8400883bd1a4601a41dd81c70a261c0c296853b21663392381c07f0aed1b8604683bd1a46019403483bb014e1bfc38186fb0e5e1cf437081c7035e06c4672853b03ca093414385e90af11b861de8d2300ca017c02e80690776144c1c586e1035e06c4672853b03ca15d412685e9050d42fe85f800b0872349c033806508da308408890c38e26430638080a8a17f01fc21c8d272136019c032846d1842029c37f8711217b045c15582b105ee33fa85cc06500d242e400881c721771cbc37f80a6a17310e4693806700ca11b461090a7814e4296827811088730f2c1e08d251a4610e406e8bd3214a429a21cc3c71a420f0469183cb1a4a0f3c69683bb06fa0e5c8528438a14f0f3c69683c71a420f04691837d07760e5c2908cd90a260f2c6928069076610e4296853b01d2339467881b104a2429a85bc1b1038d42d60788110a14f076c85381c6a16701940348251011a076c05386fd0e6d428620384a50761426e1dd90a11a4e0f0469183cb1a4a01f41e78d2d214a426a855cc21056242aa858c7d3215f1c6c856c70f022110e61d9856b087142ae0338069039242a408b50a78dee1caa850d0a1097e429c69283c51a420efc6918e5f079a34b429d8ce5029a31840a98c2101de056467f808300ce01a41dd857b0a26148466c82b10362044c0e490a98e661c52850c4bf214e34941e28d21077e348c72f83cd1a5a42841dd83ab0ad60e5a84bc08d212d429e85090a7214a39fa117c5bb0b5608bc29250a780fa42761dd909ca14b101c69550a1877612fc8508d25214701f421b50a187760efc1e28d231f4a348284fc2a30061426e84d843ca13b10fc84dc6011a5d426604680b8a12f02dc849d0930e1142562498d2aa1271bf40535091811e029c0af908f8e461bea846c09301ae0302845cea31c920bfa844c20b03a5416e1f6905aa10f0a6417282b4a10b039473350838eee19ea840c7970fcd41fe33084b7090d41f632c84b108f5282e3318661141541ee30e82fea0f303346795077812202da83ac0cf179941ce0a882ce964f2d74593852f16dd41c603f807d05f541be0a582f8a0db199475f8ead0f9541ae04282f89cbf0f4472f50698cca3afc7bd90678eee200a832c1b10389393e35b8e4f0a053f2e37383210d390c4618a8fcb062106ae337833d025206ac1fc848ca0c7052409a4bfb81b22fea830c0d90189417e089905d8e1e1c6a82dc5df0b5541660cf8bd2a0af088480950558c861a72829c311062618c42d086caa0a3029c827c7010e25413614d831b0601412e03e8294a093088418b504785020dd2821ce8f2085411632e86b49ffb0d6c7fe50438f3e12ea820c2f319fd3c4e78980a6a07f0404099503d8c36161c2625021844240847b9503b843a0c9c187503982ba0cdc3f9503782520b723f9c31d0fe540d632e901aa05b1ea43d38ef5100e40b2819c5df0cea0ebc2a0503187c615ea817c3570f690c162c783048fc7200472387e286b30d6435a502d86a21adc35a85890c3a0c12815c31f0fa940a610c8246a04f086413e50258bca0d6c368502383a20b3a7e6c325053e3f347cb5013864a3a2a7cbc32520253d4e14f8f531d15396e0918e828ba70c8472d43ff83563e5c1f385d307fd40860bf8316a03f0bb433e501d87da16aa80dc6990f7e1ad22c5c58b098940660498030a02b0a6432590149d5707441634e379c6e3aaa80bc1d10a491d3e33681d70b9a1d3c16d50158a1219b43ec5013853e0c42808c58f0991403e32c812308f54036325869c84b302cc2e98258a01718843f7500986fa11ea803c1d71b0540162d48246891304a43378488a0071a841805001829a04d27ffc54b0a493ff62f282210fd53fee0a7847a9ff305c46854ff7865a3abe2de868c8d7f))) (q (ReplayFast.packedGroup 6 0x19b419d85cd03ae3cfa5b6c3d9072d2b7e16b8ad0957b0f6455dc0e3087d223e0ac808904220834122487381c610da432c6f70dc91e7e10681d28efb2bdc57882b1157d159e5af8b6d090a2b7a29fc28d0c15129e1f0860501d210f2251c32f08e7193c356446382ce058c018405d8b861974751405b8cae405a02cc049178a2aec55e804b17d2013460284a30a7e11cc86680591826303202cc4630a26129c0258be921662fdc55d8abd009a3014251853f08e6433429d8c150a5a017402d86770ace1df43cf8059225604ca231c4a700962fa48598bf715762af40268c05094614fc23990cd0a7630541688be510ca3034447867710e60ac41568bbf17fe118c193863f225306ec154486580962fa455d8abd009a3014251853f08e643346094473809a30140258be9094614ec60a853f094e2af455d86290caa42cc1688bf717ca11cc60680e108de300c4328bbea1730b4447bc5bb0a45223e60a8c0317ca14a447b44a380962fa40268c05157a2aec44781e7005606ec85c84a1094604ca85cc04d180a012c5f4888f03ce00ac6098c0d1cca2f94253865521662fdc2398c1507ae15da239c65511ee19dc601887308e60ac45df4c13829a42e2447c04d180a021c041888f181a126c1da802d0265223e0258be9040e2fdc1048c15094e19dc43982e5111d129e0268c05094e129460944a7a25644a432c804b17d201346028abd1576129a895c14917c501660268c0500b20174240849b09763032894c123009a30141ea83d1010a196423d9127888e113409948f78cee145447b51258eea1e7a432c2b10a2a2192253c133005a433429f83b489431284253863e8947021404184a2a247081c0f3507f888641fa890c2a5044a0c3a7c9c5491f26150288fc52b041e148a3a1c0d91f1115a62b487430e293ac631e8eb0a23b19a475150d7a1ae1f7288dc6670886184a88ccfaf0d61184e2728fb88c23184c2c986108fdb14243f644d5834a2f42267c63d099e135471183169d2f1a6474b8f0ea22f198427284b7222b1a647c28678a22710a42d784e50d321fe43748502a2230ebc81991050966152478b8209221f00ac0f1510d89e21b42885c12918d93e3e2e285090aa63e3a884c14b02691eb63d687ee9d6313841f88eb0a20f113c2545105875e19d425451038dce1a6a880c5bb048d43fe1568518a13f200c3bb8678843f086c10f909e8d4f1b4c35350fd8cf23e3429850fb9d46162417f50f98cf643de3bb87d0a1eb19d42a050f38ad6175430450f18bae3a4a310c2990c4143be1ee8396a1db1e141fd4f279e4e0dba875c1b303c543a610a82f89f7f18f48638fbf0629439e1f78396a1cb07442dd8242a107420c40150e3888e1302870c15721bf039c0d650dd8546046416550db8496091c0e5821f0061436622484e91fe5435e71586b0a1ab192c18f869aa02f16ec80b4f538d263d4a869c19f212d434615881c4a19f04cc866c105020618fa865d0ab0dc943260778112a18f0a941128314a17f073485ec5bb0a4942ee00180a6a167052c10382f6a1571bdc0ec824d017d1c862d9857688471dc4390441d883a108a39ec5dd0da10a1e378873d050d10e621c8d52a13b0e343b187049eb73d6c2bc506b810e41aa84dc0e9087d425603e84c0a097021c7adc083098139fe041904a9c3b04ac5dcc01103b110e621c8bb919a7055c7fa89f497732bf421c8bb91c2a386427f8e1d0bd2334c6d08283133212dc4ca4bb99c2a386427f8e1d049a06245dc4cd381ca0a540c581850422084c1058de7058e313c6ea8e21055e19dc4e54bb99c2a38645dc8429085e13fc0548e1d0dfe1bec0c5818502e61c443838de7189e334c84c814301e2304c08980d9055e399c6ea4d2187ae0eda66cc6230c5e11e257ec0e70bd210fc51fc08503591c5e3b1871693eb055c2604703828642d221cc5e91e9e354c77e8e1508720a0c7ad8f4f0dc710a44c946e18bd6388229cc15905f111ae2f4843488733d6c7a785e9087211ac6d044398a7210e2329c0e5052a020c0d645398852385221ccf4f1f7628fc7ad899313ea075c21c449982023c5a247c3c30de511ae074843d08b7021c14a44399b4207a46c444098ba61ff4200c5af0c960c8434d42bd8ca61ab2117c1f90072012409e8e8e835f085481840e188b611ac31f405f80ca019c84d84391a4e017c678822f01d2036c0708d2517a62e3c1df83c5011a348c690846d184206bc05386ff0e22044407680ef02663182117c22f1a420f24696805f19e20f146928605077610fa117c05f19e2426c021822f1a4a0efc1e68d231a5a084c738422f80be33c41dd822f0c0a10fa117ce7f00be33c41dd804321360154044820b19b2081467281b1042233fc1be84391a4e0e5c23685132155017e15e8d23077e349402f8b8f01c642741dd8afb15fa34b473f83cd0792349469080e306fa0e5c32a84370812100411742bf820e18fa02fc05f057d0e460778110857f39fc15ec4391a4e426c1dd84c1035f10e484a8d2680bf017c66c80410872349c84d83bb041e0af432a846b0cb215dc6908eeb03a60b4429683c5011206bc6728d2501ba42ca15ec05f19b2083c21c8d2721360eec57d8afd057e348c1de8d2108b614841c8863f036e0af40e943918aee19d426042bf8872349c84d83bb057e126426042bfa136) (q (ReplayFast.packedGroup 6 0x48ce1f8803088ab11541f784d8a433198c90c5231a0e60b22917c1cb037d48b614f8f78a45716dc914c21d0485489e841805ca44b08542bd5223863a085c7a38ef31dd917362a785cca4430c7434d87ef1cc20ce43348eed0b123eba909c7ef0b12484a71dc2190b6e16aa2c3c15d0d6e1ad42c485870c3638ea90fc3d707611936326855b243943e687c85ec9f5f3ebc751502ba1aa3bcc815521d85ce198c33d505b8a1a416a90dc5a72439485e2d7921a8f3b050c3ce472f877a1cba7c7c66b1f1d1d863348760a41b0c6c90b5125878244928ebc5af23ad471e32e91c6a1a7033c869518981224622905c0cb21a53d6e1f18f5aa40b177490f511d8b864472901c14d241547d609f92049e1b0144786516d828245b204cc3d1013145be09f916ea2af07bc8ab516781b6459a84bc0cb212d43460fc90d09ef7197c7bd51b5829a48328c5c20f236941f610791f4823b047483e447f841e11fa8b9c3dd2315457e3399172a0cb07bc83244a38b72128a879c59522bd1fb62e587eca14316cc879509987a6428283cc0cb213141d606790789ed7035483a47db8cca3daa3e9c6650fb51f2e09d87d28f8f19943e5468b840a1f1a1a3c68b068d43ae06b92029fb7080c8754059808e016239ec6710e793e9632b8fda9d3b0f447d24e9183663a4229bc3d10a6d1d861a587611d39487e3388f92a43b0424051816a9e830c841418f410801479e15191e6a4373ebc88e521985da19ea90bc3351e4e1f52814c28d2051485619786aaa427398417f52118afa16148454f0584223c12907c2130af5449609f837b090a0e3c89284baa41b1274099520b892204ca904c6550a51481e1e98407076d46d61ee91b4a40b121407b812ea407024c84685e7017d4806024813f0de547fe04380810bce3d662ec82948edb0fe406786ff0df61db438383a10173003c05c4275844609d47ac51fd81ba10347b251fb8bb218342cb8420a3f3179c20f51f7842239fc17c51f58a42074a8f9c1450de547c62db860c801300ec3b986f300120e327cdcf9b0ae101a62c985a10485019e033806500d147be0118396a3db1c4485a4e638426398a8f5c0a3014216aa8f4c655237d479e1508030a3cb03a421b51e3881a037421b4f0d82923c32795c6731e553f3e3498fcea3c30c841778f471f0a3dea8efc2a105460fb28eec16502c23aa28edd17123b3036c3ff47cf8f9e17ba8ebc2830bd947561e983b2a12b020484a44738b7211ca8e9c4dd09be113c27e51d18fee1ee428d51cf81b23d928e6c44f09e213628e5c429016630228e4c5af21a9471e32191189c07085c3f04c0b981638341fc8e02a38b17542a050af81de42ba8e1c13b072147062528132a37f16cc29250ad81061dee03f81ac857f42b43bd410982120afa8dec08d0196029a8ddc37b077a0e328dcc3d5011146de20b908ca13b023c0698f1b2359092e84e91ac848309042cc824a858b0534162507d804a007c00c802b20f9108e0978423074945f60ab917c8f3b12ec856879ca36b14842bb519782b2465a8d9c3e3098146c647b81d28a3f196428f51af81de04ec24090b0a35b034c05351ab81a642228bbc67309ea45da8d4c3bf0741469e27491a58892137a8d1c157234303640d6514b82ae06b2857c13b215e452a8cfc157232902de04680cb016d467636086d8a3370534260519987aa0ec2418c44909b520be418882f0111465e10a82faa32b0f7c260448f809a123a8c9c019003e02228c8c017003a0222860c6fd2181463e0738436a31b100c43950a786fe0e5a397c04d06f63e42034c069214e071c39787310dfe1c4c053800b0221397e10a857681330df472f83b10bbe150a04bc097013216aa8c0c4972301462e2908396a313067c12880b4a30f067c83b46f5806e1bd28c2c03702860f2c37a51838ca21aa28c0c14d207d45fe22384b2a2fb00f406f80889e270f14067808d1e2610c28bdc3df087d45e61de837b07420e3437c877aa2ef178c36847d586360cd43ea51758c861a6a8b9c4f520493d3e27a8f4e9c5b19a419f82e51c5a3a8a8b8c25f04d616aa8b7c485025945b607882b1022511fe1ee847e8a3f147c16841dd8e6a07728b5c4131e9107260f781b1039145a620b8f649cc703a4731516784c6079401380c2a2cb024405a5163890a2b828b0c09b1d51457e2d282491572091a8aec5eb160538fe2de86251c7d456e06980a8a2b305f40c48ae4a29f0abc0a08112a29703bc0954a698a9a29a24f1c50b0a1a277c4f1855313c13cd68a58b57078a2da258cd14f1e6a2c628abc2b320c945563018570a2a7035c04980bea2a3010401e8248a113023c0534ab98a16144484449e981aa033455c49e793d2279a839c2f320e60be28a7c1fb03ea2c428a6c03b00722c4a8a5c3cd07922d428a4c1b11e11419e8338ebea28b451437751478de61bbc37f90c18e1e43028a2c70f022d450e01b803b158545061338294a27f1c4c089513d85861e7a609c5eb18253cfe1ea8f3ea277021404382fa93d315344f4513993c2153c4f251378a16143410a8577010a0bea3cfc50b0a221e7a89ac40b076544ce28a8afea2631dd438f512f8c5a18e4286850f095e12b420383b2a25b2de45b88677167d44ae17789c4a167142c288820f03a5405e22184c69e7f143428784930769304e12882868cdb) (ReplayFast.packedGroup 6 0x45262da8e40837b06f415441b9840a06e412d81e29c3b07bc8a447398e3a1ce470e51d9811a02d27acc0db23b23d640624f0587b6010c02780db1e093b4e32387470eee421c7698a88a5f7050c078810ea5f3196416752f786ca40ea97ac32525e7048c7f0c6591fc14b962218f0e843f0cac0918fa525ca195c1ca821ea5e3190c19982ed063a4ba4977c76706e14bb607786f4a5d30c7497450e584320a3419590e493db395c4f652eb8c86407c3ef92e99c8e1b9c77685850d3548de7c28f468b0f0d442c3508b8a16422a275c32909d53b463498ed0a31303348c452038b6648da082c1052405432e02590ca8d7f1a4c35f52e79cae1b62961ce5725854b962dd832b02463e940e882490cae0e5405591e6a5870ccc96152e380fe15ea757c32f1d5d1aa653b865109da0cbc3544fff8e8e1ddc15a8fff0cfd4b8604f8fc2a5bf0a3493752dd87be10da90ac5bd242949ee338927aa5b704a464a49e18aa6153c4f052d99d6a1eea93cc5b924f1298e03c8041007e01dc17c82c68f5b29bc2ad8a628f0f15ac29347418f0e1d022e6cfc50f5a173296bc68f0ce618fc2598e899d12053496ad0cd02612a367d28a8c9f430c747d0869ca5a70a341af52b78cea4ada968c6af259b194496751f1a38630fa1a5c28d23e1076e1a581db259a1abc967c4ed0d514b36328834a9d57048c75552cb8436078a964c37d072d0c167238eb506094b1e32a88f6a58b152c02d82f2a5870bf4961453f8b6e176c29f52c38db24b0a1a5c6af0db20d2c17e92c386c20bb46de8d2f25832a6473352bb8bb2107a2f7c4290bdd49f62148a6ea46f175493e501d8bb2407290ec4e91061406e272901a802b00e400a81c8860b0c1426650fb872e11f2544c647243928f62148a3c92cf0f6c23e47a392ce04a454441db86960c6419792bb03b60bb491b876524ea0cac49642dd85da36f20edc31906960a7433190fb0eee1d343a3834f05ce191c90e82b7056a0b7416d81f503b61c548e141db8362076a2c3c7a31c92161a95fc2ed05b94af610c85db051a09e295dc6630c86488295cc5530fd91cd6176837083b71cd439981db1ef6071a765c10d1d954ade1d784b2a4430a741a59220a56b086413d52b38cea17842a14229845208d42d545458baa1512958ce9d0a89380e2e88e0287f70e641fd5101843a4402957d2111f5d43d62f090f4a537175433a856b0a813a362ea929b0ad619d47468f02a49b13cc1f5924d25014ab60818136a55716dc30552a98b3e09ea90bc5c3242d49562ee867124a9402e2d786988fb3141c8058fc48b171fd43f787d90f42162a953d0cd026d4a6e2d9929aa54b0f8421b510789e2441a951c675075e441424c84b2a543154c298529f8cba3b72845c50d0ae22de21a7c34f0ba2085c84542bd865a0af294ed10d0b3e473294dc56b0c151b3636586cd0bc613da94cc5a1048d148e2d98522a467115491984d8a52f059c1f884e0a52b16dc1235167840a459a949d1eb03294a4606c80c0a51f05a47bc456f8b7608642ed828d0c1e182c123856f10e51d6e19c875aa51b378c6f486771b614a2e339863ea51306b493451d78d9a475c36844eb82d213ac18a92878b52137a942c041007e0b3a886c6732219475e2eb86de828f051c8eb412585ba04942564ee18c621b42354c6a91dc21ab2263c15d205a131a910d211244143ee3ae880321f53b462ed8ed09c77176c71d52838d1e17947684f9782d23e5a22dc08108b54a062798edea4ff1a743fe83709d2713c4749527d8ad618327b9c29f064a3dca7ffc1c10c9e3ffa930c0ef02764982924d24906ed188680f86210fb93dce1ad8f728c43198c310527b8bba150293cc043008214aa93bc33d06e949d619e8370a03f198c80f5273811a1db61e2876d235949c6685833d0d8233fa937c219204e491484681b3048949b60a58eb28b1b0bb490c836f0a960a04306457f863a1a14199829d0cde15fc2c6869aa4d7479c31f5269807a00fc0cb4f77853e3dda933c3cd0de540de3379036a4cb014c02a85488e77076439d871e93d717044f5526382d248b212cc34104b1441e3399106a4c3417c095525f81e2044a92ec5530cbe19ea284c50924b934761b68d1ca4bb19ac3ec4f27842e0a0c79382fe802b1ccc00a522f854248ba92dc5dd0ce2150a92cc1cd048548be10d922ea4af010401e8240a4ab07542a1498f931e251c19a8920a4a700b40b55023821205aa4c7c3370682263a32bc6572045494633a8f02a49f05d41244fc386fe0fca54ec3231f8514ce17681d70a652a6603f807d05f127ae2a985ec937726ec4f582e5143926ee17689ba952b2a7454a854f15312a6e2ad8a9aa49b18bc270497392e624ec0eb8920a0930d6c824524b84220be2924c6eb0fd1491e1ee857a9da7152c0e0852489bb3b4c2d484dca48b09e4773827ea4873a24920cf170965447e88f85790a45262e4c5833b067a2482299c65f0b82154c2998f8d0cf5262e49d8341131526ee17789baa47f16ec11885250a560f74771523d85f20b3291dc5b70c1d3ef610d8fbca473088474551d781f204ca87bc64923ae43dc91a51d78ab6475a91bc6691c56398475185891dd90c0e7a387ef1cc238ac32485b11f460c0c30e85891d4514662d886490a3148d62ad9218a3af171c8eb445788aa118c26d84dd08ae)))) (q (q (ReplayFast.packedGroup 6 0x55489180e3007a2d64396814302762d4c56b83df1cee3c34590820d22862c4a891caff16b21cb48918b211cbe1bf408686390c4a02a45579241831211f28aac08d014d45361598112a287061c8ab8b449cbf2d4406a80d3165e2abc57f818704662d148ab8b1296b3448c5ac4e1d82e611f25accb2122862b5c09d8e1d009600dc5ac808101921bbc72f80e715fd397e285850d1cbe3cd28a1c10d16aa052c31c8625026a125c23d4f7581a61bba70ec1f103ea2cbc8aa8b5696b3399c57f4755809607d437740e981ca03a416b875315ad03a6074915516ae19dc5a9872b82ae3bda2b0c5a50b2a0922074c0e9162606c40f9935105e249040e240e981d209340f9804b041608cc55c8aaf05560bc43aa8b59006a039414a86030c0e2d4479a80d31d1d03a607481391dee2bfa074c72b0ac203a40f9804b1c3a08cc55780350dde1b9437e86f703b200340534e1d80962c4c8a681b11ee915862b082d71f0e2b5a074c50b0a1a0eec5ac937316ae3cd41e180e90c0e2d3c7398b548ac30b8c39b856105ae2b5c5618b13056205048a1804b0e562d6470e850b0a1a0eec9ac937316ad4d661dd935907864d5e8998b4e8ea705240d647378c76189411882cb157115865618141228607cc0ea804b162606c415881d90e6e1bdc396875326ae0bc439591550dca15845ab410f81de043a9a8c2ab15722c4c158937aa2ab142c286915516b141961dd93511e691cae9ba8b1303624de4597872b15fe1bdc9b88ad702923bda395caff0e564dd458981b120ca43449bdc2ad1586060c5a25375a6ea2cbc9bcc0d106da2bfc5579377830e2d129bac2e30c7618941188ab905962bfc0a78ef6a6e7084c3018574a6e307cc16b81d8a6df0cfc4c040a5807e02929a3c03f268d4db62a7854d14d94dae2cd85a526d3013c029827ea6cf1434288820503cd2b7e56f8af6a6cb2b440cf8ab2a6c700fc288850f013603ec018500382ba13948014ad98a1a144410481e695a72b4c570852f15b12b7e56f8af2a6bf4d7c5ad535da6ba2c029b0c50b0a1e2db29afcb690a5e2c929aecaf30a5e2c2a595cb2b16f14d6e1068538a3a316c432491d11f894d661e483cf16a54d5e58981c91641448e286851122452c565a7851516292cae595852f16c94d5659f8b0aa69f0f6c9a7535387c64d46109921ea69f142c2878396a41b0bbc906534d8c72189423d51e18cbe47820f2c20903c94d2e1f1921ea69318e4312847ca2671434287849b07693b96588851516412cfe8998af0814b06040b680a4852316942ca8245051a0a4475b4a5b89ca296a58dc5110a1e3b92566cb1b167e0ac45664ee588c63b929a3c177023606340524b338bd62cca9a2caf915ee0db457a515d9616457457a53438c7218949a0c3db08f145860809160a50b0f8c2ba4fc787be10f2305c5990b42182a7a9c659250a3d4a783c3df1e0d38162218fc6981f384460783f91c0944563219114a67f19cc22792429d5b0fac756533d80de01cc2608673088e490a84fc65d213e4a7a728c65f1ca14a7e2e792fea44f01bc03984c09a83177433892649a7334e41fc8d408bdb17642cb84030c11017632185af0b8619742f6805d06ce0da487c405d8bda190c2d785c30cba0174913929f100917b62d786430bda45d2921c05100aa12ca46dc8dd11b600c2777c631248539268b887fe86b30d441ac8e491ddd46e602a91b8a67705a43e452a3889e4a8a05cc06b0de61dc438580b907454ce61798dbca66f31b43608c70a66b112427493109d5b178c21247d39d7e3ab43e9533387a60ed2935c6590d22168c1f8926aa66340fc0cc521f8a1a142c2bb507b8b5e1a6a3d4c7a7100e1ea477a907a8a8715242a18381243d4cbe72b86dea65b19647ed81e3040e0b22112c2a5044a0c5a839c2c9040e41ca995c659059e0b2c1068fe4a6530e5423e45d3867a174a993c33b1e813f267e484c8a64b17a436e53238c3e186c30b831d24270ce4908d211255e484c34d523d8cb201e4020803f00ee48f2990c549262a150a98fcd27263b2f6c0d28c68a63717a436f5319809638721ffc0b307fd4bae18e92eaa3cb0cdc39a50678dbe3d3a0d4c15d07ce06a43948eb51c8e133430f8eee8b9719841cf85cb20cd43f66a786c11a993d863308f609f2717547c950298b6e40a251ac60923ca182a3e3c54f0f8d284651a81db14213ebe18e83391f5d419e2a790fc8f1f0cfc83392188bdb170c32e87f70fea1fbc3c787771c5617b433d836b00b94a7e3c7929ea50f07e428c4eb98f423ae27e6c15b1f993dde0b492871eed219643281de9f6f19747db507b8672162635b86b50b1241ea51fc081147d01a62db80690c1d417e077813b20bd490639887548953189c311924109513ea62a6897086070ce4181448d9f52123298bc5c30d6d138627984e0a44319a491044e187d6138298ac3d7041e15ea888c5df22214a7e1b685eca22b197c2d7855322290b7619f82dca1071974841929e952f154c2a68a96a4b3086c92c531387aa0ed2988c3eb09e61362987c4b50a014c3623a818508f54c2e32591129e1716dc7855023a3d6408a984d04f23854c1e04d816aa60b0fe4650530385de191c33d53018b6a1b4c72052ff8cba1ac2092c66305da1fd43f7874d0eee1e8480f8f0f096a187c09245258caa149297ec4e51f89) (q (ReplayFast.packedGroup 6 0x2bc41028af30362012c58581fb0072010c377870f0eaa42d45724755840a2bcc06d804f0136458456890cb05b23c3457d419b8126043409cc5a50b2a0912049cabf012604e409d814315a22c141ed84c1092e2c22049c04f0a1e14440218093006203b455f8b031616043457881fb0336035457a820515e606c48a982670eaa1df486281128efb0aac936877c8eab2bec578820515e606c4076809301ae2afc31c863b15a2042c16c817b21562be4386914c83372c2c0868af103f62c0c1e6819b009e143c2888043012600c407686f5157d066e285850f009a3fc4580410d933e2c844cf875515ee2c2c9b0846d021a2c1433b879f046608c40cd499f96161d5457b936108ca2c1433b879f08e21cda3cfc59b0b2a45743068a6c8eab2c2c9b08b03079a142c287820d0f3e44f415582c1157e00dc9a78b0502862c843aa8233072e2bd41e8915901aa07fc580804d25f51d5601b83cd0b4a1654553824701a643043aa8b5315e5267610a8e868d172ccc5bc40a58a1a279c4f14013800a004c0528575800a142c2878a3f072d03d60c18574814b14341fa853716020fe407a4013800a004c052868b160115362038b08815f13fc58340a5800a142c2878b6d000a02bc052854d03122c822a6c68b158a1534067850b0a1e2ac4046839716420f6c5ae814302e62bac82890b48d17142c2878ff08a9b142c2878ff116b5004e0578005002603d42a680a5830a02922a6cb3526c22da41e185a30732166c057841f0b4a14343458b490a9a4d9c9af8b2504fe095c4cf454d96922da4057859b0b4a142c2ca850d0c1a2cc413e8253133a267c2a689a08d172b1c2d1859b015e107c31d850d0a2218944f4868b26be421459b8737162e0b3415889d093d32da402380af0b3616543068b3113d207fc53d934f16ce050c30286f515b603b47bf4a7b8a16143c53d83db072d29ee59b8b690a1614345b3867715064db453f4771829e06b2302c13b25d903ce285850d01e514260738e6687470f048f940f58a16143c5b68b0281e7181478c4013965e001421385a30732166c057841f166a142c28685110a1e0e5c043801301e629ea009c50b0a1e001421385a30732166c057841f16262cbc5838397010e11c455f84ed08ca2cd45858b051542033c023850d0a22004c54280f383ce4d72009c143006e0efc3248fc523a21fd40fd918500d6004c07a80f30ee20e8c28491a8966b142c28790ee965f001405785a50a1616542878b2f014a062c1cb80851dee091a597c189165d2c4e057800509c602945894b2f83022c8631c850b0a1e18949a08396814b142c287839700e64d0c08d80a49627142c287839707b613fc5824aff8b6219247604ae996f22ccc5b5488385ae220a56cc149207d2b5e1ea9132958718b431c8ab580a201542574aaf80e201cc90f4005800a2b0c0918aff0302060c879472d89ea1b622bac12321e5123e31c862508e90b2e0279018838b054c8ca410d809e4d8a074c50d0a1e4cca002c00516b22cd408681fd03f22cbc39b8b12800b0b2c5a88b59166a05040028ad701de0714557848f02261c4c074873116a9123e5ac8b3505620abc589823d168907160028ad701de01241658b5116b22cd40a080d301d2044c15582b1162642cc79a8e4281d303bc0248b5116b22cd40a080370a1a143c38687130e323a3c1dd8f35077e2d3c1da8481025e0b5c56c8b20800b0b2c5a88b59166a050401b848f0aea1c4c0748005156a011c377872d15d22c4c158811300220712574c2cb16a203a401b848f16b22cd40a08005156a011c37786fd0aea1c4c02885110a1e01045ab82ab022603b4078803115d202548de8aae96af2d640868737165e011c59a8141006e142c16890b31642304c5ab400585962d4407485750e26123c0288b59166a050401b850b1c3a2cbc0028b130082458457480f102260aac15782d121662d145908b57047a1d5455786fd228500162ba871305962d44074848f16b22cd40a080370562044c00280111e1138760288b59166a0504086873716260ac48b6811315d203b4891916081d32d6459a81410192035406780d3165e2ad45578aff01d2024c5908263017d15d61658b510e6215d45aac0d5019e397c5978ab5164208161028b5384c63ada2bac2cb16a2123c5ac8b35028200dc2cd85951d1e01340258047169e2c8455a8575010e0f541eb8eb716a62d5c1318677165e18342f58a6c8aeb00dc1658b51091e2d6459a81411d1e011c55a804d169e143428783b3082e2d52247c3bb07960efc9ab8b5285972d64086863b0c4a123c19582ca891f2bfc5ac8b350282123c07493671641123e70e8ae901e22d6459a8141091e044c3898701165e15d48a18aae8aeb2cbc5ac8b35030e0db45a2448f9c3a2ba45ac8b350aea050408680370c5a18e431d86330a161434288850f0c4a0ac41578b13168a010439b81d321663bac168823d165e021c5ab8b21155e034402590890dfe1bcc2479359169e44d47aa4e1d9c3a2bfa2bac50b0a1a07b410081fd16ae2cbc30283e10ae92d6657f8b591c3b043431c86251c39448e03b81309e1b099c7c44b599e1a2d6457480f10e1e0452786cb590dfa2ba47868aaf2286448c597514381a24222891caff055605547594f0d95d22bfc786937701e22d64387811305560acc3cf8b129e1b) (ReplayFast.packedGroup 6 0x1d8602b85d1002a0c641978819042e1d844494819802a3cba3c3c65d0632015c00a834f05360cac43a40578032005472b884c807f0ab402b4015803200543f78e2b107a1acc43e40158f0e0054271900b0c86231a00ac787007e231c32086590caa217400a88ba8f7f12d4718478780321dfc46185b7107a21741a18411117616c400c883d0ba200f4020902b113608741228321050238b443e477f8656298a3bec6430c9621c23bcc41110c519462d986508edb16dc79146518082010c3c3464d9dba1efc80546059cc238ac1a885888a57012430245278b66149a00cc8c70a56006403b807510fa076c44d865110ba0464465864d09c6139445b8169251119362d886450d321fd479e87770c9a230a328c29f247914ae0208043117619547ec41198ca20462138c5cf2231006600c88ce807f01dc01f804300f611dc871847c823301dc01f804300f609c4223811884e300fc02182708823010402186550b6614aa138c4ed08f9046626084ed08ed006640c807700ea06b43bf877914c619641558119007e010c91e863d08f605fc03b807b098218f431d863100f20be400c81310bca09343be876d0d921b446858eef196617943478075007e00f400b8043111a2f7c138826704e6030420584110b5617dc67c8d35132201246148b971a86034c3024991807e00f401980411706305c62b8c6718b205040699318911b067c636476d890201d401e8033002e0104021807b09ea124c060843717aa22343b68bcb16f62f3c5e08bd717b207e409e80d30e5d1db60cf80911706319c3b68c64911b32bc5e38cb124e62e1a3bec5e500ea005c36f90670d9603043be477f89da04623becbe3266e067c65a477982321cec03b807905f613b479e86df1a1d1cee3bc887105ca223208cc5e500ee00fc021807b08ee1cec08c86c90982111c23e86511e7a1b7a3bcc2ed05de215208cc03f008611dc7a2811900ee01ec2608019002e13c40b592688233179403b8075007e005c021807900f608841ad811908ee1cec75d9025098213d422384930182491423e827d0ca21b7c30185410ef11cee01f80430d5b188c317847c823301dc01f804300f6046481286230c5e19cc260847a82330d6c01f8043204218a479b86311d760d6c11085e500ee01d400b807900f6130427a84930182491413e8e3524f6180c36f81190af5193e19e84088a9b32ac82c8c608a2b336c6a285151a65108e19b8cac8597190c88b420589e603020e4c08d0196424c8ec41198c9e49e2089c35105360c7c957410d80a6013c2d4859f04fd03ce1e892c881d34344854916c80c30d1419b899080af0ac461e40158ab6170c2d8865d1dba20148e390830f7243fa008c005071218e43128011002a2b440c4818108f9005600880610302005458180cf0219005600880610302044c1198af102ea2b9407b863b0b4a063418a8af90b2a18940c786ad00ae00141c4850d01e64d540748ab301220464580837b03924d9c579935d036228a418f801483932b949b2850b12d904662a6873a81d3142c11980050712060407993550c7605d42d2818d062a2be42ca8625031e1ab4286820501d21e7c9ae81191452277c18f8a9282270044030818115ea0334086cab3023603a2030c011000a0e2431c862500c205f423e40618022018400283890c7218ec08580e9021a2afc55980ef019e03345818af5046603cc9b38af126aa2bcc0ee819315f20acc08990a90391077600283892691043631c8011000a0e24312924081d300f4288850f0595004600283890c7218944e880d113d200449868af4802329ec4f489e701d2274406580c9000a0e24285850d01e604340089367210a2b445598b0516162bcc9ae8b0105b2121457d8a8b04ce2cfc7c48231227a0652008c9e913a2032c00283890c7218940088205261a2aca008c10d14f603cc4f489e701d201840328063000a1df48428b0515e64d74580837b090a0e94211877f002207723bec10d0192399c568410d94f603cc4f489e701d2274406580c90a1a4d9c53f877d021a2b745708ad515a62a0a3beca8515ed04369b380f30c4a279c0748595133e2794086912d014a060c0c286ac821b142c2868a17143628243be810c950b14345828b0b26ba2a0e33b8a1a933f38fc39b936701e6279c074850d014a44b450d8a09164e12142b38ab7081a267a53fd36715be29fc77b49e78c5a18e44f384ae94ff189400283890c723fea53dc9e913a2034c0648005071218e43128b031ff606b24f1c15713c527a64e880d313d22c0c0ab80d11dee2cc24f4c0c922960f7c4e880d1019603245598af51612103421e86071619123e0028389091d279e1e9912e93cb00141c4934c93a3274455389e5000a0e2431c862502ae11ea4f2caa713c703240d649d1954e03243b8499f809e00fc3168639030a10dc58d83df095e13da3cfc40b0e751df60028389162a14bc772473b8a1a143c8ea40f387c203ca1d0c37b074104ae39d812a8eab413c844470f87863a3a2bac0db1e1911c6026804b1645066e0f68eb7163104365b7916316c102be30686de814b181c36f40938d461b7a009c50d13c602949b6855b13c900162ba800500262acc285850f21de4d84049846d160a2c0c23880ae81272c2c58183cd157e024c55380d3033604340a0814315ee3c14582410d821a))) (q (ReplayFast.packedGroup 6 0x48b419186590246059472c81cb09610af633392128227013c02a8113083a0e3427c83eb083e1764462804f00aa044c17b88d1083a0e3427c83eb23f2107c2df881b06b210047748801098e391c8d2815b02d2227c1a888cd0d1a0af418c83011cba0a6c41a44c78cca16bc8d281691f5e227a200c11300aa013c20e838d09f20fac20f85df11810d6602a804f02261074468838d09f2206c1f591f90c2a1864200864b107e217c22491a51eee056c1ac889e880319042008fd5109d10063208fd50c3218548d2815b02d20d64457438d9036044c72688b902262344027805505ee0e34263840100de01b40d686d91a9d131e2728401119911ce651819f18211006194868c871b013c02a82f7071a227c0ae84c7205a4044200438d89ca233444f868d0632161a1abc67524c90bde2c98597083d044e468881b11660d5c21488c500e6044c0118397117a1d74037806d05ee0154029876d119212d4322909f0a96153c2a288c086af01cc0898023072e22cc1ab875d00a211cc1c68c9688e701cc0898023072e163c459875d00aa069476488070dd2141425a876d09fa11cc45a438d898601540288ca119320dec1de86d9071a1a543b987ab09cd1876457890f03b622522dcc1a518cd163e45985cf0eba3f7c402878507fa163c1f291d310fe056c3f084a382d2227a1abc04f0ef9044e45984a306ae187442f864b022613fc464865d253e200c3bb867d05ce21fa17bc4fd0ca1044e037806d022613f40d68d4282270d5c3ae84a310be192c40d85cf00de014403888c90cba4a7c0898805113e1e140b491d305ee21fc1f282e707fa31fc227805500a2069476488070dd2141425a84af0c624a3c2dc461d89460d5c027861d09fa1df442f842900aa192c462929b11823ba47e588008efb301c037806d00aa06b469c44a3894616e644f887f03b62322251c75d1166128c275c06f00da1942251c4fd089e3dda1abc3570ef22332239c4851bfd0d5e1ab84a3121d0d5e3ae805500a20d5c40e88e110c211cc18c877f0b7212dc469844f095e18c444084eb03b622822dcc3191102191c2dc865d0ef91dfe32385b90cba12d4440877da05e0b9c14c8fff10050d5e32e929f10061ddc1ab882d10261efc4098647253e200c3bb865d0eba1df433e82e710291df602a8051096e207c22784af0c62205427581db102d0d5e94f88030eee1d3432e875d00de01540288071094621dc323877d089e1efc2578675112a0bdc482835705ce2a2414c867d05b614bc6e084ff1b851df60378055009e01cc27e88ed098212dc6054651835a19423bcc5b905791db6227805500a23ec431184ae8ebb13ec3ae476180de01b40d6475d80de01b472b81ad0ca2235447084e51a991cee41084e51059194602a804f1a862f7c1fc8d3a8c3b01540278c0e8c3745c47ac4527836203a228cc419082616aa166c6590599145e24b9000899741c40d6441181b2399a200c3510c36187c3f186b4871f0dec1de838e859f0dec1c6428788160302129c39f20fd070e040807f0af104b601b803516fd04663bb874d0cc60b9c54482db0a964952061c65906460b2203dcd2f06d6343a03cc3c7071901de32c82a3059d01d60a48efa808704fc09640418b061a7a01ec7a11cc2132a00dc01500a23c7a00cc03b078a3e4200ac77f0029005e60a8df904ae362a00ac0190036005c08c884d101e005420087fb0dd6174c41b401b80360a0c00ac015118500ce0d28c5a803701e403b82fb003201d400a829502321cec36f8d8e802f005408c80190082010c43a883310da16bc2e3828310aa21c43be873b0cc643dc87c88630a96482200ac01710e2005c08c88750066005c3b68859023221d418e8643002a006c8ba40338b621de200dc7f50eee486442a4015802e21c400b854b0066218c00a88790032006c03c854f10ce078c92d40178232005400c807700ea01e403d801710a2244c190803d0a9600cc47e8f470fde16dc73087d51e4622c201ec015122200f420888fa807b046400a89130642192c7a387f50eee486444b40338082010c293401780f201dc17d875d002e104447a8019002e212419085b71e8e1fbc73087d51e4622a200bc3210c9617a403c807b05de00f428985b11e8e1fdc3fa87fb0f721d1c3bb86eb0186152c2bb867b0a32145c341861d03860f1c15b81430ca218041b88377003201dc03a8033002e02fc0d68bcf1ebe011c12982868ca33d1c3fd86eb1df20cc41b840c385de00f403b8075035a3ca201ec041008600f429382ef01860064421807700ea06b4411834119fe1b0468540c38032210c03a80170ca23d3c061465180ee01ec260876111c9030e06188d71f3e208a01ec019007a1044421403d85de17a400c807700ea00f400b8043017e06b43c38651104634046878b8b179e18040598f131a091e1e03c807b082215da3aec1190eba104447c475d823224341778647003221343b688ad0faa1d743bb81191ef6240c3c3854b2432224a3c3c6710032006c03c81e31e051d8625b8dce807f00fc6d782b3186d015e1578c2e802b395c00a8761120e015c141883d10ba0054486807700f2495c3c388ad064621d417d82ef1b1d21763b0801900ea01e414a483d8ec21abc36d48198cb239623b0c057002a1d8472b890d24ae16dc140915114c6087443a920d1159) (q (ReplayFast.packedGroup 6 0x30dc6ba800d1b760d846eb86c11ba5077e27686de83b32b1c1408a65055604f40ec91c301de1c3438a87190dee1d5c141828506da14ac56982d7025e0bc40ef866b073a12e42e085310f861f043cb87e50cf2185c2434ad39af6061c0b88b9d196e023c4f441d9a5ea048c1b58c4118a20d843608c4c801b470c38686f705b2093c93081d903420034661816f174603444f44ac7824617a45638ac91832052455b8c50958f4bd41558ad5158e2b4a56ac285055617a41b5814106da045c389870115aa2b6c645818702e22e148448c5495b70a0456d4add8292468256dc1490d1604c419686408d171a3c32c85e9029204d4098867320ce3bf436f90cd0d16385a56ad2f506c21b746fc4ad38cb22ce459d8dbb190a2b460a48361026a04c433990cc958f0da41428daf030e05c45d18cc3158b422407886ff0e22045255bc659026204d4151844d0c361b72558cc2b0a5631ba550d1af09812a3e3e5905d23850b161ea82c4951b12144744a8b85ae2222542c3c521392a0e347869109f129ee1e28a7a94ff2edc6fd8cd1011e29ee1bd824a94cb299453d81ff03e235d253dca651ad607d46c64a6583e608040fe8d6c94c735dc0f88d8e8e2f1c5c1c740b9808e0fe41df80b8946f05344304a1d8402499a50dc6130261122625b8488942729b4508c429148127ce2a681a303422f02005c25100152236659888d17bd27a698480a693cf050437a49dd97da0fe46cc49d1878a000a4cfc3d9087d26461c3803092cf05743d08e611fd638ba489c50b0b7616aa00ac04f002924461ec909a8b47168c2cd841e84fb026c050827c921b0534103886103ce38a48da85408a4300dc8a34265836609941ee8521214e08a215ec29b0636192c15e42a9804e0aa2483c1bb03cd0aa601282a89207014c104808891fb28ac47dc429144123e665c8ccf0bd6335247ac5990b264da20f4c1e9037d239633482da91af27bc14c89bc8d2f160c30b86970989233e325831f2441232e1f783f10061071e0e390a92385231e65090631a8d218e1f788628fe3140c3f8869e918705cc67d44758c7e11d41c48004900f201c7f9489985ce198c33e4613810a3f8a2e8c18b2655161e10782150599118617b860e807b13b4230803d14ed117e1958e5a807b161c44c85d108c2117c22084e30c2628c418e8a651f8a1fbc01e89588c273e945188871139e192c14d88c28b0f226430985d108c213a4276845f0882138c5478a37118e2774509829d0b0e2a32463c4410c9615fc50948c389ce1a7244cc89908c2256244cc61308c2111c27684e909f21f6444c866f117b1b646a9489980da01bc44c81ad221519be0c58173106d184e230844714a11746223846114a219bc50044618c2611842e889ca8c27184c2e884e9088e192c45e8a5688c3184c2e8844709d2295c2308649117b446c526446188c218f4195865714c1201e19288368c2713b453985d189d213b430984410c7a111c52784e30ba2201c45dc6e91f69174632e84e30d621ad42e88331117626948108a109177197425b8eb91e39184e27484470c26291427186430cba12dc7d946138c8619742208612916f259c23c48b184324b2a456c211041a0902454c0ef229d226e0659088912f00d40688e8e912703648b447b5862a431c31d82a710b90bfe18f82fe8efb1df4725473981ee067c0af46b780a606cc22b412b8f6a1ad435b87a7207902d61009286801707c439c870b016a002c006812a911f082c16447b5900e4c5c3da904514d91ed63da8807208a224c4478a1c9127201c82287f909ca224a3dac8970f6a1a362da868c8f6b201c3da90450ebe0c642c4832913e50c0630f8300912f13b4403904509c61fe4449c6b50d6e1ed430a857d0d322872447c8070f6902de72a80b683a30c8c916821d053e195c2dd81d1249d21f66b48d650a5e355a43cc3351e4d21d62908cde90e30c8418e89bc90db455c15987310e261db200ac0151e0d219e00a91dc90c700549354861802a46e242fc0151c49087e00a821e90bb005480e4859802a48ca22bc01508ad215600a91de90a300548f34463802a118a426c0151cc5212600a888e899f00542674843802a436a41ec0151f8120de00a8fbe906b00547584833802a416a229c01508a51afe00a86be904700547aa4385802a0e123e2c0150f89206600a8e2287db00541f644b1802a12c2407c0151d511f8e00a8e768faf00547384031802a00c2044c0150111084e09e82128147028c1f9461b8d1e4a2a147c0150c6e0a9c152821d203909e61108693248a09fc13c809b013e0a3c2fe87d70c76186a3f0d09522f51f6631c862f0c6a189c95347d586461964091835925ea20649ad84788f7f2f8c0d28c708b7f16dc2df44cb82aa132a1d1c04d07451eae14f8f528f0f18f477741a9869a06a201cc0392631172e32285ca8eff198c95f45878c92161a2a1c59f0a851df627792a28edb04ec864475d81e2453a143c0dd050d0e861de83a08e5f0a7c061468989e63ab2333c0cb23b1194632c8fce8c83196486e42c98cb20b22310c4f1267d16fe2ed92de8b1f191c310458b804e49ba2c3c6850fb1139e344858a898f19d488844018c8a48d21c6c5a32435084e01d872e803300541f182131e21000e00486ff014e000c007801885ff1b9c723829b21aa161417f4359802a) (ReplayFast.packedGroup 6 0x41631883dd24ca21441be83951f32152204cc5e9073a0262071d1eb0961026600680990bd2077c07140ed819a2f62071c0a9035e1de436f40a982463fcc23b863d08fe4be204cc757001a048c2f48e5b058e18f40ef81230cb2019e23f847c801b0a0409182ab01c6019c50d88f9001a02642f58c4701e204543898701156d02661558bbb04063142006c0e300ce0a0450d88f9001a2b440aa8123055606240c380df013217ac0ff8c47006e03c408a87130e6202a4650813b020a0a14106886101da3802142cde1188e196497c890d1acd041604c85eb0246286c0718c4701523284024803703fe019c14088f90556383c1e7828525f502a615580990bd6048c50d80e3188e019c14088f901e20454389873115a2061c0c480df001a014405482cf041a041429842cf9bc2311c97c80770936359a04ccad101be061c0c480e300ce0a0450d88f9001a055409182ab18a203c408a87130e621dd42ae80991c2e03546538a37041a218470583bf059e14ac6fe81f107b61f8a51bcde918a2196497c8d69121b18f48ab88b70fc71f8c7ab40998aba0aac09180e314363144033828111f203c408a87130eea1cc456880df030e00340aa805115a60264486820d22fa28dc1ed8e0b059e37f2486cde918a24be403b8d6909370a848ab890d1ead02661dd83bf078a006c3f18e0b1bfa083424d809900ee46d2569c0e31436385a2aec0e314362b440c48e171c3e13fc70d40ed850a19aa054c155224e3fca033c00d15a20554071812302de286c05485eb03fe311c5da80d11df6328429589e907760f0c2ae808d1c02019c60480551ace0364106808881530aac5dd8c5101a202a437f87110eda045465380ed026110b6216852a95a3038c50d8e6e9593241c73292f8957b19d47324a1b8bd24cba3f2c0531579038e19580e28f2f011c5e14715819a03445bd468b81de04ba13ecd310e29038e07180e71cce0032071c0e30bd213b4006812304fa065434583df08ca10fc06480dd0dbe3e046168ac903fe31c43cb8d368e2b14ac638468b84fa038c2f4843502460aac3f2868b14362b2c807899f019203740968c2d0e2a3542565c62f1dbe00f250dc12304fa06547c0800c8d171f94091827d0bd210d4155840d143604b46168ac90d161c52564cc6f17c22e640668ac69437048c0ca810114351c560ff871517b62f041e7852a8e2b07fc0238715079e2e546348ac7811a27a255ec851006206cc97c47e581c617a40ef47158e1e045c3898e8f112e03345bd470f828604ec634468b819a2f8a13ec0e30bd21964091827d007a2aec1e9927b0c7a4be40398e65075748bc05584b081c717a407180e722f60eaa32bcc511542329a1d5c12301ce267c23b42f19f064be2071c1230bd20674071917b02463fcc23b863d08960f6432b8396801b048c32c82ab0bd200342f582f107561a2c0b981890316396c31e81d9186a32f41018ba08d170bc468785e903be0eae1d582f1001a17ac2f4932f1b9519ae026870e87570bc409182ab0bd20eac3358c390d16061c0b88ba504063312335c71507570bc468785e907550bc600685eb0246196415585e90cd6050408b87130e020bc43f281730312062c72d863d03b20db45d39143198d2ade2f5828115791f96178866b02820aac08b87130e0200342f582810bd22adc3f28157050a0db45628ac7065a05c436f88f921122ed2563cba7014e06b40468bfa958b037c0d647e5956e0bc433581410556045c3898701001a17ac14085e91fe61f9431e8e5b030e05c455ecbb5228623e255bc5e905e20cac34547158bd20e7434542f1801a17a417884ed0e2a1b7c736471585e213b433581410556045c38987010bd21c5455b817f26362e6c8a18cb4956f0bc4276931b06da347a38ac1230cb2064c13e863d1cb50bc600682f10bd639b42f4839d0e291f967f9863d0dbe0cb472d42f18bd20cac17847c397062e443cbc3c90a551c561b68d148cd700342f581230cb217a433584ed0f2e062c72d863d0e2a076607381d88f2f17a436f8c2c8cd70cac3354757865a4c6a335c66b001a17ac09185e90d161c561b68c3a8d17396c31e8659024622dc798466b8bd2048c0068c2d0bd630941d5c2f1073b0cb436f42f19cb618f417841d9887e267c0ec42f1824619640ce8abd08f90036195800d1a1a003468e427d95762af40ecc3df08f5003609182ab001a09f461b81d9030e05c45d18cc30407034456241d9824630dc0298e5b058e18c431e8e91040639940ec85310a8232145d180d113d2022c046808f10a22fd466183ab239d09f617881230bd209f4196818702e20e7433591c30e261c0434591430dbe3352345c187065a1b7c5dd466b8bd2314462686c10db509f6178800d00a6048c72d8641058e18c431e82a11d22080c7328fdb0a8214c413e82730cd6470c3898701050a0db45d4915517f919ae1b68c3c84fb0a04091827d073b19ac8e187130e020dac1ce4531824619640c488b70a6119ae1b58c4084fb048c32c817304fa11f41be8030873b2eb48a18cca85e34bd414081230cb20aac178839d0282045c38987010cd60cb40c3817106c21a2c5c2914318a919ae0ec836d191514c68be8ff2873b2b245658ad118310bc62f4836b19262d2c6fc8149156d07660a486410261003697a828102460aac5328ac703b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a08ac115182e04f460e463589ee45ac8d2462b885226fa2aac3e30af63e6c04182ce8a9b13c40b54077849601da295c75701aa03445c9442f8052494a210c2830dc50ed6186863e875710741ea81ae86ff174412f8d44858f2f841638c6e84bf097c4b5855312d10b3e1ea8f20858f069469642bb982e30840d28bbc84fb09f46da8c8f05ae35fa131ca0d143228541318a1684fb09f463f82d318e509f616a82d91ae1098e272911484bf156c7d4420b84663f62085c10b101d06be2f18421083a0fa41da40ed8a9a27cc5e381a518a5003e0d780d501d90026004820b001d092e0ff81f703fa038c6af400f80761bcc37f80a7001e3e42105c6ff217501de0718076822f144431f40e3a172299203bc1f90402356a033c3810761000e00180671a1a07ec66b4003885e109c69a8ab10ef604543e1852b0006318a033c1f904023372006c00d00ee045c033877915ba33ea033c2ab001a01dc00080670bd2196409181170ef2082c0718173031230cc6cd8b9f1972159451e420b886a03744cf840d159611ea08bc77900ce038c0c480770002003409182ab1b3a30cc5f68b9f0286243408b41d98c26437a082cbed1972067c63d40e3801a01dc51b40b98f7e34ba03bc0b904223f9405c82110002019c27481230bd21de4071804f01b60a54195821f04c6099c9179057020a065404d84b1201e24442f4821101b60a541358263248e0e24002922f009e026c258825f0cb201dc15d823503b218ac114837f0146429c1f68519077604046278e15194a3624710824b04f90766587863e80ef026c03b816a820b098c02784e90246076411d83ab0c6e403a071c001024619642f481050416244421a909b08f60cac03991ff0c6a18f497c80e30329082e08287790172048c28e821105f2052c01e41058ef202e4108800100ce048c2f481931d3e0764055863d201e041431885e9042208cc74f805b05f203cc0a58fad15921f92071c639046a072c07141d9832608cc97c40b98bd2196409182cf00ce062c72d863d03b200048078631058e082c072818909d213b415582951d5608d412680f30dbe11fc7d689151592155431b87e310da2e046248c47177e30e46228c51186200d40a280b88c6f18ec31b804f22e22154970486d90da01643f1855e90db05040a18dce8fc71d542178bb48eab034c0658c088abf00dc8a242cf8002048c32c85e90abe2444167847a8abf048c033855f00020aac3bc87548aab2b242aa8d8b03e6375a3aacd471a9630b45cd824b0286430c08b455f832608cc163427d83ea14aa125c0d31735077e6168d5519d607d413e40a98bd202a20e7c3c5049504560a0813b18b9000600085e900ce0f7c84d8659024611640ec800d03be33ea000c1cf0eaa1f8c2af85e900ce13b436f81cf02e60624232800d02460aac6198b9f11f203c408a87130e021dd40008d9a8eab019c0e781730312062c00681230abe1de46c98d9b1b1e30cc5cf8cb90eba159606987548abf1cac0e7c00d0bd2019c27686df039e33ea2aac5650abe155454841cf82460cac1058539039d1f966168cdf19d6347c4368c70839f019c2328fa50656048c2f482c7039e40c43f2403d97c62e6c046803c8fcb00343f28a378ef233ea3f2c32b02460b1c033846509da08cc98d8d47173630b406987e48003368c6cb83cd000246b23f2cd351aaa343c5cd8d371a8e08040a080028ef7309469a8c1d182e2dfc6158c23027a28da207c40f24f51de62f481df00cd19064568fe480cf1f94033805b0656048c3208ff308ee18f42258e5b02aa3fd41cb46418fca055c0068a1b0ef62b4456a8b9f05f21f940d680d906561904098877895ab1f94569c15715892b4639587e48ef71f940ab877a8fcb019c02d832b0246067456880ab0656048c7f98477089611343f2839700e60eaa568c32b02460674056806700b600342f4932f15a62b441198cfa95a3196497c82c70c7a056423e88b715a12b4e1058cfa95a347bc0444ab789fe367248ac9151c2e0f0c7004915879a0efc70547798246003461982ab0ef2245251ed1c3022e050c63c4a378402000a105c20b04220b1a48ad1c3022e050463b490d8e261c048de47798e261c048de8bec817314bc05c47579712034c67945b9979a032c5c4451d8b7214722e8c4291291085610a8bd88b73034c0678b7a8a3b2e4c0658bd8850b32d45f1819f18e108562dc8d24835f41d47b58bea8153284c2ad8a3c813313e46a940678bd20cac05485e100cd025e42788951c062452033c1230cb2396c163863d00cd00f65cd8c2d13d231c2006c7790eae18f4091890d0ba2243400681af042a17a47348757035e026400685e9065600f42ee8449088e113431e863502464be40e58285146e025c28e93152409025e31c8635012e4a4a51bcfbb1a82085411182f909ee20cc042851d2449243600685e9065602a23f1c2151fc91d5e0068757001a06bc10a85e9201e0f7491282f900de087a3bcc00d0eaf06bc2f0c15921d1080e03782f8835f0cac1014105820a15c40d78e38820b178408247319872321c5d28ac717ed15761b09026840717a4006820302460b1c10783e31d5615ea298cc87198a067c5fb449b9a3e0e761b68d0e8407080c167c63d08bd0a166a081cb0961080e2f4800d0246403c23f832b058d06be038839510a1) (q (ReplayFast.packedGroup 6 0x17a43f08a1b03be1b140da820a83bf00fc00084f702da054c260845d09ae3cb48d9922708de11b42f487e114361a3c0ef820b8a52294a0dac00102a613dc2608f9d08ba00fc26b8f2d2366489c825846d0bd21f8450d868f03be1b0c0918e650bd214540b68167036a491422d8f5c83bf1174237863f036e118a001c68f0d8e000a0cccca11b0e0b5c6e540038c7e0c348114001800600fc0ef908d1436454c20b841309e643ac34785e902fa05ec8c1816f00020864489855524f606620efc03f000605f40ee85e9143600fc0ef83e300061a3c11d8ee3045a483c77c85dd0ce2244c32a84d7071a082c18680e08477077c01f80030bd205ec04a81dd0d1e489c2aa8f5b0caa16ec338810924b2267a0efc03f000605f40ee803f000617a43f0816f03be1b1c13184d702c608ec1bfca1b1eb908ee04a822d0475098e001803f02de286c2f487e10d1e098c207927b24b614f47ae426383be1a3c01f8003012a489c3628107000205bc50d817b1c7a066625a87e303321efc6a7410783ba1954084810683bf000c01f816f143605ec2f487e1244e460477c81df04c613cc05c837e84c71b3431186310c5e1ab47e888b7085e0e5a0efc16f1c7a02544b481070466058c28c80b91299041e4b481cd133d000e72b8cd300061b1c362904b212a0ed42f487e1007e460450d868f04c613cc22c809b0aea105c98380bf04e614ac56881070a9203847ad81de88b300fc8c08cd30bd21f84582426399a642542f487e1007e460450d8f650a3a00f2001ccd30bd2286c77c8f5b0002489c8259095076a1f8401f9181096a1f8c2e884d308b211940bf846709ee10bc0cc931310ce1bcc01581e7236214a4001826290cf02e417b8f6904bd174677c85e9033a17442f184f30d9610bc311862f0d5a22dc1cb923f1eb917467b2851d0172174445843b5807e05a401f84f70bc6489c50d868f16021164233886702fe2c1c36283b4960f08743f54b0199a60c9c0ce4adb84e63dba564c2d7193508ee11d8e7c916330245da808d159121b609d8141190d11ce312863b0c72208a169c8b11fb60912005cd9b1b0e372c6508c09019a04f4005423985b20b5c6de41c9992a31d41698c86833337a46288dd7055e21b201fc199244e42542f484e908ca119c23480010392286c71e868f096a1f8c8a584f7032a178c11c8233045a02ac11d8fd9200215540858adf0b56103c01f828504bd00fe6f4803f10d908e684a914b00021f8c0e48a1b093506660e48cd30332051c0a984c11f3a46cc84a846d0bd21f8450d8e3d047211cc27991a50b2e3da4529cd4701523552239d04b212a286c2f48f5d22824b1c52984731601294e142894c847308e431a924d129a353a3dfc7970f7e13945294997933613944cb4acb9812333c0cf8ca088e711cc6684a7f84ce3a6224dc49b19f523de4aa855312a118d665a8c71034234ba1ddca7f1c1108e627b8635234a03b42cb85d11ed2097c70b41c9943617a456d8acb02a6130484a845b049a06340c18f9d07760b3c8d9814708d211bc23687e111ee395c583924d04720a144a681c904be29fc7034b0789ee18d4261851d050a2b52580c25f1c3d17ae5cf8bbb0bd62ed256dca1b0bd21f8456581532366060c7ae4acb95b62c042f48a1b160e13a456582398bc6412c84a868f228208e4366862d15bd2c1e56d818b0bd21f840c99001160b147450d803c9603286c56d904b0bd21f8422c8467000213a40c58b0109ee178c20b8b051eb63d72582cef90ce239ac2a4830704e6443c8944b0195b6062c2f487e1032640045804aeb95d630ca580ca1b0a5600f256dcadb19a6015a56fc4131c912b6e50d92150bd21f8456f86230c5e22dc4fa86c50982056456d4aeb98a217ac6234adfa12a286c8a58adf09e62b2c5758ae18ba2351a56fd09514362b7c8a5819703ba1a3c27b823f15c22bae800828495c3253487e4adf8d961b342cf91a495b7286c03d8cfa95ab17446678ca1176a03dc84845199c26367c2f58e1e847f454c11f82190a312b462f4850d0a164a14574494d92ae13944a64acba11a13dc274819701b218d2564cca1188e27a45da4ab1813629748f54a9b98d606945ee4a9788924c42075c90304e603aa483ce65120e0b32529c55314a52a4e45b8a3c95230dac677410b8c7618e4085453d845a08ec29e46378d8203b2125c1cb006108ae024863683f708e4115407780ee092c6ac81fb1b1907265d981c9180d103e7ce840e93cf34c457b89e7157d29962dd911e8fc705643f14a5d9e7e168a51ec44908aa43ea51bc22d047616aa50cc5950b4a091a50bc597200928562c99298933f12c44cf4a0d8ab6154c52e4a058b7622c412249f387aa0eda341c2e514091a0610c809c80cf1a3c92d927b00ce14f230ac6810c2a1a0a4f0ccf706d634aa4efc6552651267e32a9329006126468c9919102d525a632a90bc9223179413d490d87da107a436c9cb139a271c88a880f939a13944e147e58bd227842ad89de8fc744ec26047c3806212c41c347bf89ca295a28ad1b10caa074a131cce71a0a349428a82d304c5015e0cb8237033100fe3df803f00ae357a3dfc3210f2f2a5c54d8a928ef7192c83d4047809a012c0238be6822f46c41c581168ef300341794757840e241a379c09b260e104c8908990879b0f342af4637809a) (ReplayFast.packedGroup 6 0x2db43064061891e018404c85bd0dba1aaa04cc68d00c3026442f80610db602641858d1f049621c2185c6db0512354c27e84071a3e184c185832e86c7251c18d892c865f43647c58a3306362762185c14726610a261448d4e84d7021485140618132217c13580990d2222f427e83eb1c760d8c36c8d2f00c224fc18e898e858b0b141b4836719d90b1667f836d19e10a266a584ff1a8d026636c809884ef1e9c266424b9fe6048c729863d089a112c0ce92f9012a092a135c6d91a3d09a606e92dc846f17cc11b42678b2e167c307426394fe3d4430742618cea3e4a12fd12b14c109762eb923a82b3056475942378bf616aa109cc9b194e14bc63a41fb87c60f7c30641c38baa15b42a0412d87be478a081c3e307be1842075c2ed05de26d206bc04f00aa1072020c4e5008102de4d08a0313a619b454040a98d3e1a5c34e4041a6460ce409587a9100213143738040812738ac3b54003800616540498a1b1c81024e00180930a1617a405b86df21163d3c0548b6a816f142c28685e90db60a2c845402b955a2a945518aa90a4e2aaa013cf4922e1000e19780030e56009c2f4802b22ee1b6c0e180b70832104c07540b7804e070c2778493092e00ac8bb85e90db6000c39583f50126120405c80d702f605fc0bb894d016d035e39580b90e5608dc4a68103032e11b406b41038a3a064401e40eb961e07ea015c0030e56009c04985e90386125c24a849309ea1b6c081826701d612f425f8263025a05fc089802a825b0a1447b8d54804f17a436f800303861254109804f14fe3b9c7b3812d0d96009c01284fb047f13a41c642138006024c0e1872b092e12fc0068eb30bd21b7c11f817b02ee1474109423f8e5617a436f828515c1084e2f487311162164c50941c38bd21b7c0e1402b861600aa0e1c0030e56354a096c26b1d31040e193836281d709a4130854881c7097413485aa812717a400183df213500ae1448362800717a40018093000600ac0c58b0c80f71e7c239402b8006062c001817f01c6000c0c9802b0bc2000c015812d08d217a40e1807b020615c203dc1c3000600ac09684690bd201ec08185a680f719d425f83e315c2351c6a98cfb050a124c210807b04ee03ac2a441c380060b142338447093a125c5bb8e890c7d04b600185e90056097c21a83e3087e070c22386751e9e01b4109846708d208fc587812d081508fe01583e3000611a412f84bf047d097e2f484bf0006119c24e8497058a084c21a842525a908fe6168aa118e1084e06e917a831b0dec1de83a4825b11bc1b04103822a04b46a38cfb185a343c5cd8cb518e246ac0fe80490dfe2a143888d3722da21d2015c003031617a408184352066038c0018465097e119c234817f042606341ef85e90056097a109c43520660f7c532418d892e12745bb92d48207038c001818b1eb9038e00185e9012500ae6a9802b0509038637e91ac800717a450d80030a1a142c070857115d103860018a1b0bd20f7c7988b0c81af384c70483bf077500ae20680e28007000c24b8a1b0056061c6a9402b8006053477d8003092e05340c682c50922286c2f480d72346452c0c1807f038640c47dd865508fa04c424e802b0206433407086930b3a15740f1418d943606341da8002831b000c24b8a1b21c2354a06bcf87032d000e50d85e90006035c0c391a302ae452c0c18171097a111c006807f019241c40c6842f038640c432a847d08fe084c565823f140a3af211fc5e91426164c39842138426253429542138986393456a418d81ae00348a5907100fe12f40b8818302ae468c0c38003143617a4352845a81af000c50d857b06fe0f8c25f800d232e084c0bd818d085a0a146a980d7211a240c11f823d159e2bbc5a18b2d0a4e2c72216c42d0a57328c5508c4a885b25347268ae0842700348cb8a1b042605dc50d91970a56351c6388cfb1a1e30b40fe842c8b270bbc31542138a56065c2368d530926084a1bfc00306fd15ee0018a1b0bd21a941bf83e30af615c410486751c82164c2a484931aa5116e818842f88b610bc5654003943617a41ef90e1086a2aec8bd80dd1a9e3934197894d050a05dc001425f84be195a2d3d0310ae2082475e43b5892e0ed2205c0ed081a102c8bf428f8c760a3a2b2c0d313a1155601385be840701c41014303863a0c0a29ec13b0d1514a622589de8a3307bc85b4515861a1afa019ccf100662f32237c823060e03b222ec33b066a24c2030c34100c110962ce85a70849116e575842f1542328205bcbb71896304465180b70f95038e06e8fc680ef038c03b445981221ce2109cd0f19f631c469f8d3703fa084a217caeb11f217ac436840f8aca42d21dace150dc23682178c9e11a150a2e50682f081c303842ce854885130a2c1448088872f05a427c438d91964692178ca6914c10b3e09182f284c70f8c771423b86da375a0ccc0cf01aa2fb2005c199001508b610c8910841703440698d9a83bf0bc474140018002286c21c4003800600f20dacac91b0900fe2d787cf20f5000e38a85b8800317a43f0803f000203ec0a98a1b08de11740da84f3212a0b3c001809b260e077c05f400389e6178c07d868f14ba0bdc20f8ab10b5205ac0bb87eb0d8a000a0efc1771ff906d600085e90fc200fc0a98a1b236605b40da850b14a506d601f800102da054c8d9846f08da))) (q (ReplayFast.packedGroup 6 0x1c0ee81230022054c2a580050712166c2858595002618347598ab9167e097c57b401b8a22143c003801b03b900ae008800703ba16942ca85110a1e2c2c9a9934b041e046c01880ab0489006e08d80ab0061004e286850b0516297c9b68a66802318cc2348007802201bc003818b1dee0f7a003c4ed0022004c037806d00e6006c2608b0d000e1cb421b40078022004c0378b0d155e166c2ca802b0c1a00ec360924b000e0d9a01dc6d9161900ae50d88c48037006c01580a500220b040158497002500ae0088ac3155e015402980510a1a2dc45718b2b151a2d9200dc0110b4a18ec00d89e502f20c54586804f00aa168c009806d233a4dac0d1401b80222c340098aaf00de02bc925800680272abc02a80510c5a18e4285850d2486489c2b388eb11ce23a42a78b728023004c0c280111611004e00d80130056062c025906b0f89006e00d85a50b2a091c015c1890025006e0c5801380f6004c00d804b0076006a009c01b0272006c03d82311c7e004c0bf87bf002201dc1468291033604b4015401380360cac009407b8c7605f400d85110466064c97c85a50a1a279403d858102b22b9455f8af115ee149c579407b802238fc03bc6df16e9006e2d2859500ee091c03b934501d2166c2ca817d00f6083471f80ab015a042c4f2801b03f61b7a03dc5a50b2a090c03bc11703261f2c0bf85950b36064407486a30dbe183400283890c5a1694319850b0c4a0cac12282d100ee27940fa8ad700f507d62388ae50f9e2afa08bc1930b2a06442d2811704890646285850d0322083c2bb83e313c906460c893450c764be489b41918b4a16540c987a9048904b60028b03157e2bdc0a0856481d32dd4008c12d002206140c5818901d10046096801102732c3471f80a4802300440c58189030a04b4074d08500971cdc2b0401189da012c0088b0d233a0d9a025c12d01d200ee108853913c9004e0ac89e4802313b40968139000f0644118819302fe1efc002838920ca004c36f829103ea0b0428b8007000a00ec00881151e36012a0d1c1a315f5004e31d82cd0b36165400947bfa6a6279209cc12d042214e4160412d825a04e42d28595031e091a24bd19d15f62bd41b48af882730644096c4ed025a04e41efc5a50b2a06241234139831604b64f2812d0272125c50c80ab07bd04e636f8b0c825b04e4586817f03262794316859b0c7218ec31985950c4a1b7c3068497025a208a09cc9e507c6487c10781930271068e06281a308b902be351859b0b2a02ba074c1512495012e3df802a800f012c0038b1f16222b040748ae68027182400947e1919a139445c41f58fc208040fa8b1e8fc32ce40f98b2886cf2bec57b836715f10f7e0be810a84d30f7c21b826900da4d1a3e7c005071203c44f342c18322279208bc005071218b431c86330a16189410682c1022d1f2e57a80d1154d1efe844915b15d91ea619590b28de7083c16446a780e601b421f45b58b6a1a9a24bc59b0b2a125a361c5d70de517ae2248fd30d3d10d61fc85ea85ab103421a41c983920b54361479795061ea224bc4970f2d1ebe3488e74891f123c53141d3942a090450b8e9503a51246248892305da24aa3d4c4f91d8613f23d3cc5d034232a23cbc1fb2335183e2ec85ab0806183a3b5cca9179e067c62e47398d2608742fe85aa8e63039c7394721880608da11ccd830472325238ac4b70cd91c3e6f28de309fe3782379c6110e42183a370c4491fdd0cbe1978a768dbb183c30885d50aed0f767f783dd08ed000e00180008db7175c2ec84fa8b3b188c2ce46cd888e45fc43084ac8d870b646bb4013a1162b3400946bf8b323ce20f2c53b03c91ab6223847c8d071a0c7f4468b8c7a12ba341c6230c4e12b2075c68b01d61a0a24ac70f092a04fc60b41e983d20912355c33f0cd23c5476245bd9c7e16f21a1c33906851a962a9855b134d16f610e85bd142a285c2d5469f889211e234bc9b705da275a346d13914d91a2e07589d48cff0b941778a08812710a428187b10f5e3ad4049466d947610a452542cb9ec20b2c3ef858325b1195e33087ed1f1a19fa2fdc54b073249ec51445f5838247a22f0c9f30bc1139e22184e68be7191c44c45eb877e1e321b5cd2306d6340a299c55305da0cec29986190e9d16362db858c8ba317444dc82ed13b5178677f83b88ba30bbc4ed82e5141d16fe17689ee8b733e3492e45a78f2e2a522cec62f08f5120e19984828b27190c33c434386864dba241c64309050fee21383fa89070a74975857f25d2120c3a5877e8af70e04051456d853a0bb443c455d8caa148a08cc299023114ae172932688d318b423444cf8bb60a3491d44cd9b72324416b8d80898b165c2cf8608897f17b495d4103820627d224ac70f184d123e0f981fd1add117622e848e89230bbc1728938891f246c199891888eb0d0419b833d130111ce26784de88df331c6ec81a1191111a6312863b0c7211d2233c1fd03fe36ba0d1cae503462aca1b1c363063a0c8449244659a2e349c1b38d0688b722b412082c305f510b62168bce889b023c0488b7c889710142ff85f523b510be2cc85a10c1910b665481a319fd0b161628d11152233f2205c6070db50eee54d8d28876b0fac21a43a581024b8a1bfcd271a5213fc692432f945e29cc0ed89fe8617190c81a424b8cba435c33d4099a1de) (q (ReplayFast.packedGroup 6 0x57418087ef20721394350423d82b61bb2118c3e7063a057418083370fde1fcc83d875f0c2e09da098c081010a021c098420b9a4a1b046a341d3867a0ccc4a241c59fba418c33981c4830f0e6c24e9000828313c400040118022080c5fb408d8e2e0442008c05300a22f1428780110282061c0468bbe830f048c0a0805300a2143c42b414182822f940c3823d04662ffc0ccc36d0115061e155802102822f94008805300a2143c5f481f3178a04f402a8c0500b22df401a8187177e14f4157871f17fe08c404580d1112e19ac1de8c1520fa300a0c3c06f16fa004402980510a1e2f1409e8be302da2f2407b812f0e361bf48ad90df1811050615882ad177e2ffc0c18be2802301445e28055180a12140088c0c820b0a54045408da0be14f2045c08d19f6061c0a0808b020a03643b8418799f60504045808d020a31ec65c81a11b2a10446c78da1186606645cf8187236e454c6c98d9904e622a46b7870d05ae1c648fa91a31b3906666198cfb0282022c0468cb91b42041406c914b035a367438180850e26478c38091ab1b3502366d08cfb028231ec0b6816f18662e7c0cc8bed011a032c4f4419999f6230c6cf91a323fa367427f8d9a811733ec0a08c7b03a6367409f8363041630cc6d084bf090a36640458cb902de224c2b38b9e811733ec0a08c7b03a6367409f8363041630cc088870d0e461c1c25f84851b3212046d0819909ee130c0af845901164a445f64199882e066225fc20b186633ec0e98d9d028212fc63d420b99f6053c2ca8cfb030a367c55b81d399f6055c86f856d1b3e33ec0c48b9f02e632e40c28c330316364c0e98d8f0eba1c4c380820b2111074e67d856d1b3e06240c58173028231ec0c28c330276399c06484ed03a515b667d815721be166c67d856d1b3636842d184930b4a2fb44ee90968b4b468c67d45a399f6166c84a8e668b37363c2cd8d9319f6055c0a08c7b0b4630cc45487130e0216946cd915b15a62e7a2d2d0df19f5168e2cd85a309c614d68c185348b4733ec0c08b9f02da32e4047836302ae057c3928701235a16522cdccfb028231ec6c7813d19f6060c0c391a318662e7c1b185678ace2fb22cad0df1b3515b65cf856581be399a29ac4c31299105629a84151a4106665f683f5080e41dc0cc8d9a86c7050463d80f701de15b465c41418292159456e875317da037c5cf81410dfe226a0a0cf87186642b48378d8f028247b20e9ccb91b262e7c2c0871124be1d7415582b31b1e0d8c6ae820d218e074a2c0c6ff211115b60b68c328acf42948de41d38556074a2b2cefb197108be077822f056244fa2b0cbf31b920fe46e244a1894237322a1c0851ded14ce3aa8e4282c30a9c0b08f788a4f395c5394515801a29b2288c669203508fe0b4823e826304c4366450f97d20b5c5e2450d82b6150c8d3440189a60a121cdc1c51e2d0dd61cd855720d90dbe0e28136865b0d943e443019cc2057419b830112cd064e0068a2a82570b94190864b1c5a0dbc2be91030ecd027e1a8831f0c0a0bfc3f788011c8900ae45a85110cb2027c0c98375149e00ac52284e9089200340918691043e11f445b8a4b21ce091a015ca5112960d14272802b02561bb47e68a2283271444200832d0325100604f85110a1e1b642868d5324c613e20c9c09f032614421bac32d03271964967409f8a2219640c98a4f065a16d404f41938326288c288894b063a22d410f8a4713ee1924974876723ca29320c9c5111ee626542008375149e175c93181d1245a16dc5228a4702b6064c2728fc507ca3f9a288ce57149e252c4e0832113ee0cf4172927508121da43b38a4b0dce3d1c52385b70caa3b4c526450d916a48b40b987d488034c041baca4b050629344a5834113ee0bb4299837524ee29244e081190ed10dd61ba8a230a1a15b21bac2ed06760a0c1ba87690eee10040e88a468a1f293c511899513ee293410bc31d042e3bb47308765066a1cd2286c3190636270432c831d1c4e293a04fc00d1495027604e809f018d142e0a781490d05137626e936d135a156c4d744dd93561a944d444bf827e03bc85844a1890a371224fc6592461125e2db8192891b0c844d944738642270a238c4cf08d3091c2028eda8037006c97b409f813e0562002c0050f5d112e002872087bf00143cb4367800a1ce21a5c0050c1d0b86002844a8583001451b4237800a08da071c00501c50a460028ade851f00148674265800a0992114c00504510a2e002861a84f3001496b4275800a2172134c0051da1097e0029282848f001471d4245800a09d20fac0050ca10426002810883bb001425041c5800a43320d3c0050a29068e00287fe81fb001407e419b800a127a0c9c0051cf106460028e7c82b300142d54139800a18fa096c5db0695001e2db821d000d045e32586491389042e33082ed0252123417040f5867a1dfa074c1291d8e31b2056c5b90cbe02b2013ce99000a036c01340af867a069a056c5c1254102966858d510cee352203dc28514fe18d203bc67f0d2d012e25f841c808311cc26e403b863a1d6a015c31d0081006e2db828e8027176c13c40078d261ed2002c007000a07740c080f4800b1434002805300aa2abc9ae88c08023120491340058036004c00381dd02460044879800703ba0714240800504d24d1c1fa840d0f3e45e45af40138056) (ReplayFast.packedGroup 6 0x14c0278891016a2222008c331002220fc00bc10d11ea097a008cd4100aa014c027805100e201cc0228579002e21140088213034a204200bc0711a8201cc0748579008a005a074c04510960cd44554017802e229c1a68828802f0cc46a080e9069a005c2a9882683df0bdc72040178662014c027801681d33504029804f107628a405ac553002d0116198868f021a23d42f2821902b100f6318903a8017011401e800b1166015402792bb10fe043440d8353107d011600580131be201546f683bf009e004406780531b06014464a803d0bd2011405a8c43006e04ec21884350f1607c40f786fd0116358c8de8233175d02d600580131be201546f683bf009e00440288c95007a17a406784310f121e2c38386fd230e46f46668175175d00f6005801300aa013c0288011007200f40d29305193500f601e804f0022015401c8257099e204201ccdf107f237b2005c01301d2002c01c914911c100e60058013016a00e20dac905109e075c44a412f835a33aa01ec04f002201540298d8507f2361a005c00b01d200f44718013009e0044037806d00e201cc41780b3099e214a01ec0e9002600f4310807100e6350436181b511a604bc46f41b580de3bdc09e403d80e2004c0398d410d8603a40378055009e3bdc7ca803c827b013c02a8f94807b01bc77b8013009e004402888d5103a139403d8d471a9e05f40bc80cf007904be40e888100de014403882ed02520be464340e98016004c0378055009e014403980d70bb2118446884f51dee13047c5802a8017004c02780550016176495d846107ca0fac8a480e9121e1974478833100de013c02887e11dee3f240ad8285105903a6198804f00aa012c2a592bb07d645242ec84610d5e2324822865d0c86200c3bb8679096a22e43f08e050dda00ac0ad850f1ef24b4a005c0132292002a05ac0132291002e009804f00220cc4029805111663b24402880310021ddc005812f01d202d409e83f91942361c16b8894827b01540298051036a225205ac65d0f72173c3438013009e0044198805500a601440388073040602d42a585770b2617541ab824b07f20f2c5b18d85036a07cc443880b0b6204f2125c05500a601447008ca11b0e121444140b58b9e1a1c02a805300a224542a288bf11e6141c2d880b5027a32845458d86827b013c008805500a6011402880cf07f20fdc64d8d85036a0bd409e825510c9080e3e08013009e004402a8053008a014403880730a5a0dd43ed8577042604f4125880d040609f470080cf143a1bc437f87330026013c00880551c02033c0298d850c22146443e823322aa2ec213ec3f90a5e361a101c20320d9092e2a787c704070fe470b400b8026002c01cc90f007204be02a804f025e004201cc2ed1129002e00990a100162404321803905da222201cc5cf009e00440378055049600e42a5861100b63aca005c00b01d104be101803881d3004c07484cf109503a6009804f002202cc41540b18e321bdc5dc812e80170cc476488030eee2014009804f002201bc02a80710016152c02d82fb086600e66e583f91b8d002e00984cf06ea190c33287c1009e0044028867b20da164c3e982e30fb605141fc8ca105ae20e49818013009e0044029804500a202cc058800b0072359c29982331769004e21186950db2108c34a80e904fa1b7c037806d035a13c402a804f0d121b0402880730406130400980ed09a60eec271837f009e014427584ff263909f6074842308ca1b0410186950dbe1af41b38013905620740298051102a0bb413e841d06660cec40b801310210d9e037806d035a007c00e804f00a203b40b5821d003a007c037806d035a013c02880ed02d6404c1b3807100de0bec2e8927111090d9e00e801f00de01b40d6804f00a203b40b5901300e20bec34a86df004613941dd817f07e60d9c162446588461a5436f80e90d8201bc02a804f00e613d495d84c10b5200ac34a87e100de01b40d6881b00de007c00e804f00a201c41dd80ed02d605fc80982f90ada12dc232456d80e201bc17c8891097e49c22b3c4471569131e00f801d1e85108e07484c71cae1b6436f842300de01b4027805100e61b040d6882d0ace13d426088ed096e4c7a2b3c82d00aa014c02788e1002632b41a0884e884722bc36c86c1084601bc036804f00a201c403981ad105a2644076442380de01b402a804f0d1206b4416842311c114f6029804f0bb609fa287c05500a218c434544eb80de01b40278051035a0852263ce57121d10ce17782ed10ad107602a804f1b660fe45f840e9a5ce350472b804f00aa1074029805109d6238446c881d0ec2223407488a102d223542728d4d02fe2204766884103ae33a2074c051009e015420e881d111a007c00e82fd02d6188446980e911010d461a88ec883b7076c4e5442589f63af427c4209809e01440768285233a2232082c5e900da01c41268283020902ee2e285ee802b40cc1f18ebd041219d42ef9265088e4adc0a68089002a107405d84c6802b111c95b814d206619d42ef926507c63af410480890866005481884250caa061a273c56b24b512fe17682e51395127682a8a6c882f19644288138877b1394273439ba1aa3e142f94363a09614e2158c87105620c6c4e642b190e228ba156c64313950a5610c828d20524234780427790ee0c7442d4273863a)))) (q (q (ReplayFast.packedGroup 6 0x272a130c26b21bd097e0a490de84af0c940e341198c86046212ac33706e20bfc3b342218bae125a036c5db053e196411086930b6e125c146902924523ef40368073211a04e455e827a84a32a7499c40ad8b5e190c95c839f0f7a164405686e70fa241ec1b689ea83c30c8491b8e3282330bb4974831d0ece49d200ac3af002901461ca8030808b139432182ca80770a0c045401f803e138c01d894c803f011400f87ef1c561acc3fa805112b20cec08c403b803e085c0f0401f8c8e00ec271894d04a21f7c5448e330a96007c4a54251a5d2078649f804f864e071a00fc03b129a1124271891d003e4acc87a81e1074e0eb40ce812f047a124c08d8fee803f00ec271894d1c9a112448e895123c2007c4a789590caa179474984f10dbe09e429b855c80770c8448e829905ce01143fa87470eee2a24719854b129600ec4a8804f0aa6254a01dc2e72566075401d400b8016105a11fc00b047d006e005801a800f002c003424b80162432020c00b008101860058060847b002c1c641078016041a116c00b0f85087e00588068427002c337420980160d62101c00b0fa90066005801883df002c4ce41db8016218a0e3c00b10bd06d600582748363002c42c41a78016087a0cec00b08ad04f60058854825f002c231412b80162132089c00b10910436005884281d3002c41e40d7801620da05ac00b106902960058832812f002c22940898016069a039c00b070901c600587c480df002c40c406d80160fb202ac00b096100c6005803080a7002c04440518a56254c19d82990cc60b9c4a8874f03ae152c16d874b0ea21d143f4804f8c8e25441908f7b056a17d44a740458642415201dc64705321204331869d0fea1d1c3a682b7151e0b7a011c00b064a1eaa00ed0170055005e32185af0d3222ec3fc401388521fc2008c5d702b1002e72b80170022004c357800b0db20074416401f867e04ac17282990cd20c8432585c91d7e2bfc35588030e8e1d3484382b71e7607dc0d881c6802f002c00980110d5e1b6400e807100de005c17d801f1026205c41588150c960c8419f82dd016a485c0958365061220a41408044803f0ce418e801f0043233c0ed401f90ae2244325829b0cba484200ec06f009e014486f8284802f005c00f801d0022002c0368053009e01cc198834304fe14f42f3843c803b0074005806d00e610dc2ec86a6803b007c00e8f4d001601b4039828d087d007600b80110d5e0d7c010801d10f5008643f8669053a20fc1a7831d0c39007e00b80110d5e002c029804f065608641a1835f0c3a007c43d8839063a376c6bc8bf9081609446c8401f8022005c10c86af06be0d0c00ec06f00a6014403886d905f208e200bd22d0027004c44f801706524b4400840178026005c25187e08027056c008800b00da015402980730672007400f803b209a3bd44048ebf0046004c21e85df0a92196c35a40138d5e015401080a50026025c1308303057a239a01dc15b002200ec43b40a584320a34022c5db1e99008e008890510d2027c413401f802e138c757401d802e1d8419584e31fee002c03780730246067443987e11c9a465486c4017903601bc03681ad002e0044357804f00a20074269816906c20eea00ec017003a0044357800b00a610942138e4f0b92230200ec3450021005e3b08d531a9a004435784ed0db1004600892e7002d004605280170022002c037806d00e600748ca933d09ea10da00ec06d01ae1b4c0058055009e01cc01180e900de01b40d680451a82007c00e816b041220b44138817102620ac410881f0e76190c82a865f05360ef2082c2f91cb503a6344843681af01bc03681ad0016181c06b860100b61b4c0388073020a03a410489910c42130486c40e9902a204440b92231049029600b806f00e203a4052410580de01b40d68d4100a601c43698895036a243c17c82ed19c10296008800b0c021a3c037806d00e6087421b844b035a4cf440d807100de0be4052856c81d30be497a40d780a6013c116404584ee011418d88ae816b014c0288c8d1afa0b5c6d84045864209da009c05500a6004a011c6730acd005e468800b00da01cc00b8f4f086d005e0158481001601bc8ca805500a21d847c540138ad61512008c6a70017004446880130016005c02288b2802f015402782f71c822332005c0d70046004c0058011002e1a542d787e1008a22cc05a83310616232206bc0130016004400b8105107d008e00884e90225005e06b890900aa013c0f7801f003a0084011801681af007c00e80210046035c00bc01711b5035e485806f00da014c027805101ae03a475e84ef11fe20a40d6811311de3ba414284e3047903a606b806f00da013c0288829035a044c20084f8816b0154027810d23f100460058013008a206c008806f00da007c00e804f00a206b405a8d53050a131c2a68001051102d6037806d035a004400f801d009e014446e80d709e605ac14240458026005e02780550ec23e52008c0b5002e20fc0088d411181004605a80450022014c80340b5808a35041ad80b511fe211c0eb806f00da014c09740b580da0d6c022806f00a2041440881ad087204f46388841025213d40154045911601141ad8105107101164458d4100e201cc00b88390af20112008c011016a0cec44540b580220cc46a0807100e615e419d80459a82) (q (ReplayFast.packedGroup 6 0x16dc124400582c605a40de8004807300e460040f18daa010a071c2fb1d66083412140e18bfa038a06fc0c50bb2068a06dc31b04a9034e348810a8103106404040cf8c8a3942065c32b0219032634781c4814f055c28540918d2616f200ac0152209023e10d81e8811b054422d408181b60a42038c1650061019604b838680c7072411c404d992a0b5c6c140439a3e02446f1804d191a02046f384851bbe010c0708bfe808702446f1804d191a02042428ddf1bce1204021806500c601e461f813b019e03346f08d9307a6101c398920700e2129c2f4852d072237a494685688103010c0268c8d010202345ff80cb033e05145d5408d8122379c0468189211a1034387408d80862d1c5d580d301a2378414c8d92810301340408c8c808701346468079187e03bc09d81110122378c0268c8d008612146ef8481011a37846f383cb00f230fc09d803700922d1c3898e8f011e36c411781f303fa08046b08d7d1b2637a40d9853b03ca105411a8e7b04b60562047c04d191a012403c8c3f006e04ec0488de3011a37841e587131d1e010c2428ddf09021c3c68f808f011607fc0f880a6808702446f1808d0e1e347c06f8bff009a323403c8c3f01de032438687190086067c16a408d9a3e03dc0468ddf07a6463a046c0f70122378c0268c8d00f230fc077813b00920f0437a8d1f01ce03c46ee80911bc601346468485078201e461f80ef02761e740468563254a37a207bc04d0122378c64680f71bbe12141fa8079187e04ac68f80e701de04ec02486f501e2377415f83a0825702446f183c11bbe03de2038de681bf037c6f340f187b203da06fc09101c2377c0788de11a3e1c3c0b98cc90312037c5d540f783da09940aa805281e302446f1804d191a103484691e317560f641f0813e81c3347c8db88931756332407083d323c503866f080df809a323403c8c3f0276103a064c04d191a01e48f840918122347c8d18bff00f230fc0268c8d2296037c5638baa8123278c68f408f83120af2040c079151e30fa03ccd1f00f23784073877080f301e416f8cc9011e032468f80e5011603645ff80df175600d40488de3079603c41fa808107f2377c1d8802f009a32340cf807f01c245948c4824d03c635f2070cd1f011e037c5d582df1992036422680e10e1103c60268c8d033e03dc8c3870b0e3a48048b781ff03e2377c053cde91d0a35f2048c2df1992347c04780d901be11345d58bff00f20134646846d1bba482c1fa83f9039e377c1bc9198811f379c0478bff019e0b7c6648091009a3234078812b1756029c847845881e3347c0478bff05be33240268c8d0986052486980f0829301e41fa84f6811f05240268c8d05be332407b80791a3e06146f2818108da2eac6ee808f01a60f148d6802b0df61bf4391818d0a6a057a0c6cd1f03022eac01a814f009a323402481270dde07b477b841100a6022c1f184668293347c0c284270e1d01e668f816d1bce01346468cc901ee097c2408d1f029e01e46ef814903022eac047818d1bc6013464680430e361c3c37e83d30596029a0a4c1851a3d01e6664804d04be05246ee837b191a03dc6f1848103f2010c898807884bf05246ee8d1f097a379c2498ddf02da06046648bab011e0b2c15a80a6829311b46f3812b1756378c2408d1f05ba052412f83d9009a323407b80430e361bf48f191bd17fd0b7e0b68d1e85bb347c0fc825f82da33220fccd1f029e0134646818d833e46845ff41499a3e0614387414582de3322095c1811a3d03c60c08baa809b379c28b8d1f009a03c45d580d304be3782078cd1f0312097c387404d9bc6347c0958bab03020b7c6648c3f01e20b846d881450292377c02683c10dea07f40fc8d93046635820a4c2df199203c468f80df05c236c40a28149236e063402c86f503da08043eb8de882570b846d88de3028a0b7c6648d1f029204ac6ef84a52382051c0168c3f2132103c6f0412b85c204ac16f82e5199104ae16f8cc9011e0b846d88d1f029207f410082651b2637a416e812b1bc10b966f180351b620e8c2c042e19a3e42b483742df80ea347a16eca7b1bb909966d881f904ca358215ac6ff0ee646ea0c6c3cb056a42646f0413f827e12146ee8de9078600d402482dd1b260b841c791250ede1d8c3ac818d074214b4297855907ea35f416f806a85c301246f48ddd090a04fc16e8d93096a0f0c17087590f3612ec94690851a3d0b8616e8d93078600d40c683a10a5a14bc2a7855107ea35f482182dfa2ce032c5ff42dd878600d406881ff0dde1b9482186f90eb20e3c2a7818c84cb36c45a381f303fa08046be8d9304ca37a2165c0d3019637848f18bfe857b2eac6f08071057a1dd40388ddf05960f6c8dd8ddc85970b2c5d542d582e63322165c7011bc2034c8448cc902e61c3a15ec7750e02034c1ea83d11bc637743db80a6856b0f041e38ddf06fa37720a1c143006e0f2c7ba429b8bd2184a14cc2e105a904c622384ad096612f41d94101a20e040409883b285131b045fb427f801a26f213ecfd70f7502ee05982830b8a10a405d87cd0e7e1e0c74d825884f30dbc8008f8719b1089e11381650625042e2279297001503d619e812901ea187c08542778c96190c28a89ca84eb051c8008137026a1f6423c8477005a02147f640a989ca02a2086c029004a02ac086426b8fca) (ReplayFast.packedGroup 6 0x13444f7827502523272158d2e700850a9e0e38286853329b452f8a5526da0112122c2452521092e257824b09ed0a462d082c1085d0a3e342901481a7395c06940f19cae03c2095ce57025501d672b8074803f395c00f42879cae0ac213dce57065d09ae72b927c84d3395c4cb410b9cae042a132ce57101d097e72b894c84b7395c8ce42559cae419a124ce570f5908ee72b87a28473395c4dd42359cae262a119ce57141508be72b89a4845b395c4bf42259cae259210dce571345084672b8a78841f395c4b0420d9cae24820fcce57127507ce72b897483df395c50f41ed9cae251a0f4ce57153d079672b892c83c7395c52141df9cae29ba0eece571335074e72b8956839f395c52c41cb9cae27fa0e4ce571399071672b8a2e837b395c535406f9cae25b2020c06f044a010418b83ef07e20a9c01841b3829e060477b929483470254255802a831b395c4b9401789ca005a02ac6590246015423e416582ca3de20c3c7151425061625b901f210212220afc15f19e905e60b685ea82a338443608dee829b0cdc19e89ee8277074c4fd4107829a0a3a069c6d90ce6475a04fce4d013e1fbc71580d302d22554520883109e23f7c53a40d3813e1fbc7308e2b1c9a25545208a2d06a229d4278929d01fe034c198815b13960c7c7b8409f9c9a1a44223813b0d3e1ab40a8839512aa013c51681a71396472404f8a6d14ea19cc27880ff252e061c083856b0261057627880d2827718a494786590caa1a540ae813b1471057632c89cb0caa43542d88a6082a31a4422386ad116e439c8e684df02b605a453a8151001a27f45368a2d1c06091c4cc4151939605444b5809f1471054634a813b85623d1a05ac1c7251e05a426880b48113196454e8089245902e605c8f6f0c6904ce62e8bcf034a33fa08fc183031611e2057c29d067a110c0ae83050e5202ba08ecda907f2369a084c5bb074904166d686c11b49034e339845501a5039e150922f03960b24103849e81bb24dc176896280e30c940b680708137179475040958942320a041c4430b1d01fe3d38cfe80e30a7c995406d953a4102034c3cb2401018617792491c65014e2f885f702b1012e025806100a6020c14f80490d7e0c54308826703a216dc91d8069142a3ef42ea918b012a15dc08e83d70459014e14f804900961844036808700fe014c2c3406d853e0412030c12300c1014e02981ef0de500de09d803680c30a7c7418049009618442c385388097048c14f8e830266012432c804b0bae48b483581d10b6e026c3048e6b0aed012e14f92f9009608cc0ca404b953a0a7c97c8e830092196434985751f0201840368d5303363fa426984fb0db6107c025807107d245cc0bc40718d26196414f819b1d4901b614f8133053e14e47414061872e354a024c06d0212047c07380490bfe08741ef8d528093039c08f810900da054414f80dd0c160c54038849b22120aac24a8061011605f46aa8d4b185a31c45cd81ff079e0124068852081bb047c073849b021201b40a885f901ba48ac161849b053e0aac030808b185a2f8c8848c710eda1c4c38080cd173605f418840cd819a4552073c0e721be399c0c240dd8d26101406e826901bd057e1b48d16823f0634084c123053e04242eb81511d0641ac0e88497214e1672084c29f0bae196434981390136035a036c29f0cb20444036409b853e196424b8073039641cc917406d80da048c0af406d843a01b41b28e8a80db0a7c18a808302a2127c036811f0bb63a0c0a5809b051a09ea04dd1fd01360a1c255406d853e0c5432c86931cca19d4084806c831b4b3436c4185823e3f820bcc1230b39057e14f81de82a30a7c091810e82670844447410f9d064d6c97c4065806204cc0ee8064806f012401b810e828b310c1598d628223111c14540918fea200c7d54075936202cc543400980ea087418a80090312060404881571d9d0246562800880f3055469e407582de0022038c17900c1002608880091fc208740388631062a02dc94a80910dae01e2004c241220208740389295028a0024107847f20621672004c145016e087494a80910dae022c02180710c620c541878111142e2854880824106da2e9436b808b01a2010c1b68c390936057c168848f00ea0d9443692b5239e05cc0048dbf01e6106c8708cd880130f240044145816e087494a80910dae04440388631062a01e60b6849a80e3044405b8241043a4a540488a1522020514038815105a24c842b886d702be01e20a8c11125e501c610e9295142a440412086930a960544990854105a206cc32c922d03ea04241c1807082a3044410e929522020544979818482a302dc048821d252a440407885a6828b087494a9101048228540888fe105a24c842b880b70122051436b815f008505161209101142a087494a81111fc20b4499080b70122169c0c280f1864203c2088c21d115a02dc94a80910dae3f946a940b7843a4a540488a152202043419881450c4618c431786730ce20c540a886411d9a1d0c0b9816d1fc211e48cf8001075629b44fd89f305da158408880b6830b09ac346415f8476022a0a8c145142a04340a4c6bb1aa5051650a821d252a024436f86c8827f22b417c412b897e12344dd411189ba169c0888a6d13a629f48f08a8082233d04135410d9dc23f42085ca5b14ed0046347801081ef))) (q (q (ReplayFast.packedGroup 6 0xa601481f903e607b41768333096e37cc1b18db88053032439e868f002a033c49c897106660e7c6f583b91d3a0edc2b98029005a00bc042808720d601940f384cc819f120c49940c992be083c49a895b09062502061c1bb089211e486c80fd047e44a205ed32f009b3be43658673007a01344aa81d3005612dc05e894112ba24d42d7839b001a24a205ec4b70c8625447c78952809b1b3c365862f0ce600f402640838e56040a026c4f71df21a3c041804d1a5e42b47f284e91fe612446de404da0960d8c8008dbd192a12440918c43120e0134857408388e2117201ec083007a18c481d86c50d76386406784b713f9020e33986312076334c362814880c713944fc403d8ce600f4031836320024bd4067863120761aec76b84911ba9018e01e8063019e19c43398631207602f47bc928f0d763b1c76b84390642020c03881d100960a644b740839e66272a01ec6c50079012e192804a80c7032436286730c62018c763821d062d018e09280f501921ae436280cf0ce219cc31880631cca030c11c8b411b7a2cf464380e1025208ec25b808303c9049606486c5153a0bca07ac0c90d721b143188f9702d20bcc11c9049046a36f2070c33d03e5032606786730c4600f435d80e1096e07cc0948d5301923292070ce1906c64bd411c8dd4817b18c419380bd1fa1033e339802a817b1aec02140ad89d2071a04fc9ef00ab28b402a8a270b7e005451881c5067e41a451485b10c9201149738511144a1df4274802b127e0d8413a92da80ab0154516406189ca193202ac055038a190c00a8a3100b6152c02e878f145615ac51440558b7626f400a8a31038a190c32a80ad1da61fd4401869b0afa3b12022c055144e069c00a8a31008a28a40e28ee910021b9c4de864b00c2138c438869c80c30054518804514523ba44de8055144e027c0e088030caa0184516409f802a28c40228a291dd2200c3bb8055144e25a42a58a89145901860e286430eee1d1c4de88d7051e0b9c2f984411d960ae202ac1c50b6200545188a2100aa19a4324887104e1015632c81c50b62144c0228a2914420054518843b1dd2289440188010eee1b9c7e284e30246436422488b7147a12d4067809f09f901165108055038a01844de864b017a28ac02280151462173c33480e100563a9c88c88030b5a16c451386551da628b2070c1c50c96005451885cf0cd209c435885830b62201451387850ad64a6c1fd812c817b00545188669038a16bc1384061832601540228015146228842e781c51d8a20043738f4721ca289a02ac045002a28c451085cf038a0c640308a2b015a3b1440288010f721b9c2db8219051a43947de80cb0486289c0e086490b623f1428d84e307120152056c8710389018615a81c4808b0054518898d06aa0114515911d10021b9c03081c5056a28aa030c1c50ef609fa022c015146226341aa86691442173c0e28ea310021b9c401877700c212d40568045144e192497e8fc51e8e28942718319089228b42f9867d137a0b8c32c81231cb611f431880f3238902b60e2854b0b2628b2030c015146226341aa86691442173c0e28ea310021b9c401877700c2152c2b58a27145a4bf45448a2521b226f2030c015146226341aa86691442173c0e28ea310021b9c0228a2725fa3d1c51290d910e101162ea85b30caa148c2928fdb24a24ac200ac1c5145a190c00a802b096e014c51280450ce228a42df80bd00c101160e28015005628b432184b700a628940228061a66a2882029c4e50a021ec475a86e704f901165168015005612dc0e283f501c2014c3d98505084e23f402289bd050e07840308a270502480a022c1c5145a24fc00a802b008a289427484491fe627bc2df836319a649c46874053927e00540158a2d015a03843a6879500a503865168a290b7e02f600a802b145a12dc0e285cb144e0e7c49f86610c86227433e86570fbe1f743f3854b0aae15643a287910dd2121c24585050c3e1114093842b00b61bd44de8287056d02b65168015005607142eb85dd0bc628ac51480ad1441014e07a89ee802b28b40f58a250ce61a3c0e28253145613940928f4f22ee13d419882450cb2044422382a3027a1e1c00a80e10752002c11180bd00a608dc8fd4125927e094c51585d70d1e2884092898d068202cc2db809d06ba16fc5e992c117e109160e28643137a21c4177927e824b07ac5128253145624fc1318a210ce61a3c2db8219048e0a344f785bf029a04943608ed91db609147a48a9919fd098e51081c504a628ac14b85b1144e098c26781a70b7e0bcc1308d0e84c7071451082970b62289c2d6893f04a628ac79585d7131a098c05981a7137a0bbc1798bf6852f094c5158f2b066207ac512893f038a139432186730d323a5c3fb87ef0ff211043c287270dd20a5c2818427099e0ffc4c64297838a13949874253838a17a432181eb144a444c12a8a2083d707ac51582b309d247320f5c9ef09e2175c886833121e228b4176921d09d2057414382f31ff20412022c4e508863c3c3d28795008a41fc12985fa802b19cc51689ef0b7e07144c681251442139422380151452075c2e68a270caa044414b81eb0e9e4b146b94125838a13943218447024a4bf482a8a27034e21c215ac00d10e10ace2f4859f05664cbc74942b3805600041da83eb11fa24fc51684b71c1a) (ReplayFast.packedGroup 6 0x2441938653002e0774070806100271b0468d4009809e02440148009001a0874193801300b201a4360806d0482440403790ad02e60e2c18a406f864e00a4004805900d2004c360804301160034179839c80db0584193818902fa454c1428f7f00dd01a61938161043a02dc034817d0156063c8a980d7062a431c4468629255a1e1c0188f172011016619380588013005c48e801704d20c9c009833102c2005c01490fd001207647ee86c1015a328c3718983025213d4070821a806b0c9c009c017007a016403b8a9d267601cc01485e30bca00d4116897d12f616bc03084e5002500d62f28029006a261c327822e806b17942f1802900da08d401a406d89ca4c2c036898480b301640724077a65e414a039d32f0d95009609a813700fa009200bd32f002d00fe21483fc802f005c05a824d007e01cc27b8169005201cc349807700f6418477e865315961084045407b805202e4142807b0d8e03147a8809d02123d7203bc161026d01ce0348d5280770c9c0044017807600a405a824d007a4a04141808b1cfe3bdc09a82f30052343c63885d10472124403b8129002e27f201dc03d03ea02d4014824d064648b4073807324c602f42f1803b0d2647dc114872e817b13dc05e8d52816b00a400682f3049a3d3c014803f016a418477e86530116472c07584211b9500fe01485c703a625544a4864308520a0c01f40b585e60c9c687812b0085026e22a86e0807f018401f4079a2be027a035c327016901561ad809a8053036406e88a5114601e402a81df13f604ec272802901a21d9c3d8837106e6140428187ef05d20bb417583cb01aa1e8403590430f024b9421840dd81ba01e419280e5a65e010a06ec95301ba0cf44fd40dd80f2254c02a81df01ba21ac43789fb09ca00a439487670f261ec41b883730a02140c17482ed05d603541e59043088606ac3c640dd83be254c06e806d13f503760ef84e500a9036602a895305fa01e40ef89fb02760a7480140d1893a077a066c061056101564a981df019a29b44fd811900a903360278a54817f13c433981310932040203cc06103bd00d69978035008501a619380bc80bf00f475d405980c2074a01ccf6d02d500d66978319006a00e40b6817301ca399c3958ecf1d0500e6697816d18860c6401c80dd055e36f403c8d2e807301840e44035811603bc5d780d1006a02fc697805f1bea0554733850901b237c402c8c01019a1bfc37d87050dfa1c1c3c08df7021e0fd401c8117028601a46218c9501f2470208bcb4d03ee07fc0f88d631bf2360c28f853b1a421d5c0cd410f8796022c0689079050610c2077c0bf0aca34ba05fc1991b79009601280be8103018482a40278102009a058c42903c5023630483d91469017e0ab8a99035900de162808d058a0bcc155811700be00dc07783690116316c60d932f205202c2077c037032a0b1417982ab022e017c5c68c5f183e02c412680ef029a4982077c2f305561db438687190e0e03bc54c833d05b2199c6718bd1040e14e40af916f1a2645a468d40b188ea4984199833b131900de16282f30556045c02f912124720a7c996810f02be12540928b8d19de317c60f8ce301a21db412781f105b21c3401b8989097202c2092c0610469045e162814b027d017e16282f3022e3084697932f058a16dc456902905f20aac6788b8f01a2017c0a582d318c233940f88036822f0b3c16240fda5ce03f2088d2e70207018407ec327008503d62d492a881c3018402140dd828a010a027c4e9009d033e3bc8dca815315ac2738fdb23d1024601e932f1d7501b6030806d2019021e2278e4b2622056c2718fa080db1ff42e940618152021c190806109c6080c132406186320c8404380a900da4b9c06e89cb1386273c321865d22363ee471b809100c200ac30f815b0e9a272486387c9000e0cc44d980cf1d1a04ac472856f138e075c4bc40dd810e02a403692e7245a056c0068203041205cc0fa804b0cb629c413b8e3714a901b6054808706420c6410e80dd04ca0bcc0708313025626cc493833d1b6e05cc03640e181ba04ac06e80a901c211cc043835b0642272c321831905e61a4c4d9892712f2061401580f5137e444c05989c90bae16dc04e828917e503d6003825481c30384043835b01ba00f4349815b061a04e407a8321139602a41328087136625e432a89c51f8a43dc3f789c90f4208841f284c881eb0374054847281c30c8406e89cb0152189c31e84730c8626cc4938185022200aa06ec087007a08240fa40cf822e27144d985b10a2103261498f0a817b194c00440ad82a2384a054c087063202b2043c31d013d01be162825b0935019617f8801063e16247798e4480b70414021404d8b5e004a022c03d2049005600a81d28047181c13082c4802b0054499802305da2552011c955008a190c18e802280533ad437380a880474ba419992ee802b005402680290d72008c493802f92aa007c4994015805213dc99d802909ee013435c80bd0d1e00bc00a81f903e608cc0f682ed096e019480f8e330c2a19140f2854b00b601ba032c1f9053a0ccc3ef87dd1c8e1d2416d81d5257a08340c6850d068d005600a868f017a2554067802f844a24dc4b18943042e0ccc321831d123e4ba43b387df08d21632014c04d0da2034c3118631007a00a449b80dd12860ccc6dc92c11a55)) (q (ReplayFast.packedGroup 6 0x28fc7f740238e56285a00fc00f09d23d8c2d485970296487400d8d1b02f6007c838913b0226026a00fc08d1a15006e007806f004605dc0a5801b1d26443419882f3011a041200dc01b004605dc0a38175002a4cd4007814b003e01547b38036803f003c0a5844909d2006c0118177004e007c26c4027801e135c0a58d1a8047046c2749335003601bc34791a7243a08f42cb83f109e2051c01386c10045009e00a80ed018e009c2c54023828e005434782850023165c01380108037053c0b691a70306060477b8a16801f048c00784490cb23c92007c44903b6469c22481db0d1e01bc007806d02b1003e34784490cb204e407982a3054201bc2cc80a100620e4c00d800f25020342007c00f0d1e112432c813905460a8405080310726076c155933509d2048c86c815d08aa0054083836313ea425482586c1022a081421b81e702660aec10a8047058e052428e82010799006e34784490cb204e4079800f05460a84050803107261124347865902720a8c0ed81f500724364278904b0aed003e050868f0892196409c82a30542076c0fa82ab00de1524902927b01ca06e4136826f002a00e48868ef909d2048c06191810bd601cc15d8539042a00cc1158115001e04cc0fe855f077e0daa00cc0a900f6049c93d80690a4a04b499a84e90d6e031474e86c12539004620280f8800f001c916832700220024036807101ce02240254011800e08741938e8b001a0124973812506c9001e00d821d064e0bcc046803d009e01b400880c90d26008c01a808b00be45ac5fb803b000e100c08b80d71b96343c00c81731b9e13fc6e8403b802a078c05981dc806b087419382f3011a0054027806d002201ac01e806f0192058401a803b22d6096c27a903b0f92448411386290c7a15ec7e180451fba452c130824a808b04cc7c3851708f500ee01a821d064e0bcc046804f00da004403580c902c21a4c069804501be00ec02e8cc1061a15ec05184a908a20a2a01dc03505e60234685821d064e013c0648007229605cc0284035843a0c9c179808d009e01b4008806b007a03240b08693026e024402280df1a16452c0d6803b010a00d403b8067000e06bc0b780ab1fb603da033c0670ae602542b082108047006c10e832705e60234027806d002201ac03781610046040c048807502190246349825b09ee448405a4023864e038400d832705e6023401180d300eb0cc4030810480bb2fcc00a8d0b033e3f7464140238036087419382f3011a0054027806d002201ac064916b04b613d43e480910af60184011810517de04741a0899280a3087419380c9027e06b40538ecf04b640ea00dc01b00a201747db801480bb202437582f3011a013c00d8015068a01d402e92e70d2602b402c832709360494062803b07c2463202ec015043a0c9c064806d0d26037c196836525ee01740ba817d026618a431e849908f101d619380bd06ca4b9c12840518222149a00dc11103d227b419382ef00a24b9c00d804f00da0c9c10e80751ba205540714075864e05cc0c487c9017a0d9200dc11103d227b419392e705de013c179801b00b2126a00dc01503de0cf410e8327019201b434980df06ca006c03a8bf080bb411c7a5405189c6071c085404f864e002402e80f100121aa402e804f0a4e058410e86930b86197402881cf25fe200c3bb93030a96154c05b81bd0b76195485f80a50126078a02ec1c9064e286c070405180a2190c32381c880a303f4087805105de01740e4410f81fa420c028c55b0a9600241938051016e03c44e2405182c2195408792c7217e0594028410f8caa16ec07e85c302c208743498631054a050c0e781c903960b9c841854b0aa606f4052854725fe078c1cc880507ce043c876414384ca002419380f081fb002419389cf01e21aa2074c14b0085016e360932480ab344426a8c5e805f31f465d819f17dd007e3608042802b074c030814d01fa007c0748923002a245c19d82f3011a05340e98061064e016a00fc02f03a5005600f814d028601bc02c804506b601542098014803f074c074814d00120544497893d003e25da0a8c1d300c216bc2e191c712a903a60a6815101d2074c030832504be34648568fe525e905460748256829b053404f40e9829a074c030809f00270c940218325056200f40fa80e90426004c7454065867201920a6c1d312664bc44aa414b863213a4153408d897e26cc17789fc801317a40044029811a00a2054c0a90051052614880288047008c0144145852a00a2041c0830051012e0258028819303240144143844200a209fc1b3005104f62f4818682771b740144049809200a2008c011005103de07b802881e317a407840df81be00a2098c5e904ed04b62738028825711c4014401b803600a2003c0070051049e2ae8028824b133c0144117869600a2087c5e904d504262f4866c8203131401440f984ce00a204cc099005103be955802881d707ec01440e5838600a206ec25d005103668df802881af17b401440d58bd20952068ca350051031629f8028817b40a401440b98aaa00a205bc5e9049102d60da8028815b091c01440ab9e0600a2048cedb0051022e76a802880fb17a477e407b8ad600a203bc603005101ce300802880df175c014406d8b6e00a2034c5b3005101661468028806b181c01440178c960ab2004c0350012) (ReplayFast.packedGroup 6 0x1000a004c35481cb000600ac2938a1b01aa0bb4058846b019d0016003809f0012000400986a90396005419e8005039e0c043b287350a4d002600d831900020bf4143800903ba003410c801300021aa42f28659000600ac339868f00da016405680c91f7a032c04b800b027200b41f48381028a1e1c360801c80130bf400080130d520054001802b049a0d748bb81e3003206a400281ce8007004c00086a90006002404f8481002a072c09480af039e003c008801718da350c14d8134802f004400980010d52000c004809f002a072c05781cf001e04a42408afd20c6327a008c01300021aa40018009013e00540e580af039e003c094833d090213cc23588c70416016c831801e8007000400986a9000a073c00a81cb0a4e0cf4244818505da1e6430c8751206d0006001809f064e000406640038002004c53a92c3140100060308003000a0004003809f25e20a741998a5720060052001c009013e000414e8015066e16bc030800302b604c47d14003802e003c00183f508d6002404f8015066e018402684e3243a13c4105814104ea008c0084017802a002404f800304620cdc0008409002d000e004809f002a008413980030c964cd400b40038012027c000829d002a0cdc2d7806125d23e8c3b3815b001a009404384e10056110400140258ba6270a010c009013e000400a81191481007e1a48129191d007603680dd01de045c9524013800e004a00bc00d1385004e00b809f0026008400b809f13660194009401780261abc19580cc80271abc003827a8023010c360846e801f4cd42748005001a18ac002800f0852078c00488fb23921fd43bb81091c662842007c0050852078c2d78449001223ec94e815d09e20cc431584db002e056c7d340038afe00060008003002645dc3398015001e072c139807906ba111c0fa4001800200444fc4013801e000400881cb00c627f404087f90dd2004c7da8a068027018c04087f90dd21fbc3d0801500c209cc280801d1f6a12d40ad89f10026087a007c1cb000200440018015003e003c8bb8079000e0d72007c08d05e6000400881cb00c200540078cfd20c600940b980631b55009663e8cbb03420412007c08d05e6000450d81cb00c2000c3478015004e138c0c5817f001e1fec375837706e20a0419887a705e210b401284130159009e04682f3000200440e5802700c63422013c08d05e60044030801520c605c4031800f19021fec65f86eb03420dc2000c1cb00c2000c00a8f4f004e0bcc04680430002343c8318171031614c46e884ff1baa10346e540278396000c99a8029004e27f2014c1cb00c2010c00193351e9e00545038273064a27c2013c643096e014c4fc400185e602346e78d0f0002020a001c1cb0006005400d827313f1007e139808d01b626e2001c01b003e000a011c4e9089205c40c1811f234e11dc32a8a3f21cd000e002801105fa0a1c0218003087213c4011846b027a351c265808d1b95008e0088d4b00fa132c7078dcf0c560bbc508401f801a001200dc007013d006605d85830afa161414180b304b21d0401f4011a5ce286c002400f802e1a72002c00500221b1435d86710ce618c4311844900de006400d813509d22a5c26d8f630d3e3ec42cb85a901f600a40d8918b024605dc0df8adb001d006e00c84e9000a188c090869e8033001400886c50d7619c433986310c461124669909506c600640a984e9152e3d8c23e92dd0202462c68582cd0119006622491b3232a04047b640118022001433986310c461124274812321b222dc7be845e802300143398623089201bc27480190022334c9868179004d0046008814b0035004600c8005002a19cc311868f09d209e499a806f003e1ae4011801102ee336484a87e31eca00ca008c015234e004407640238892334c9868171004d007e27484491de205dc5494019800a13a499a86710c6201a400c8ef1033a052c179808d1b5a05ec05c81cd011d0066002868f0d7204ac0028069002a19cc311868f09d209e499a806f013a0064179808d004604ca00cc0050ce6188c34784e904f2003e00a84e902960bcc046801b02f200ba002c68f0892003c32a813909d200140b481c7060e0102002c00f0d1e112432a8139006a007c00a84e9266a01a4037801904ea00c400282a902960bcc046807f19a64a4408f802e806b13a422481db0542048c8d28529025d00c6143868f00321b04224800f0caa04e4034806f000a469c008801f09d24ab400a82f3011a1dac0178023830617aa00cc01f09d24cd4007868f0892195409c806f0da2022c94b8f63033a4ab400c835d03b606dc0dd85e105e6023406c807701ea030484a81a2803f13a499a800f09e203fc22a8019017d006e179808d19f9003e037801f0036008c01884d700da058c0b3819109e61a0434780ad02d213a400a84f1001e09d41ae82f300670234099403189d2005427984f100de469c0cb859707de423402b809908ee03ac84a904b23363a0431b813a804713a400f801509e613c400d800f00de334c23b80230d96052c2658027239e05c456c808d020a31f40d28bee804f469c2cb83ef21ce150c04c4023803613a400f84f100de334c23b84f308921b0401191a70b2e0fbc1ee8028804705c400f800f0d8203a200fc01b089213a490e8f6308aa007c0b8816f0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25147 : (runProg 6 (evenMask 217) (s25147,get4 s25147 0) p25147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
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
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h38 h47 h48 h64 h78 h79 h86 h91 h96 h102 h106 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25147 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5453 u38 38) u91 91) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2004,(R Z7008 u64 64),Z2004,Z2004⟩,⟨Z2902,(R Z7822 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z170 68),(R Z4328 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z5743,Z1182,Z1182⟩,⟨Z2189,Z7244,Z2189,Z2189⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4700 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1470,(R Z6322 u16 16),Z1470,Z1470⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R Z7436 u16 16),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,Z3376⟩,⟨⟨(R u78 Z689 78),(R Z5208 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),(R Z6747 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2723 53),(R Z7602 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4092 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z5521 u38 38) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2027,(R Z7073 u16 16),Z2027,Z2027⟩,⟨(R u57 Z2929 57),(R (R Z7852 u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4380,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5895 u16 16),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z7282 u64 64),Z2230,Z2230⟩,Z3183⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4935 u79 79),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1513 32),Z6418,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2602,(R Z7453 u16 16),Z2602,Z2602⟩,Z3430⟩,⟨⟨Z717,Z5264,Z717,Z717⟩,⟨Z1787,Z6833,Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4212,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1123 86),(R (R (R Z5660 u38 38) u102 102) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2083,Z7143,Z2083,Z2083⟩,Z2946⟩,⟨⟨(R Z329 u79 79),(R (R Z4496 u38 38) u102 102),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1325,Z6118,Z1325,Z1325⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7350 u47 47),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3247⟩,⟨⟨(R u4 Z560 4),(R Z4968 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1561 32),(R Z6531 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2660,(R Z7475 u16 16),Z2660,Z2660⟩,Z3542⟩,⟨⟨Z864,(R (R Z5354 u38 38) u102 102),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z6902 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2807 53),Z7712,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4272,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R (R (R Z5695 u38 38) u102 102) u124 124),Z1160,Z1160⟩,⟨(R u106 Z2169 106),(R Z7193 u16 16),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z372 68),Z4548,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1366,Z6226,Z1366,Z1366⟩,⟨Z2347,(R Z7412 u16 16),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u78 Z631 78),(R Z5010 u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6646,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2680,(R Z7530 u64 64),Z2680,Z2680⟩,Z3596⟩,⟨⟨Z956,Z5404,Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z6944 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R Z7758 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),(R (R Z5478 u91 91) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,(R Z7026 u64 64),Z2009,Z2009⟩,⟨Z2906,(R Z7829 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z174 68),(R Z4352 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1209 86),Z5794,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2212 u47 47),Z7251,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z431 65),Z4716,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R (R Z6338 u16 16) u47 47),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7440 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3384⟩,⟨⟨(R u78 Z693 78),(R (R Z5219 u91 91) u124 124),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1712,(R Z6781 u16 16),Z1712,Z1712⟩,⟨(R u53 Z2729 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1103 86),(R (R Z5527 u38 38) u102 102),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u48 Z2038 48),(R (R Z7079 u16 16) u47 47),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z4410 u124 124),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨(R Z1282 u91 91),Z5974,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2236,(R Z7296 u16 16),Z2236,Z2236⟩,Z3207⟩,⟨⟨Z512,(R Z4941 u79 79),Z512,Z512⟩,⟨(R u78 Z1536 78),Z6442,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2610,(R Z7457 u16 16),Z2610,Z2610⟩,Z3462⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z5299,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1802,Z6846,Z1802,Z1802⟩,⟨(R u117 Z2751 117),Z7691,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1127 86),(R (R Z5675 u38 38) u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7166 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z334,(R (R (R Z4504 u38 38) u102 102) u124 124),Z334,Z334⟩,⟨Z1336,Z6162,Z1336,Z1336⟩,⟨(R Z2319 u47 47),(R Z7361 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3258⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4991 u38 38) u79 79) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1565,Z6578,Z1565,Z1565⟩,⟨Z2665,(R (R Z7480 u16 16) u47 47),Z2665,Z2665⟩,Z3572⟩,⟨⟨Z888,(R (R Z5359 u38 38) u102 102),Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z6931 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R Z7720 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4296,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1164,(R (R (R Z5699 u38 38) u102 102) u124 124),Z1164,Z1164⟩,⟨(R u106 Z2175 106),(R Z7197 u16 16),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z379 68),Z4604,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1399 32),Z6262,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7420 u16 16) u47 47),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3337⟩,⟨⟨(R u78 Z635 78),(R Z5042 u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1608 32),Z6666,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2691,(R Z7566 u64 64),Z2691,Z2691⟩,Z3616⟩,⟨⟨(R Z968 u91 91),(R Z5412 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1909 117),(R Z6970 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z7768 u64 64),Z2859,Z2859⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4056 u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5486 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2016,(R Z7033 u64 64),Z2016,Z2016⟩,⟨Z2910,(R Z7837 u47 47),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4360 u91 91) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1221 86),(R Z5854 u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2219,(R Z7262 u47 47),Z2219,Z2219⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4726 u124 124),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1496,Z6350,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7444 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3415⟩,⟨⟨(R u78 Z697 78),Z5234,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6785 u16 16),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u53 Z2736 53),Z7643,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4120 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1113 86),(R (R Z5531 u38 38) u102 102),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2053 u38 38),(R Z7106 u64 64),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2938 121)⟩,⟨⟨Z291,Z4418,Z291,Z291⟩,⟨Z1302,Z6002,Z1302,Z1302⟩,⟨Z2240,(R Z7301 u16 16),Z2240,Z2240⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4952 u79 79) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1553,Z6470,Z1553,Z1553⟩,⟨Z2634,(R Z7461 u16 16),Z2634,Z2634⟩,Z3493⟩,⟨⟨(R u1 Z814 1),Z5312,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z6868 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R Z7696 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R (R Z5679 u38 38) u102 102),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z7172 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4512 u38 38) u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z6174 u16 16),Z1340,Z1340⟩,⟨Z2323,(R Z7394 u64 64),Z2323,Z2323⟩,Z3263⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4997 u38 38) u79 79) u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1569,Z6606,Z1569,Z1569⟩,⟨Z2670,(R (R Z7486 u16 16) u47 47),Z2670,Z2670⟩,Z3579⟩,⟨⟨(R u86 Z908 86),Z5368,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),(R Z6936 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z7729 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4302 u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1169,(R (R Z5704 u38 38) u102 102),Z1169,Z1169⟩,⟨(R u106 Z2180 106),(R (R Z7201 u16 16) u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z392 1),Z4644,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1418,(R Z6294 u16 16),Z1418,Z1418⟩,⟨Z2439,(R Z7425 u16 16),Z2439,Z2439⟩,Z3352⟩,⟨⟨(R u78 Z681 78),(R (R Z5048 u79 79) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6686 u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R Z2713 u124 124),Z7582,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3633⟩,⟨⟨(R u4 Z976 4),(R Z5422 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z6983,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2890,(R Z7786 u64 64),Z2890,Z2890⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4074 u38 38) u79 79) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5497 u91 91),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2023,Z7051,Z2023,Z2023⟩,⟨(R u57 Z2918 57),(R (R Z7847 u47 47) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4368 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1239 57),Z5864,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z7272,Z2223,Z2223⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R Z4922 u79 79) u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1500,Z6394,Z1500,Z1500⟩,⟨Z2582,(R Z7449 u16 16),Z2582,Z2582⟩,Z3422⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5255 u38 38) u102 102) u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1765,(R Z6791 u16 16),Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4196 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1117 86),(R Z5574 u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2079 u102 102),(R Z7127 u64 64),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u121 Z2942 121)⟩,⟨⟨Z304,(R (R Z4484 u38 38) u102 102),Z304,Z304⟩,⟨Z1312,Z6078,Z1312,Z1312⟩,⟨Z2250,(R Z7342 u64 64),Z2250,Z2250⟩,Z3243⟩,⟨⟨Z546,(R (R (R Z4963 u79 79) u91 91) u124 124),Z546,Z546⟩,⟨(R u32 Z1557 32),Z6526,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2647,(R Z7470 u16 16),Z2647,Z2647⟩,Z3501⟩,⟨⟨(R u65 Z849 65),(R Z5319 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z6882 u47 47) u64 64),Z1817,Z1817⟩,⟨(R u117 Z2784 117),(R Z7702 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4258,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1153,(R (R Z5685 u38 38) u102 102),Z1153,Z1153⟩,⟨(R u106 Z2163 106),(R Z7189 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z365 68),Z4536,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,Z6206,Z1358,Z1358⟩,⟨Z2342,(R Z7402 u16 16),Z2342,Z2342⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5001 u38 38) u79 79) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1573,(R Z6626 u64 64),Z1573,Z1573⟩,⟨Z2675,Z7501,Z2675,Z2675⟩,Z3589⟩,⟨⟨Z938,Z5388,Z938,Z938⟩,⟨(R u68 Z1857 68),(R Z6940 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2835 117),Z7735,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4310,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,Z5723,Z1177,Z1177⟩,⟨(R u106 Z2185 106),Z7233,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4686,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6310 u16 16),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z7432 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3359⟩,⟨⟨(R u78 Z685 78),(R (R Z5196 u38 38) u102 102),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1659,(R Z6710 u64 64),Z1659,Z1659⟩,⟨(R Z2717 u124 124),Z7588,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3642⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5446 u38 38) u91 91) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6992,Z1984,Z1984⟩,⟨Z2897,(R Z7796 u64 64),Z2897,Z2897⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R Z5460 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,(R Z7015 u64 64),Z2005,Z2005⟩,⟨Z2903,(R Z7824 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z171 68),(R Z4336 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1191 32),(R Z5744 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2193,(R Z7245 u47 47),Z2193,Z2193⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1471,(R Z6326 u16 16),Z1471,Z1471⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R Z7437 u16 16),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,Z3378⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5210 u38 38) u91 91) u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1700 65),(R Z6749 u16 16),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z7604 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4098 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R (R Z5523 u38 38) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2028,(R Z7074 u16 16),Z2028,Z2028⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z219 65),Z4405,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5958,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R Z7289 u64 64),Z2232,Z2232⟩,Z3200⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4937 u79 79) u91 91),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u86 Z1531 86),Z6422,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2607,(R Z7454 u16 16),Z2607,Z2607⟩,Z3441⟩,⟨⟨Z719,Z5283,Z719,Z719⟩,⟨Z1788,Z6837,Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z7687 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4230,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1124 86),(R (R Z5661 u38 38) u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2095 57),(R Z7144 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z330,(R (R Z4498 u38 38) u102 102),Z330,Z330⟩,⟨Z1328,Z6138,Z1328,Z1328⟩,⟨Z2295,Z7351,Z2295,Z2295⟩,Z3254⟩,⟨⟨(R u4 Z561 4),(R Z4970 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),(R Z6532 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2661,(R (R Z7476 u16 16) u47 47),Z2661,Z2661⟩,Z3550⟩,⟨⟨Z879,(R (R Z5355 u38 38) u102 102),Z879,Z879⟩,⟨(R u4 Z1828 4),Z6910,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2808 53),Z7714,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4290,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R Z5696 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u106 Z2171 106),(R Z7194 u16 16),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z373 68),Z4552,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,(R Z6230 u64 64),Z1394,Z1394⟩,⟨Z2348,(R Z7413 u16 16),Z2348,Z2348⟩,Z3321⟩,⟨⟨(R u78 Z632 78),(R (R Z5026 u79 79) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6649 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2681,(R Z7538 u64 64),Z2681,Z2681⟩,Z3613⟩,⟨⟨(R Z964 u91 91),(R Z5405 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z6945 u16 16) u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),(R Z7762 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3914 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),(R Z5479 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,(R Z7028 u47 47),Z2010,Z2010⟩,⟨Z2907,(R Z7832 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z175,(R Z4356 u91 91),Z175,Z175⟩,⟨(R u86 Z1211 86),Z5802,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2214 u47 47),Z7255,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z436,Z4720,Z436,Z436⟩,⟨Z1476,(R Z6342 u16 16),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7441 u16 16) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3385⟩,⟨⟨(R u78 Z694 78),(R Z5220 u91 91),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1715,(R Z6782 u16 16),Z1715,Z1715⟩,⟨(R u53 Z2731 53),(R Z7632 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4112 u79 79) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1104 86),(R (R Z5528 u38 38) u102 102),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u48 Z2039 48),(R Z7080 u16 16),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R Z4412 u124 124),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1288,Z5978,Z1288,Z1288⟩,⟨Z2237,(R Z7298 u16 16),Z2237,Z2237⟩,Z3208⟩,⟨⟨Z514,(R (R Z4949 u79 79) u124 124),Z514,Z514⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6446 u64 64),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2611,(R (R Z7458 u16 16) u47 47),Z2611,Z2611⟩,Z3488⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z5300 u124 124),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1803,(R Z6847 u64 64),Z1803,Z1803⟩,⟨(R u117 Z2752 117),Z7693,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4244 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1128 86),(R (R Z5676 u38 38) u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7169 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4506 u38 38) u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1337,Z6164,Z1337,Z1337⟩,⟨Z2320,Z7368,Z2320,Z2320⟩,Z3259⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4993 u38 38) u79 79) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,Z6594,Z1566,Z1566⟩,⟨Z2666,(R (R Z7482 u16 16) u64 64),Z2666,Z2666⟩,Z3574⟩,⟨⟨(R u86 Z895 86),(R (R (R Z5360 u38 38) u102 102) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1836 4),(R Z6932 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z7722 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4297,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R (R Z5700 u38 38) u102 102),Z1165,Z1165⟩,⟨(R u106 Z2176 106),(R Z7198 u16 16),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z384,(R Z4612 u124 124),Z384,Z384⟩,⟨(R u32 Z1400 32),Z6266,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u78 Z2384 78),(R (R Z7422 u16 16) u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3339⟩,⟨⟨(R Z651 u79 79),(R (R Z5044 u79 79) u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1611 32),(R Z6670 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2693,Z7567,Z2693,Z2693⟩,Z3619⟩,⟨⟨(R Z969 u91 91),(R Z5415 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1911 117),Z6976,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2878,(R Z7779 u47 47),Z2878,Z2878⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4060 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5487 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2018,(R (R Z7035 u47 47) u64 64),Z2018,Z2018⟩,⟨Z2911,(R Z7839 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z202 65),(R Z4362 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1224 86),Z5855,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2220,Z7263,Z2220,Z2220⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z464 u42 42),Z4730,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1497,Z6370,Z1497,Z1497⟩,⟨Z2560,(R Z7446 u16 16),Z2560,Z2560⟩,Z3417⟩,⟨⟨(R u78 Z698 78),(R (R Z5247 u38 38) u102 102),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u106 Z1740 106),(R Z6787 u16 16),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2737 117),(R Z7651 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3718⟩⟩,⟨⟨⟨Z35,Z4190,Z35,Z35⟩,⟨(R u86 Z1114 86),Z5557,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2066,(R Z7117 u64 64),Z2066,Z2066⟩,(R u121 Z2939 121)⟩,⟨⟨Z301,(R (R Z4472 u38 38) u102 102),Z301,Z301⟩,⟨Z1305,(R Z6042 u16 16),Z1305,Z1305⟩,⟨Z2241,(R (R Z7304 u16 16) u47 47),Z2241,Z2241⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z543 u91 91),(R (R (R (R Z4954 u38 38) u79 79) u91 91) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1554 32),(R Z6490 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z7462 u16 16),Z2635,Z2635⟩,Z3495⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5315 u38 38) u91 91) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6870,Z1814,Z1814⟩,⟨(R u117 Z2780 117),Z7698,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4252,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R (R Z5682 u38 38) u102 102),Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R Z7173 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z347 4),Z4520,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1346,Z6182,Z1346,Z1346⟩,⟨Z2325,(R (R Z7396 u47 47) u64 64),Z2325,Z2325⟩,Z3292⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4998 u38 38) u79 79) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1570,Z6610,Z1570,Z1570⟩,⟨Z2671,(R (R (R Z7487 u16 16) u47 47) u64 64),Z2671,Z2671⟩,Z3581⟩,⟨⟨Z914,Z5369,Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6937 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R Z7730 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4303 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1172,(R (R (R Z5705 u38 38) u102 102) u124 124),Z1172,Z1172⟩,⟨(R u106 Z2182 106),Z7221,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z395 1),Z4676,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6298 u16 16),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2441,(R Z7428 u16 16),Z2441,Z2441⟩,Z3353⟩,⟨⟨(R u78 Z682 78),(R Z5049 u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6702 u47 47),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R Z2714 u124 124),(R Z7585 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3635⟩,⟨⟨(R u4 Z978 4),(R (R Z5428 u91 91) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1919 u102 102),(R Z6989 u47 47),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2893,(R Z7788 u47 47),Z2893,Z2893⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4076 u38 38) u79 79) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5500 u91 91) u124 124),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2024,(R Z7070 u16 16),Z2024,Z2024⟩,⟨(R u57 Z2921 57),(R Z7848 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4374 u38 38) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5866 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z7277 u64 64),Z2224,Z2224⟩,(R Z3180 u64 64)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4923 u79 79),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u32 Z1501 32),(R Z6398 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2585,(R (R Z7450 u16 16) u47 47),Z2585,Z2585⟩,Z3424⟩,⟨⟨(R u78 Z702 78),(R (R Z5256 u38 38) u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1771,(R (R Z6792 u16 16) u64 64),Z1771,Z1771⟩,⟨(R u117 Z2742 117),(R Z7677 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4200,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1118 86),(R (R Z5654 u38 38) u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2080 u102 102) u112 112),Z7131,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u121 Z2943 121)⟩,⟨⟨Z317,(R (R Z4490 u38 38) u102 102),Z317,Z317⟩,⟨Z1316,(R Z6098 u64 64),Z1316,Z1316⟩,⟨(R Z2266 u42 42),Z7343,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3244⟩,⟨⟨(R u4 Z548 4),(R (R Z4964 u79 79) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1558 32),Z6528,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2649,(R (R Z7471 u16 16) u47 47),Z2649,Z2649⟩,Z3503⟩,⟨⟨(R u65 Z851 65),(R Z5325 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z6883 u64 64),Z1818,Z1818⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7703,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4260,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1156,(R (R Z5686 u38 38) u102 102),Z1156,Z1156⟩,⟨(R u106 Z2164 106),(R Z7190 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2999⟩,⟨⟨(R u68 Z366 68),Z4538,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,Z6210,Z1363,Z1363⟩,⟨Z2344,(R Z7405 u16 16),Z2344,Z2344⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z599,(R Z5003 u79 79),Z599,Z599⟩,⟨Z1594,Z6630,Z1594,Z1594⟩,⟨Z2677,Z7510,Z2677,Z2677⟩,Z3591⟩,⟨⟨Z940,(R Z5394 u124 124),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z6941 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2836 117),(R Z7740 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4316 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,Z5738,Z1178,Z1178⟩,⟨(R u106 Z2186 106),(R Z7237 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4690,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6314 u16 16),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2451 u79 79) u112 112),(R (R Z7433 u16 16) u64 64),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3372⟩,⟨⟨(R u78 Z686 78),Z5197,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),(R Z6716 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2718 u124 124),Z7595,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3644⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5450 u38 38) u91 91) u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),Z6995,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2899,(R Z7814 u64 64),Z2899,Z2899⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R Z5461 u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,(R Z7021 u64 64),Z2007,Z2007⟩,⟨Z2904,(R Z7827 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z172 68),(R Z4340 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),Z5745,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z7246,Z2198,Z2198⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z428 65),Z4704,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z6330 u16 16),Z1473,Z1473⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R Z7438 u16 16),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,Z3380⟩,⟨⟨(R u78 Z691 78),(R Z5211 u91 91),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1703 65),Z6762,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2725 53),(R Z7617 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4100 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z5524 u38 38) u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2029,(R Z7076 u16 16),Z2029,Z2029⟩,(R u121 Z2932 121)⟩,⟨⟨Z225,Z4407,Z225,Z225⟩,⟨(R u121 Z1279 121),Z5966,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,(R (R Z7291 u47 47) u64 64),Z2233,Z2233⟩,Z3205⟩,⟨⟨Z493,(R Z4938 u79 79),Z493,Z493⟩,⟨(R u78 Z1532 78),Z6426,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2608,(R Z7455 u16 16),Z2608,Z2608⟩,Z3446⟩,⟨⟨Z722,Z5290,Z722,Z722⟩,⟨Z1789,(R Z6838 u64 64),Z1789,Z1789⟩,⟨(R u117 Z2748 117),Z7688,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3737⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R u86 Z1125 86),(R (R Z5672 u38 38) u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2099 57),(R Z7157 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z332 u79 79),(R (R Z4500 u38 38) u102 102),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1334,Z6142,Z1334,Z1334⟩,⟨(R Z2316 u47 47),(R Z7352 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3256⟩,⟨⟨(R u4 Z566 4),(R Z4975 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1563 32),Z6538,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2662,(R Z7477 u16 16),Z2662,Z2662⟩,Z3564⟩,⟨⟨(R Z885 u22 22),(R (R Z5357 u38 38) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1831 4),(R Z6916 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2809 53),(R Z7715 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4291,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1162,(R (R Z5697 u38 38) u102 102),Z1162,Z1162⟩,⟨(R u106 Z2173 106),(R Z7195 u16 16),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z377 68),Z4598,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1395 32),(R Z6234 u16 16),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2351 48),(R Z7414 u16 16),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3325⟩,⟨⟨(R u78 Z633 78),(R Z5027 u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z6650 u64 64),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2684,(R Z7551 u64 64),Z2684,Z2684⟩,Z3614⟩,⟨⟨Z966,Z5408,Z966,Z966⟩,⟨Z1871,(R Z6958 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2847 117),(R Z7765 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3950,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z5482 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R Z7030 u64 64),Z2012,Z2012⟩,⟨Z2908,(R Z7834 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4358 u91 91) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1212 86),Z5827,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2215 u47 47),(R Z7256 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z440,(R Z4722 u124 124),Z440,Z440⟩,⟨Z1485,(R (R Z6346 u16 16) u64 64),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7442 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3412⟩,⟨⟨(R u78 Z695 78),(R (R Z5223 u38 38) u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6783 u16 16),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u53 Z2732 53),Z7641,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1105 86),(R (R (R Z5529 u38 38) u102 102) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u48 Z2047 48),(R (R Z7081 u16 16) u64 64),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4414,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1299,Z5986,Z1299,Z1299⟩,⟨Z2238,(R Z7299 u16 16),Z2238,Z2238⟩,Z3209⟩,⟨⟨Z515,(R Z4950 u79 79),Z515,Z515⟩,⟨(R u78 Z1545 78),(R Z6448 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,(R Z7459 u16 16),Z2613,Z2613⟩,Z3489⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5303,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1805,Z6854,Z1805,Z1805⟩,⟨Z2753,(R Z7694 u47 47),Z2753,Z2753⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4246,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R (R Z5677 u38 38) u102 102) u124 124),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7170 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4508 u38 38) u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,(R Z6166 u64 64),Z1338,Z1338⟩,⟨(R Z2321 u47 47),(R Z7369 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3260⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4994 u38 38) u79 79) u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1567,(R Z6600 u64 64),Z1567,Z1567⟩,⟨Z2667,(R (R Z7483 u16 16) u47 47),Z2667,Z2667⟩,Z3575⟩,⟨⟨(R u86 Z897 86),(R (R Z5361 u38 38) u102 102),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1837 4),(R Z6934 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z7724 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4298,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1166,(R (R (R Z5702 u38 38) u102 102) u124 124),Z1166,Z1166⟩,⟨(R u106 Z2177 106),(R (R Z7199 u16 16) u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3014 57)⟩,⟨⟨Z387,Z4616,Z387,Z387⟩,⟨(R u32 Z1401 32),Z6270,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7423 u16 16),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3341⟩,⟨⟨(R u78 Z679 78),(R Z5045 u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1617 32),(R Z6678 u47 47),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2699,Z7576,Z2699,Z2699⟩,Z3620⟩,⟨⟨Z970,Z5417,Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z6981 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),(R Z7781 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4064 u79 79) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R Z5494 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2020,(R Z7036 u64 64),Z2020,Z2020⟩,⟨(R u57 Z2914 57),(R (R Z7841 u47 47) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4364 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1233 u96 96),Z5858,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2221,(R Z7264 u64 64),Z2221,Z2221⟩,Z3158⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4732,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1498,Z6374,Z1498,Z1498⟩,⟨Z2576,(R Z7447 u16 16),Z2576,Z2576⟩,Z3418⟩,⟨⟨(R u78 Z699 78),(R (R Z5249 u38 38) u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u106 Z1746 106),(R Z6788 u16 16),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2738 117),(R Z7659 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4192,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1115 86),Z5564,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z2077 u102 102) u112 112),Z7122,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u121 Z2940 121)⟩,⟨⟨Z302,(R (R Z4480 u38 38) u102 102),Z302,Z302⟩,⟨Z1310,Z6070,Z1310,Z1310⟩,⟨Z2242,(R (R Z7306 u16 16) u64 64),Z2242,Z2242⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4955 u79 79) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1555 32),Z6502,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2645,(R Z7466 u16 16),Z2645,Z2645⟩,Z3498⟩,⟨⟨(R u65 Z843 65),(R Z5316 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z6873 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2781 117),Z7699,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,(R (R Z5683 u38 38) u102 102),Z1141,Z1141⟩,⟨(R u121 Z2126 121),Z7186,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u4 Z353 4),Z4524,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z6190,Z1347,Z1347⟩,⟨Z2334,(R Z7397 u64 64),Z2334,Z2334⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4999 u38 38) u79 79) u102 102) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1571,(R Z6618 u47 47),Z1571,Z1571⟩,⟨Z2673,(R (R Z7488 u16 16) u64 64),Z2673,Z2673⟩,Z3585⟩,⟨⟨Z917,(R Z5370 u124 124),Z917,Z917⟩,⟨(R u68 Z1853 68),(R Z6938 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2833 117),(R (R Z7731 u47 47) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4306,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,(R (R (R Z5706 u38 38) u102 102) u124 124),Z1174,Z1174⟩,⟨(R u106 Z2183 106),(R Z7226 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z396 1),(R Z4682 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6302 u16 16),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2444,(R Z7429 u16 16),Z2444,Z2444⟩,Z3355⟩,⟨⟨(R u78 Z683 78),(R (R Z5054 u79 79) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z6706 u47 47) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2715,Z7586,Z2715,Z2715⟩,Z3637⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5443 u38 38) u91 91) u102 102),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z6990,Z1977,Z1977⟩,⟨Z2895,(R Z7790 u64 64),Z2895,Z2895⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4080 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5506 u91 91) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2025,(R Z7071 u16 16),Z2025,Z2025⟩,⟨(R u57 Z2922 57),(R (R Z7850 u47 47) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4375 u38 38) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5869 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z7278,Z2225,Z2225⟩,(R Z3181 u64 64)⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4925 u38 38) u79 79) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1504 32),(R Z6400 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2599,(R Z7451 u16 16),Z2599,Z2599⟩,Z3425⟩,⟨⟨(R u78 Z704 78),Z5262,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1773,Z6816,Z1773,Z1773⟩,⟨(R u117 Z2743 117),(R Z7681 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4206 u38 38) u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1119 86),(R (R Z5657 u38 38) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2081 u112 112),Z7135,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2944 121)⟩,⟨⟨Z323,(R (R Z4492 u38 38) u102 102),Z323,Z323⟩,⟨Z1319,(R Z6100 u64 64),Z1319,Z1319⟩,⟨(R u106 Z2270 106),Z7347,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3245⟩,⟨⟨(R u4 Z554 4),(R (R Z4965 u79 79) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1559 32),(R Z6529 u64 64),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2658,(R Z7472 u16 16),Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u65 Z854 65),(R (R Z5328 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z6886 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7704 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4266 u38 38) u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1157,(R (R Z5693 u38 38) u102 102),Z1157,Z1157⟩,⟨(R u106 Z2166 106),(R Z7191 u16 16),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z367 68),Z4540,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,Z6214,Z1364,Z1364⟩,⟨Z2345,(R Z7409 u16 16),Z2345,Z2345⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z615,(R Z5008 u79 79),Z615,Z615⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6634,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2678,(R Z7511 u64 64),Z2678,Z2678⟩,Z3593⟩,⟨⟨Z941,Z5396,Z941,Z941⟩,⟨(R u68 Z1860 68),(R Z6942 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R Z7747 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4322 u38 38) u91 91) u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,Z5739,Z1179,Z1179⟩,⟨(R u106 Z2187 106),Z7238,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z421 65),Z4692,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z6316 u16 16),Z1447,Z1447⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7434 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3373⟩,⟨⟨(R u78 Z687 78),Z5200,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R Z6730 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),(R Z7596 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3645⟩,⟨⟨(R u4 Z987 4),(R (R (R (R Z5451 u38 38) u91 91) u102 102) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2001 u47 47),Z6999,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2900,(R Z7817 u64 64),Z2900,Z2900⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3885,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),(R Z5473 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,Z7023,Z2008,Z2008⟩,⟨Z2905,Z7828,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z173 68),(R Z4348 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1205 u22 22),Z5752,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2210 u47 47),(R Z7247 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z430 65),Z4714,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R Z6334 u16 16),Z1474,Z1474⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7439 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3382⟩,⟨⟨(R u78 Z692 78),(R Z5214 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1706,(R Z6764 u16 16),Z1706,Z1706⟩,⟨(R u53 Z2728 53),(R Z7622 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4104 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z5526 u38 38) u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,(R Z7077 u16 16),Z2030,Z2030⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z4408,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),(R Z5970 u16 16),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z7292 u64 64),Z2235,Z2235⟩,Z3206⟩,⟨⟨Z500,(R (R (R Z4940 u38 38) u79 79) u102 102),Z500,Z500⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6430,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2609,(R Z7456 u16 16),Z2609,Z2609⟩,Z3460⟩,⟨⟨(R (R Z728 u16 16) u47 47),Z5298,(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1799,Z6842,Z1799,Z1799⟩,⟨(R u117 Z2749 117),Z7690,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4240,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1126 86),(R (R Z5674 u38 38) u102 102),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7162 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4502 u38 38) u102 102) u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1335,Z6146,Z1335,Z1335⟩,⟨(R Z2318 u47 47),Z7356,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3257⟩,⟨⟨(R u68 Z574 68),(R Z4977 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1564,(R Z6568 u64 64),Z1564,Z1564⟩,⟨Z2663,(R (R Z7478 u16 16) u64 64),Z2663,Z2663⟩,Z3566⟩,⟨⟨(R Z887 u22 22),(R (R Z5358 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1833 4),(R Z6917 u16 16),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),(R Z7717 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4294,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,(R (R Z5698 u38 38) u102 102),Z1163,Z1163⟩,⟨(R u106 Z2174 106),(R Z7196 u16 16),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z378 68),Z4600,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1398,Z6242,Z1398,Z1398⟩,⟨(R (R (R Z2373 u14 14) u38 38) u42 42),(R Z7417 u16 16),(R (R (R Z2373 u14 14) u38 38) u42 42),(R (R (R Z2373 u14 14) u38 38) u42 42)⟩,Z3331⟩,⟨⟨(R u78 Z634 78),(R Z5034 u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1607 32),Z6654,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2690,(R Z7556 u64 64),Z2690,Z2690⟩,Z3615⟩,⟨⟨(R Z967 u91 91),(R Z5409 u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1885 53),Z6964,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2848 117),(R (R Z7767 u47 47) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4054 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R (R Z5485 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2014,(R Z7031 u47 47),Z2014,Z2014⟩,⟨Z2909,(R Z7836 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4359 u91 91) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1215,Z5837,Z1215,Z1215⟩,⟨Z2217,Z7259,Z2217,Z2217⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z461 u14 14),(R Z4724 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1495,(R (R Z6348 u16 16) u64 64),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7443 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3413⟩,⟨⟨(R u78 Z696 78),Z5233,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1736 u42 42),(R Z6784 u16 16),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7642 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4118 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1108 86),(R (R Z5530 u38 38) u102 102),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u48 Z2050 48),Z7093,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2937 121)⟩,⟨⟨Z281,Z4416,Z281,Z281⟩,⟨Z1300,Z5998,Z1300,Z1300⟩,⟨Z2239,(R Z7300 u16 16),Z2239,Z2239⟩,Z3211⟩,⟨⟨Z517,(R Z4951 u79 79),Z517,Z517⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6462,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2623,(R (R Z7460 u16 16) u64 64),Z2623,Z2623⟩,Z3491⟩,⟨⟨Z811,(R Z5304 u124 124),Z811,Z811⟩,⟨Z1808,(R Z6855 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2755 53),Z7695,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4248,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z5678 u38 38) u102 102),Z1134,Z1134⟩,⟨(R u121 Z2121 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z4510 u38 38) u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,(R Z6168 u64 64),Z1339,Z1339⟩,⟨Z2322,(R Z7387 u64 64),Z2322,Z2322⟩,Z3261⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4996 u38 38) u79 79) u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1568,Z6602,Z1568,Z1568⟩,⟨Z2668,(R (R Z7485 u16 16) u64 64),Z2668,Z2668⟩,Z3577⟩,⟨⟨(R u86 Z901 86),(R (R Z5362 u38 38) u102 102),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1838 4),(R Z6935 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R Z7726 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4299,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1167,(R (R Z5703 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u106 Z2178 106),(R Z7200 u16 16),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z389 1),Z4636,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1407 32),(R Z6292 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2438,(R Z7424 u16 16),Z2438,Z2438⟩,Z3351⟩,⟨⟨(R u78 Z680 78),(R Z5047 u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6682,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2704,(R Z7577 u64 64),Z2704,Z2704⟩,Z3632⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5419 u38 38) u91 91) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z6982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),Z7783,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z5496 u91 91) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2021,(R Z7038 u16 16),Z2021,Z2021⟩,⟨(R u57 Z2917 57),(R Z7842 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4366 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1235,(R Z5860 u124 124),Z1235,Z1235⟩,⟨Z2222,Z7266,Z2222,Z2222⟩,Z3175⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4921 u79 79),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1499,Z6378,Z1499,Z1499⟩,⟨Z2581,(R Z7448 u16 16),Z2581,Z2581⟩,Z3420⟩,⟨⟨(R u78 Z700 78),(R (R Z5250 u38 38) u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1761 u102 102),(R (R Z6790 u16 16) u47 47),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2740 117),(R Z7666 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1116 86),Z5565,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7126,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u121 Z2941 121)⟩,⟨⟨Z303,(R (R Z4482 u38 38) u102 102),Z303,Z303⟩,⟨Z1311,Z6074,Z1311,Z1311⟩,⟨(R u48 Z2248 48),Z7330,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4957 u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1556 32),Z6510,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2646,(R (R Z7467 u16 16) u64 64),Z2646,Z2646⟩,Z3500⟩,⟨⟨(R u65 Z845 65),(R Z5318 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z6880 u64 64),Z1816,Z1816⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7701,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4256 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,(R (R (R Z5684 u38 38) u102 102) u124 124),Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z7188 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z361 68),Z4530,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z6202,Z1349,Z1349⟩,⟨Z2336,(R Z7400 u16 16),Z2336,Z2336⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5000 u38 38) u79 79) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1572,Z6622,Z1572,Z1572⟩,⟨Z2674,(R Z7500 u64 64),Z2674,Z2674⟩,Z3586⟩,⟨⟨Z935,(R Z5387 u124 124),Z935,Z935⟩,⟨(R u68 Z1854 68),(R Z6939 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2834 117),(R Z7732 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4308,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1175,(R (R Z5707 u38 38) u102 102),Z1175,Z1175⟩,⟨(R u106 Z2184 106),Z7227,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3072⟩,⟨⟨(R u1 Z398 1),(R Z4683 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6306 u16 16),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2449 u79 79) u112 112),(R (R Z7431 u16 16) u47 47),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3357⟩,⟨⟨(R u78 Z684 78),(R (R Z5055 u79 79) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z6708 u47 47) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z7587 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3641⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5445 u38 38) u91 91) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1981,(R Z6991 u64 64),Z1981,Z1981⟩,⟨Z2896,(R (R Z7795 u47 47) u64 64),Z2896,Z2896⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4088 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5508 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2026,(R Z7072 u16 16),Z2026,Z2026⟩,⟨(R u57 Z2928 57),(R Z7851 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4376 u38 38) u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z5872 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z7280 u47 47),Z2226,Z2226⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z478 78),(R Z4928 u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1507,Z6406,Z1507,Z1507⟩,⟨Z2601,(R (R Z7452 u16 16) u64 64),Z2601,Z2601⟩,Z3427⟩,⟨⟨Z716,Z5263,Z716,Z716⟩,⟨Z1782,(R Z6828 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2744 117),(R Z7684 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4208 u38 38) u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5658 u38 38) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z7136 u64 64),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z328 u79 79),(R (R Z4493 u38 38) u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1322,(R Z6110 u16 16),Z1322,Z1322⟩,⟨(R u106 Z2272 106),Z7349,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3246⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4967 u38 38) u79 79) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1560 32),(R Z6530 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R (R Z7473 u16 16) u64 64),Z2659,Z2659⟩,Z3536⟩,⟨⟨Z859,(R (R Z5352 u38 38) u102 102),Z859,Z859⟩,⟨(R u4 Z1825 4),(R Z6900 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,(R Z7711 u64 64),Z2806,Z2806⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4268 u38 38) u102 102),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1158,(R (R Z5694 u38 38) u102 102),Z1158,Z1158⟩,⟨(R u106 Z2167 106),(R Z7192 u16 16),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z371 68),(R Z4544 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1365,(R Z6222 u47 47),Z1365,Z1365⟩,⟨Z2346,(R (R Z7410 u16 16) u64 64),Z2346,Z2346⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R Z621 u14 14),(R (R Z5009 u79 79) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6642 u47 47),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2679,Z7520,Z2679,Z2679⟩,Z3595⟩,⟨⟨Z942,Z5403,Z942,Z942⟩,⟨(R u68 Z1862 68),(R (R Z6943 u16 16) u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R Z7753 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4324 u38 38) u91 91) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,(R Z5740 u124 124),Z1181,Z1181⟩,⟨(R u106 Z2188 106),Z7242,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3076⟩,⟨⟨(R u65 Z422 65),Z4696,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1469,(R Z6318 u16 16),Z1469,Z1469⟩,⟨(R u48 Z2465 48),(R Z7435 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3375⟩,⟨⟨(R u78 Z688 78),Z5206,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1692 65),(R Z6733 u16 16),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z7599,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3649⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5452 u38 38) u91 91) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2003 u47 47),(R Z7000 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2901,(R Z7820 u47 47),Z2901,Z2901⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25147 ok25147)
