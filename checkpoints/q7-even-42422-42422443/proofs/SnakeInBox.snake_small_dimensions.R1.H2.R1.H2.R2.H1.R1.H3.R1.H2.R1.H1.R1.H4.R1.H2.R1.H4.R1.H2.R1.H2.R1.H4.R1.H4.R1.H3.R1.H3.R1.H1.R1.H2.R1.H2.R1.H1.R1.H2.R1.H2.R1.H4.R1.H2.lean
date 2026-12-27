import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s21333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026919680013271092) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 1022431474555158548) (lf 7046832169) (lf 7046832169)) (node (lf 14430134419) (lf 101166210285606) (lf 14430134419) (lf 14430134419)) (lf 8523817079)) (node (node (lf 1384601) (lf 1117018059967332359) (lf 1384601) (lf 1384601)) (node (lf 1466531) (lf 1022438074309378108) (lf 1466531) (lf 1466531)) (lf 14765670554) (lf 3244303)) (node (node (lf 83418980840614172431630340) (lf 1035945572643422294) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548469) (lf 8560027918612425900046) (lf 1548469) (lf 1548469)) (lf 131407277777095) (lf 3391845)) (node (node (lf 6241624077) (lf 963883575726997582) (lf 6241624077) (lf 6241624077)) (node (lf 7047028805) (lf 87970996813846) (lf 7047028805) (lf 7047028805)) (lf 8523735143) (lf 113260301967438))) (node (node (node (lf 1335431) (lf 1117005966212005966) (lf 1335431) (lf 1335431)) (node (lf 1400971) (lf 10067140630) (lf 1400971) (lf 1400971)) (node (lf 102762974726248130400518164) (lf 108863462883376) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144050661371723990)) (node (node (lf 9887652990688889487364) (lf 1144050653250650119) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025317) (lf 15235481688) (lf 134702591025317) (lf 134702591025317)) (lf 53332690051161) (lf 3375405)) (node (node (lf 1677910037) (lf 1117024659587399792) (lf 1677910037) (lf 1677910037)) (node (lf 12819308721) (lf 107761669537806) (lf 12819308721) (lf 12819308721)) (lf 62129454227529) (lf 3285391)) (node (node (lf 855771900802154638) (lf 8855446079352376918102) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027366541) (lf 96767358402586) (lf 14027366541) (lf 14027366541)) (lf 62129454063665) (lf 136350046027781))) (node (node (node (lf 1613957) (lf 131950321729620) (lf 1613957) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 1022420480244023328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415255) (lf 118759872987196) (lf 135804250415255) (lf 135804250415255)) (lf 1121530463204868280)) (node (node (lf 2214731789) (lf 963865988372807726) (lf 2214731789) (lf 2214731789)) (node (lf 4228177943) (lf 84671790792716) (lf 4228177943) (lf 4228177943)) (lf 123709622460577) (lf 3350935)) (node (node (lf 14563877013) (lf 1144039658134208556) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 8117288049742616723476) (lf 14161584323) (lf 14161584323)) (lf 9150666052579048063176) (lf 3187075)) (node (node (lf 11476983971) (lf 9372063008604333998182) (lf 11476983971) (lf 11476983971)) (node (lf 52232238784527) (lf 107762877497376) (lf 52232238784527) (lf 52232238784527)) (lf 1085498367650955440) (lf 125353251864620))) (node (node (node (lf 598021) (lf 1117010363385823239) (lf 598021) (lf 598021)) (node (lf 62125695672337) (lf 1022420480646676518) (lf 62125695672337) (lf 62125695672337)) (node (lf 103972048137830297584074776) (lf 118761215164496) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114775742)) (node (node (lf 1204243) (lf 113260301549646) (lf 1204243) (lf 1204243)) (node (lf 1116994424494424216) (lf 891789698342109196) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 107598678076773038304280644) (lf 3391829)) (node (node (lf 6241394715) (lf 9372026949020989390894) (lf 6241394715) (lf 6241394715)) (node (lf 98531217821732469624815622) (lf 8117414150532183326740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130857723248810) (lf 9060384773)) (node (node (lf 88859811084653856798556166) (lf 1022399588314824718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174948559) (lf 101166076067876) (lf 16174948559) (lf 16174948559)) (lf 1108019663920054450) (lf 1035923580733145134)))) (node (node (node (node (lf 155659) (lf 1116991671687872517) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 1044959918052671508) (lf 12416524455) (lf 12416524455)) (node (lf 48933972369477) (lf 7231979452087373643814) (lf 48933972369477) (lf 48933972369477)) (lf 8523800679)) (node (node (lf 1006739467) (lf 1080990363332509798) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 15235268670) (lf 33538930286613) (lf 33538930286613)) (lf 1810525) (lf 3277077)) (node (node (lf 98966046916740) (lf 1026943870946803808) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564831) (lf 91268994875406) (lf 1564831) (lf 1564831)) (lf 9076870068535266394310) (lf 3539301)) (node (node (lf 88521357615255) (lf 9150611994532729618510) (lf 88521357615255) (lf 88521357615255)) (node (lf 13490512069) (lf 8560036930209727168534) (lf 13490512069) (lf 13490512069)) (lf 8523735087) (lf 117658348077061))) (node (node (node (lf 1335443) (lf 117653516222469) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1022418280818081818) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775721031) (lf 11811930160) (lf 52232775721031) (lf 52232775721031)) (lf 13872496543863466164280)) (node (node (lf 9961593089371192508422) (lf 113260301500460) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759972) (lf 15571116136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690018337) (lf 3457327)) (node (node (lf 2214797333) (lf 1008905279020367916) (lf 2214797333) (lf 2214797333)) (node (lf 12685090977) (lf 120955809267726) (lf 12685090977) (lf 12685090977)) (lf 108807751488355205353373736) (lf 3457393)) (node (node (lf 1297089471455625232) (lf 9150666042126304673878) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14832672909) (lf 118757591285786) (lf 14832672909) (lf 14832672909)) (lf 13577312604388730732592) (lf 139648581017726))) (node (node (node (lf 581639) (lf 136348502523988) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1022435873407041568) (lf 97318524477583) (lf 97318524477583)) (node (lf 972895731106496662) (lf 127555966140476) (lf 972895731106496662) (lf 972895731106496662)) (lf 208914457788476)) (node (node (lf 5436088337) (lf 1080959578684653614) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 8117288045344570212364) (lf 1515577) (lf 1515577)) (lf 123709823778976) (lf 3260741)) (node (node (lf 7969822190145161576596) (lf 8264952088618760306734) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042021443) (lf 90169885884436) (lf 55531042021443) (lf 55531042021443)) (lf 9150666052579047833768) (lf 3416479)) (node (node (lf 55528894341157) (lf 1022405085738827788) (lf 55528894341157) (lf 55528894341157)) (node (lf 130855844044998) (lf 108862389141536) (lf 130855844044998) (lf 130855844044998)) (lf 679987) (lf 131948911886341))) (node (node (node (lf 1106053) (lf 1026943867054456839) (lf 1106053) (lf 1106053)) (node (lf 11216124826914660876304) (lf 15235072038) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136903762043081) (lf 120960775323736) (lf 136903762043081) (lf 136903762043081)) (lf 3514795)) (node (node (lf 10403094675) (lf 1080977170870698062) (lf 10403094675) (lf 10403094675)) (node (lf 12684976283) (lf 118756651761676) (lf 12684976283) (lf 12684976283)) (lf 128108474179749) (lf 3424599)) (node (node (lf 4093861901) (lf 8412724202890844700724) (lf 4093861901) (lf 4093861901)) (node (lf 127008023109831) (lf 7674728321559367811092) (lf 127008023109831) (lf 127008023109831)) (lf 7584194605) (lf 131950455947269)) (node (node (lf 1035920284480454790) (lf 1022431474152505358) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16174948553) (lf 104464611000356) (lf 16174948553) (lf 16174948553)) (lf 8121131093) (lf 1116988374025961518)))) (node (node (node (node (lf 548883) (lf 1144013270325116980) (lf 548883) (lf 548883)) (node (lf 15637749925) (lf 1022407285433204758) (lf 15637749925) (lf 15637749925)) (node (lf 51133264076869) (lf 127554489745446) (lf 51133264076869) (lf 51133264076869)) (lf 974951)) (node (node (lf 9597722763) (lf 1144040758250029158) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 124807858077766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761941) (lf 3277079)) (node (node (lf 118207768879251) (lf 1144037461258649696) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 96766553096206) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3457383)) (node (node (lf 105014166282391) (lf 1008923970718318676) (lf 105014166282391) (lf 105014166282391)) (node (lf 14027399365) (lf 103364159832086) (lf 14027399365) (lf 14027399365)) (lf 16175194287) (lf 125354929586181))) (node (node (node (lf 1089541) (lf 123154228576340) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1022435873004388378) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834326425623) (lf 120958627840056) (lf 47834326425623) (lf 47834326425623)) (lf 136905641238713)) (node (node (lf 6420178585566483398790) (lf 125354929586220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424645268) (lf 5903624713299868942348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332555735073) (lf 3309873)) (node (node (lf 5972959257) (lf 131948912214060) (lf 5972959257) (lf 5972959257)) (node (lf 104466222612656) (lf 6124994653782087483412) (lf 104466222612656) (lf 104466222612656)) (lf 136904835915945) (lf 3424627)) (node (node (lf 15100813471) (lf 8855473106447699329120) (lf 15100813471) (lf 15100813471)) (node (lf 120960239304844) (lf 90170691190816) (lf 120960239304844) (lf 120960239304844)) (lf 132507057856721) (lf 98964972404780))) (node (node (node (lf 1630343) (lf 1008923973335646294) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 15235022880) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 127556100358206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69826438225983)) (node (node (lf 11879456911) (lf 98966650388532) (lf 11879456911) (lf 11879456911)) (node (lf 66524279119913) (lf 7010510422517748121612) (lf 66524279119913) (lf 66524279119913)) (lf 843875) (lf 3211591)) (node (node (lf 10671579275) (lf 1116988373153251374) (lf 10671579275) (lf 10671579275)) (node (lf 15369543875) (lf 7231871355800711905300) (lf 15369543875) (lf 15369543875)) (lf 909411) (lf 3539325)) (node (node (lf 125906229469349) (lf 1022421578413490188) (lf 125906229469349) (lf 125906229469349)) (node (lf 1071971074416623758) (lf 10738188320) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007251) (lf 139646903238700))) (node (node (node (lf 1646727) (lf 1117015860944044039) (lf 1646727) (lf 1646727)) (node (lf 16174686377) (lf 15235153968) (lf 16174686377) (lf 16174686377)) (node (lf 1117015867454570696) (lf 15570108510) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227913)) (node (node (lf 12013723795) (lf 123155906297940) (lf 12013723795) (lf 12013723795)) (node (lf 104466222497946) (lf 8559955861018387841038) (lf 104466222497946) (lf 104466222497946)) (lf 8707908163813707907236) (lf 3342681)) (node (node (lf 4093911061) (lf 9371954894725486215220) (lf 4093911061) (lf 4093911061)) (node (lf 8486466157489772093574) (lf 891794096388620308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957) (lf 10604290092)) (node (node (lf 2751782949) (lf 1022399588717477908) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353737) (lf 127554355527716) (lf 132506252353737) (lf 132506252353737)) (lf 958517) (lf 1144009971924451374)))) (node (node (node (node (lf 1335429) (lf 1080977167783411717) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 1022421579084578838) (lf 3154485291) (lf 3154485291)) (node (lf 102762089264516544363790356) (lf 103365904662576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130775)) (node (node (lf 11476787339) (lf 1144046255673950320) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1044959922079203408) (lf 101716973740181) (lf 101716973740181)) (lf 69825498701903) (lf 3244321)) (node (node (lf 7895918115861830975622) (lf 1144039660281905252) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 140200551768223) (lf 103363622961166) (lf 140200551768223) (lf 140200551768223)) (lf 57731273498665) (lf 3309929)) (node (node (lf 105014031999119) (lf 1144046255204073556) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638077641) (lf 10067099670) (lf 15638077641) (lf 15638077641)) (lf 17114718415) (lf 126454441500774))) (node (node (node (lf 565253) (lf 125351037140999) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 15234973722) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038389123694614) (lf 882808887366418492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1121531563521933496)) (node (node (lf 1140973581) (lf 139648580960300) (lf 1140973581) (lf 1140973581)) (node (lf 4228325399) (lf 8117234002149041668108) (lf 4228325399) (lf 4228325399)) (lf 12986944727638820388896) (lf 3473717)) (node (node (lf 12416393367) (lf 1117015860944044076) (lf 12416393367) (lf 12416393367)) (node (lf 103366442483872) (lf 6936669407425293664276) (lf 103366442483872) (lf 103366442483872)) (lf 136904835899593) (lf 3375481)) (node (node (lf 2617548835) (lf 9371981942711529554020) (lf 2617548835) (lf 2617548835)) (node (lf 1062970472298741900) (lf 103364830920736) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1085498367919587536) (lf 117653515894789))) (node (node (node (lf 598023) (lf 1080981565829988357) (lf 598023) (lf 598023)) (node (lf 8781505959233624260750) (lf 1022420480512458788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 114362497499206) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884026638398)) (node (node (lf 14026940557) (lf 1035926880945750068) (lf 14026940557) (lf 14026940557)) (node (lf 16711622837) (lf 846753702068322316) (lf 16711622837) (lf 16711622837)) (lf 1859779) (lf 3244369)) (node (node (lf 1269899) (lf 9371954891426951331886) (lf 1269899) (lf 1269899)) (node (lf 56630151028807) (lf 6936804515414115024916) (lf 56630151028807) (lf 56630151028807)) (lf 1941675) (lf 3441023)) (node (node (lf 1026919682161262724) (lf 1022438071088152588) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632502259728) (lf 7010510435711887654948) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023603) (lf 963865983540641797))) (node (node (node (lf 1646725) (lf 1080989262411497477) (lf 1646725) (lf 1646725)) (node (lf 434227) (lf 1044959920468590648) (lf 434227) (lf 434227)) (lf 9150593986187843141784) (lf 3195149)) (node (node (lf 1220629) (lf 136350046027860) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 84671925010446) (lf 4094074925) (lf 4094074925)) (lf 57731273252903) (lf 3408225)) (node (node (lf 6241624097) (lf 9371972909123995729972) (lf 6241624097) (lf 6241624097)) (node (lf 5973286983) (lf 120956211920916) (lf 5973286983) (lf 5973286983)) (lf 7584211047) (lf 95668115922990)) (node (node (lf 3288670245) (lf 1022418280415428628) (lf 3288670245) (lf 3288670245)) (node (lf 5839167571) (lf 6936804525309719674918) (lf 5839167571) (lf 5839167571)) (lf 16712114357) (lf 963869282075574277))))) (node (node (node (node (node (lf 155655) (lf 1026919677798285319) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 1022435872601735188) (lf 7046897705) (lf 7046897705)) (node (lf 1728707) (lf 7010609516003201613862) (lf 1728707) (lf 1728707)) (lf 8121147495)) (node (node (lf 1646745) (lf 1144039658134208517) (lf 1646745) (lf 1646745)) (node (lf 1466515) (lf 1044959920737026108) (lf 1466515) (lf 1466515)) (lf 1802394) (lf 3260687)) (node (node (lf 810731505810817156) (lf 1080981568917209174) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 90169483231246) (lf 1564735) (lf 1564735)) (lf 128108608413863) (lf 3424613)) (node (node (lf 10478164998020239933460) (lf 8265105228598277226574) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 5973352521) (lf 6125057705276382412822) (lf 5973352521) (lf 5973352521)) (lf 7449927759) (lf 10603888645))) (node (node (node (lf 1597575) (lf 1117005965339246599) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 15234940950) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 114361021104176) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 79174300680324) (lf 1144050653854679160) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702591025301) (lf 14764761180) (lf 134702591025301) (lf 134702591025301)) (lf 53332690051153) (lf 3457325)) (node (node (lf 2214797335) (lf 1144046257351671920) (lf 2214797335) (lf 2214797335)) (node (lf 12819308705) (lf 108861181181966) (lf 12819308705) (lf 12819308705)) (lf 62129454227497) (lf 3375473)) (node (node (lf 855771350710796430) (lf 9150593984532266614870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15906611409) (lf 101165404979226) (lf 15906611409) (lf 15906611409)) (lf 13577312605488510992464) (lf 136350046134392))) (node (node (node (lf 122887) (lf 136347495596037) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 1022424878290599968) (lf 97318524510375) (lf 97318524510375)) (node (lf 118211661586583) (lf 120958896275516) (lf 118211661586583) (lf 118211661586583)) (lf 208914994790492)) (node (node (lf 3288473613) (lf 1008901984646594606) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544570687526) (lf 6493974566855176880140) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 123709823844560) (lf 3547567)) (node (node (lf 12416458905) (lf 1080990361923141676) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 87970862596116) (lf 14161600707) (lf 14161600707)) (lf 9150666052579048063144) (lf 3219847)) (node (node (lf 12013854883) (lf 1022398488668962828) (lf 12013854883) (lf 12013854883)) (node (lf 52232104501263) (lf 7674737335355692335136) (lf 52232104501263) (lf 52232104501263)) (lf 1085497268139327664) (lf 125353386082348))) (node (node (node (lf 598033) (lf 1117010364392734806) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 855775195309785126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103972048137830297449857048) (lf 120960238452816) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17114710206)) (node (node (lf 1543675923) (lf 963883580558852174) (lf 1543675923) (lf 1543675923)) (node (lf 12819341491) (lf 8560181039900245147660) (lf 12819341491) (lf 12819341491)) (lf 107598678076773038304280612) (lf 3424597)) (node (node (lf 1812111373) (lf 9372062977818008420398) (lf 1812111373) (lf 1812111373)) (node (lf 127008023060679) (lf 103364025614356) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 8926167047)) (node (node (lf 127005338427555) (lf 1022407284896333838) (lf 127005338427555) (lf 127005338427555)) (node (lf 132506252353743) (lf 7010609514903689986084) (lf 132506252353743) (lf 132506252353743)) (lf 2007157) (lf 1080959575597105157)))) (node (node (node (node (lf 286731) (lf 1116991672560844852) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 9932922900) (lf 15637749927) (lf 15637749927)) (node (lf 48933972369429) (lf 8117423167627042734118) (lf 48933972369429) (lf 48933972369429)) (lf 8523800663)) (node (node (lf 2885787659) (lf 1080990363466727526) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 15235317828) (lf 31339638464533) (lf 31339638464533)) (lf 6510321749) (lf 3162391)) (node (node (lf 98966248267908) (lf 1035951070201561184) (lf 98966248267908) (lf 98966248267908)) (node (lf 2089151) (lf 7674638246268285353998) (lf 2089151) (lf 2089151)) (lf 9076870068535266394278) (lf 3359079)) (node (node (lf 88521357615247) (lf 8855473096552094679118) (lf 88521357615247) (lf 88521357615247)) (node (lf 14027399367) (lf 91269531746326) (lf 14027399367) (lf 14027399367)) (lf 16175194343) (lf 117658348478550))) (node (node (node (lf 1597587) (lf 117656670355540) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1022420479841370138) (lf 33538124849165) (lf 33538124849165)) (node (lf 65427317923927) (lf 127555160834096) (lf 65427317923927) (lf 65427317923927)) (lf 13872496543863466033208)) (node (node (lf 113811198713999) (lf 10603888684) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 5903597691702104670220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332689952801) (lf 3178801)) (node (node (lf 3825410069) (lf 1026919677798285356) (lf 3825410069) (lf 3825410069)) (node (lf 12685025441) (lf 9530228750) (lf 12685025441) (lf 12685025441)) (lf 132506789404901) (lf 3482023)) (node (node (lf 10805829785) (lf 8486529217773582450784) (lf 10805829785) (lf 10805829785)) (node (lf 15906414733) (lf 120956614574106) (lf 15906414733) (lf 15906414733)) (lf 132507192074449) (lf 139648580960263))) (node (node (node (lf 1171591) (lf 139646433132549) (lf 1171591) (lf 1171591)) (node (lf 131403519221903) (lf 1022438072430329888) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108004270019068054) (lf 118760007204926) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1711431637323710524)) (node (node (lf 5436219409) (lf 1116988375703683118) (lf 5436219409) (lf 5436219409)) (node (lf 3825639465) (lf 87970325725196) (lf 3825639465) (lf 3825639465)) (lf 123709555343520) (lf 3293509)) (node (node (lf 1269787) (lf 8412526041208705155118) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 6789149498030877360148) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 909421) (lf 3441021)) (node (node (lf 88253503491431971867082756) (lf 1022407284762116108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114363102445710) (lf 114359947362336) (lf 114363102445710) (lf 114363102445710)) (lf 13651122103079349665842) (lf 131950321729580))) (node (node (node (lf 1187975) (lf 1035951068658057312) (lf 1187975) (lf 1187975)) (node (lf 11879702697) (lf 1022418282294476848) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043033) (lf 14496284760) (lf 136903762043033) (lf 136903762043033)) (lf 3383707)) (node (node (lf 12013707411) (lf 1117005967889727566) (lf 12013707411) (lf 12013707411)) (node (lf 12819194011) (lf 120955675049996) (lf 12819194011) (lf 12819194011)) (lf 134705543946405) (lf 3178841)) (node (node (lf 6241345549) (lf 8486511179185817124916) (lf 6241345549) (lf 6241345549)) (node (lf 7896134315035445444742) (lf 8117450179329202356244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 893029) (lf 136348368306183)) (node (node (lf 1035923583082487942) (lf 1022435872199081998) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16175079633) (lf 8560181053094384680996) (lf 16175079633) (lf 16175079633)) (lf 8121131061) (lf 1116988373152940039)))) (node (node (node (node (lf 548899) (lf 113255335444485) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 1022413882503069718) (lf 12416589993) (lf 12416589993)) (node (lf 51133264076821) (lf 101166881374256) (lf 51133264076821) (lf 51133264076821)) (lf 974935)) (node (node (lf 10403029131) (lf 1117024657909678192) (lf 10403029131) (lf 10403029131)) (node (lf 93091568007182266614972436) (lf 15235334214) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1843421) (lf 3293463)) (node (node (lf 118208171548823) (lf 1035953269224816740) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226783) (lf 8560117990604973473806) (lf 12819226783) (lf 12819226783)) (lf 62129454243941) (lf 3178857)) (node (node (lf 87421577519247) (lf 1080987063388209236) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270277) (lf 104463671476246) (lf 14564270277) (lf 14564270277)) (lf 17114718439) (lf 125354929856612))) (node (node (node (lf 106501) (lf 123151745449991) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1022438072027676698) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 12348801080) (lf 52232641372183) (lf 52232641372183)) (lf 136905641107641)) (node (node (lf 7600770206283894702214) (lf 126454441230380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325427) (lf 6789068428839538032652) (lf 4228325427) (lf 4228325427)) (lf 53332287299617) (lf 3375413)) (node (node (lf 5973155865) (lf 1026943867054456876) (lf 5973155865) (lf 5973155865)) (node (lf 104466222612640) (lf 6789077440436839301140) (lf 104466222612640) (lf 104466222612640)) (lf 136905372803301) (lf 3473779)) (node (node (lf 15100813465) (lf 9150621011627589025888) (lf 15100813465) (lf 15100813465)) (node (lf 129756332327052) (lf 96767761055776) (lf 129756332327052) (lf 129756332327052)) (lf 132507057856689) (lf 113258623778860))) (node (node (node (lf 139271) (lf 1026938369496236039) (lf 139271) (lf 139271)) (node (lf 8781442908838841073806) (lf 1022408385884373028) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777753) (lf 114362363281476) (lf 1777753) (lf 1777753)) (lf 1720444884563640414)) (node (node (lf 14026940559) (lf 963869286907691060) (lf 14026940559) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 96766418878476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 811075) (lf 3227975)) (node (node (lf 10671579275) (lf 8412724199592309817390) (lf 10671579275) (lf 10671579275)) (node (lf 15369576645) (lf 91269397528596) (lf 15369576645) (lf 15369576645)) (lf 13355938164704931299370) (lf 3359103)) (node (node (lf 810740302977712260) (lf 1022425976460066828) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130855776862350) (lf 127554087092256) (lf 130855776862350) (lf 130855776862350)) (lf 2007219) (lf 810743599364210734))) (node (node (node (lf 1187973) (lf 1117015861950873696) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 1022420481854636088) (lf 16174686353) (lf 16174686353)) (lf 1008925627905540248) (lf 3260681)) (node (node (lf 14161207443) (lf 125354929586260) (lf 14161207443) (lf 14161207443)) (node (lf 103366039781530) (lf 81373390077966) (lf 103366039781530) (lf 103366039781530)) (lf 9003056068993060733092) (lf 3277151)) (node (node (lf 6241394709) (lf 8486529193584326639668) (lf 6241394709) (lf 6241394709)) (node (lf 1646665) (lf 8560181044298291658772) (lf 1646665) (lf 1646665)) (lf 1974509) (lf 10603560967)) (node (node (lf 3288670247) (lf 1022401787740766228) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353681) (lf 7010555472807673069606) (lf 132506252353681) (lf 132506252353681)) (lf 7852564533) (lf 927840488210939956)))) (node (node (node (node (lf 1597573) (lf 1080977169192976462) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 1022425977131155478) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726248130400632852) (lf 8117423173124600873008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114783975)) (node (node (lf 11476885643) (lf 1144046255808168048) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447589) (lf 15235416144) (lf 103916265447589) (lf 103916265447589)) (lf 69825364418639) (lf 3227941)) (node (node (lf 963853893275631750) (lf 1080990365010231398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819341497) (lf 8117423154432903200782) (lf 12819341497) (lf 12819341497)) (lf 66528037642343) (lf 3342697)) (node (node (lf 720663361889681550) (lf 1144050653250650196) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15638143177) (lf 127553416003606) (lf 15638143177) (lf 15638143177)) (lf 17114718383) (lf 131951999451141))) (node (node (node (lf 1155205) (lf 126450682986501) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 1022407286104293408) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311441748119) (lf 107764756545596) (lf 119311441748119) (lf 119311441748119)) (lf 1121531563521802424)) (node (node (lf 2214731791) (lf 810743601041932334) (lf 2214731791) (lf 2214731791)) (node (lf 3825524759) (lf 81373255860236) (lf 3825524759) (lf 3825524759)) (lf 123709890961617) (lf 3522869)) (node (node (lf 14563877015) (lf 1144037459110920236) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 84672327663636) (lf 4765294659) (lf 4765294659)) (lf 136904835899561) (lf 3408249)) (node (node (lf 11208532131) (lf 9372026978707803340900) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 104464342564896) (lf 1695823) (lf 1695823)) (lf 1085498367919587504) (lf 117656670355500))) (node (node (node (lf 139269) (lf 1080981567239487574) (lf 139269) (lf 139269)) (node (lf 1450033) (lf 1022421580024102948) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 120959567364166) (lf 66526963769429) (lf 66526963769429)) (lf 14093884494345342271550)) (node (node (lf 11879587985) (lf 1080962877219536948) (lf 11879587985) (lf 11879587985)) (node (lf 136901614280857) (lf 103363488743436) (lf 136901614280857) (lf 136901614280857)) (lf 1859747) (lf 3260753)) (node (node (lf 2214813717) (lf 9371972905825460846638) (lf 2214813717) (lf 2214813717)) (node (lf 56630687948871) (lf 7010591491709087449108) (lf 56630687948871) (lf 56630687948871)) (lf 1958115) (lf 3473791)) (node (node (lf 1026919682362613892) (lf 124803965763596) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12396716465226540187664) (lf 91270471270436) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1859795) (lf 1008901983103090734))) (node (node (node (lf 1253521) (lf 1080989263820882020) (lf 1253521) (lf 1253521)) (node (lf 1482931) (lf 15235219512) (lf 1482931) (lf 1482931)) (lf 1117015867454455960) (lf 3244301)) (node (node (lf 3556974613) (lf 139648580960340) (lf 3556974613) (lf 3556974613)) (node (lf 4094074925) (lf 6493974567954688507918) (lf 4094074925) (lf 4094074925)) (lf 108203214782563847118798918) (lf 3490145)) (node (node (lf 4093812749) (lf 9371981916323250487348) (lf 4093812749) (lf 4093812749)) (node (lf 7047028807) (lf 9932881940) (lf 7047028807) (lf 7047028807)) (lf 8523751535) (lf 98966650789940)) (node (node (lf 3825541157) (lf 1022420479438716948) (lf 3825541157) (lf 3825541157)) (node (lf 5839151171) (lf 7010591501604692099110) (lf 5839151171) (lf 5839151171)) (lf 16443547829) (lf 963869285229969460))))) (node (node (node (node (node (lf 286727) (lf 1035926879268028468) (lf 286727) (lf 286727)) (node (lf 11342766245) (lf 1022438071625023508) (lf 11342766245) (lf 11342766245)) (node (lf 1728659) (lf 7231970444888118886438) (lf 1728659) (lf 1728659)) (lf 8121147479)) (node (node (lf 1646761) (lf 1144039658604183652) (lf 1646761) (lf 1646761)) (node (lf 1482805) (lf 15235252284) (lf 1482805) (lf 1482805)) (lf 14765670554) (lf 3326223)) (node (node (lf 83572884127876) (lf 1117010365936238678) (lf 83572884127876) (lf 83572884127876)) (node (lf 8523341871) (lf 8117315068041846112270) (lf 8523341871) (lf 8523341871)) (lf 131407143297191) (lf 3457381)) (node (node (lf 10478164998020239933452) (lf 8412679181188222074958) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 7047094345) (lf 6936714444521079078934) (lf 7047094345) (lf 7047094345)) (lf 7449927727) (lf 10604290132))) (node (node (node (lf 1204363) (lf 1144027563506122757) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 1022405086678351898) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721043) (lf 118759067680816) (lf 52232775721043) (lf 52232775721043)) (lf 66527500640313)) (node (node (lf 1171471) (lf 95668115193900) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 127558583386206) (lf 134702322458773) (lf 134702322458773)) (lf 53332690051105) (lf 3522861)) (node (node (lf 3825410071) (lf 1144050655398183032) (lf 3825410071) (lf 3825410071)) (node (lf 12819243169) (lf 114358739402766) (lf 12819243169) (lf 12819243169)) (lf 66528037642281) (lf 3408241)) (node (node (lf 1318945) (lf 9371954913417183887446) (lf 1318945) (lf 1318945)) (node (lf 14832771213) (lf 103364428267546) (lf 14832771213) (lf 14832771213)) (lf 13577312605488510992432) (lf 136350046150776))) (node (node (node (lf 188423) (lf 136348368306260) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1022425977802244128) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116066455) (lf 1044938474623057980) (lf 135804116066455) (lf 135804116066455)) (lf 208914994790460)) (node (node (lf 5435957261) (lf 1026916383156109358) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245633052694) (lf 6936696424625011425292) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1013430876934635680) (lf 3195205)) (node (node (lf 14563942553) (lf 1144040757645852716) (lf 14563942553) (lf 14563942553)) (node (lf 1017928977795809475) (lf 6125057704176870785044) (lf 1017928977795809475) (lf 1017928977795809475)) (lf 8855486620552901755048) (lf 3375485)) (node (node (lf 8338730055520019054755) (lf 1022399588180606988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 131405666967751) (lf 891800693458386976) (lf 131405666967751) (lf 131405666967751)) (lf 974965) (lf 126450682658821))) (node (node (node (lf 598057) (lf 1144031961552699397) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 1022425978204897318) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509769) (lf 13959413840) (lf 123709622509769) (lf 123709622509769)) (lf 140204243271870)) (node (node (lf 1812127763) (lf 1008919576832639054) (lf 1812127763) (lf 1812127763)) (node (lf 12819341467) (lf 108861046964236) (lf 12819341467) (lf 12819341467)) (lf 107598678076771388835266596) (lf 3473749)) (node (node (lf 4093861909) (lf 1080962874132299828) (lf 4093861909) (lf 4093861909)) (node (lf 118211393151171) (lf 104463537258516) (lf 118211393151171) (lf 118211393151171)) (lf 7584194661) (lf 117656804573189)) (node (node (lf 783718705347707014) (lf 1022420479036063758) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 123709085573265) (lf 846766896207855652) (lf 123709085573265) (lf 123709085573265)) (lf 991349) (lf 1080959577006932014)))) (node (node (node (node (lf 548875) (lf 1116991671687872519) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 15234924564) (lf 11879653541) (lf 11879653541)) (node (lf 51132995625029) (lf 8560145025396877279270) (lf 51132995625029) (lf 51132995625029)) (lf 1040503)) (node (node (lf 5033271307) (lf 1117019160351539302) (lf 5033271307) (lf 5033271307)) (node (lf 33538661720085) (lf 1022431477910601798) (lf 33538661720085) (lf 33538661720085)) (lf 6510321749) (lf 3211543)) (node (node (lf 1237015) (lf 1080987066475348064) (lf 1237015) (lf 1237015)) (node (lf 12819226783) (lf 8117360104038119899150) (lf 12819226783) (lf 12819226783)) (lf 8781695141208057757862) (lf 3408231)) (node (node (lf 105014166282395) (lf 9150621001731984375886) (lf 105014166282395) (lf 105014166282395)) (node (lf 14564270279) (lf 96767089967126) (lf 14564270279) (lf 14564270279)) (lf 17114734831) (lf 123155906297863))) (node (node (node (lf 1597603) (lf 117653516222471) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 1022425977399590938) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 52232775720983) (lf 103366441533496) (lf 52232775720983) (lf 52232775720983)) (lf 136905775456473)) (node (node (lf 96217938911371) (lf 117658348077100) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 6493893502061884063756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332555800657) (lf 3211569)) (node (node (lf 5972893717) (lf 1035926877187244076) (lf 5972893717) (lf 5972893717)) (node (lf 12416589985) (lf 127552879132686) (lf 12416589985) (lf 12416589985)) (lf 136904835916005) (lf 3359091)) (node (node (lf 10805829777) (lf 8855464099248444571744) (lf 10805829777) (lf 10805829777)) (node (lf 15906611341) (lf 127553684439066) (lf 15906611341) (lf 15906611341)) (lf 132507192074417) (lf 139648581034110))) (node (node (node (lf 1237127) (lf 139646903238740) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 124805307940896) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076770979996205891734) (lf 120959030493246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 9731956877) (lf 1144009973467955246) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 6125057699778824273932) (lf 3825639449) (lf 3825639449)) (lf 1013430876934635680) (lf 3342661)) (node (node (lf 10671579283) (lf 9371756733043346669614) (lf 10671579283) (lf 10671579283)) (node (lf 11953940559313576148996) (lf 6936723450620822208532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893027) (lf 3473789)) (node (node (lf 88255274378863047984037892) (lf 1022418279878557708) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071971074416623758) (lf 118757993938976) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023669) (lf 136347495268357))) (node (node (node (lf 1253511) (lf 1080987064797626464) (lf 1253511) (lf 1253511)) (node (lf 11879702673) (lf 1022420481317765168) (lf 11879702673) (lf 11879702673)) (node (lf 136904298930377) (lf 14764720220) (lf 136904298930377) (lf 136904298930377)) (lf 3178761)) (node (node (lf 14161191059) (lf 1144027565653999694) (lf 14161191059) (lf 14161191059)) (node (lf 104466222563498) (lf 9396011020) (lf 104466222563498) (lf 104466222563498)) (lf 9003074085041039229124) (lf 3227993)) (node (node (lf 6241624091) (lf 8855446060660679245876) (lf 6241624091) (lf 6241624091)) (node (lf 8486430125394151096454) (lf 8560172037099036901396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315693613) (lf 139647037456389)) (node (node (lf 1035923583015338118) (lf 124804099981326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 120957285662756) (lf 15101206673) (lf 15101206673)) (lf 958565) (lf 1144009971319816197)))) (node (node (node (node (lf 1138821) (lf 113258623828046) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 1022418280549646358) (lf 15637815465) (lf 15637815465)) (node (lf 48933972254741) (lf 7231970450385677025328) (lf 48933972254741) (lf 48933972254741)) (lf 17114800375)) (node (node (lf 11476770955) (lf 1117024658043895920) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 1022435876628267088) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 53332690001999) (lf 3326231)) (node (node (lf 118208171532435) (lf 1080989265498603620) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 101164599672846) (lf 17114325167) (lf 17114325167)) (lf 66527500755045) (lf 3228009)) (node (node (lf 105014032031895) (lf 1144037459110920276) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638012101) (lf 114359276273686) (lf 15638012101) (lf 15638012101)) (lf 16040911055) (lf 126454441484390))) (node (node (node (lf 172037) (lf 123154362794068) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 124804905287706) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 127555697705016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136904835801273)) (node (node (lf 7600842263877932630150) (lf 131951999451180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825623079) (lf 6936642381429482881036) (lf 3825623079) (lf 3825623079)) (lf 12986944728738600517712) (lf 3391797)) (node (node (lf 10268893333) (lf 1035951066443415596) (lf 10268893333) (lf 10268893333)) (node (lf 104466222547104) (lf 7010438369321756573716) (lf 104466222547104) (lf 104466222547104)) (lf 132506789388489) (lf 3539315)) (node (node (lf 15100813457) (lf 9150666047623862812768) (lf 15100813457) (lf 15100813457)) (node (lf 129757137731724) (lf 101165807632416) (lf 129757137731724) (lf 129757137731724)) (lf 132507057660081) (lf 5637505029))) (node (node (node (lf 204807) (lf 1026938371845161046) (lf 204807) (lf 204807)) (node (lf 8781505959783715651726) (lf 1022413883442593828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348821) (lf 120959433146436) (lf 53332287348821) (lf 53332287348821)) (lf 1720444884563640382)) (node (node (lf 10805715085) (lf 1008905283181477940) (lf 10805715085) (lf 10805715085)) (node (lf 12416622761) (lf 101164465455116) (lf 12416622761) (lf 12416622761)) (lf 1876195) (lf 3260743)) (node (node (lf 1302683) (lf 8855446057362144362542) (lf 1302683) (lf 1302683)) (node (lf 1026930679425286276) (lf 6936768486617095995412) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958125) (lf 3383707)) (node (node (lf 1026913085091496068) (lf 1022431474018287628) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1712209) (lf 6789149506826970382372) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 95663149137925))) (node (node (node (lf 1253509) (lf 1144037459580928096) (lf 1253509) (lf 1253509)) (node (lf 1080961229026295952) (lf 1022421581366280248) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1117015867454570648) (lf 3293449)) (node (node (lf 12013756563) (lf 126454441230420) (lf 12013756563) (lf 12013756563)) (node (lf 104465551409306) (lf 7305586271203111387150) (lf 104465551409306) (lf 104465551409306)) (lf 9003074083391570215076) (lf 3318163)) (node (node (lf 4093911053) (lf 8855464075059188760628) (lf 4093911053) (lf 4093911053)) (node (lf 4899528773) (lf 108861583835156) (lf 4899528773) (lf 4899528773)) (lf 1941733) (lf 10604306476)) (node (node (lf 3825541159) (lf 1022405086275698708) (lf 3825541159) (lf 3825541159)) (node (lf 8855446076609906933904) (lf 8117360117232259432486) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7852433461) (lf 98964972666932)))) (node (node (node (node (lf 1138823) (lf 1080977169327194190) (lf 1138823) (lf 1138823)) (node (lf 1433771) (lf 1022435872735952918) (lf 1433771) (lf 1433771)) (node (lf 102762974708232082422267924) (lf 104465416306736) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783959)) (node (node (lf 765696608578928779) (lf 1144050653250650117) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 103916265447573) (lf 124809066037336) (lf 103916265447573) (lf 103916265447573)) (lf 1576312652513853518) (lf 3326245)) (node (node (lf 963857191877664902) (lf 1117019162029260902) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819341489) (lf 8560145012202737745934) (lf 12819341489) (lf 12819341489)) (lf 66527500755017) (lf 3359083)) (node (node (lf 855771900802187414) (lf 8412724221582542372950) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14832771269) (lf 87971265249306) (lf 14832771269) (lf 14832771269)) (lf 16040714415) (lf 131951999623280))) (node (node (node (lf 1220741) (lf 126452763508820) (lf 1220741) (lf 1220741)) (node (lf 34637770711055) (lf 1022408385615937568) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804250415303) (lf 108864268189756) (lf 135804250415303) (lf 135804250415303)) (lf 9187586568371679461560)) (node (node (lf 3288473615) (lf 927837191353778222) (lf 3288473615) (lf 3288473615)) (node (lf 4228276247) (lf 5903633720499123699724) (lf 4228276247) (lf 4228276247)) (lf 123709890961569) (lf 3424567)) (node (node (lf 10805780629) (lf 1035953265466703916) (lf 10805780629) (lf 10805780629)) (node (lf 5033730115) (lf 6789122476433113088020) (lf 5033730115) (lf 5033730115)) (lf 136905372803273) (lf 3424633)) (node (node (lf 11476967587) (lf 9372063007504822370404) (lf 11476967587) (lf 11476967587)) (node (lf 52232238784583) (lf 7305793446681575456800) (lf 52232238784583) (lf 52232238784583)) (lf 8892402629997261095088) (lf 123154228576300))) (node (node (node (lf 204805) (lf 1080981567373705302) (lf 204805) (lf 204805)) (node (lf 62125695688749) (lf 1044959919126413348) (lf 62125695688749) (lf 62125695688749)) (node (lf 103971162662587912732344344) (lf 13288325190) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114775790)) (node (node (lf 14027071633) (lf 1116991674238566452) (lf 14027071633) (lf 14027071633)) (node (lf 16711622825) (lf 104463000387596) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3342673)) (node (node (lf 2214813709) (lf 8855473078959908634670) (lf 2214813709) (lf 2214813709)) (node (lf 98530627489893313900199942) (lf 7969822183543728963604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958059) (lf 3506559)) (node (node (lf 1368103) (lf 1044959917515800588) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078722576) (lf 96768029491236) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1859763) (lf 1026916381478387758))) (node (node (node (lf 1384593) (lf 1117018059967332357) (lf 1384593) (lf 1384593)) (node (lf 12148170915) (lf 1022421581634715708) (lf 12148170915) (lf 12148170915)) (lf 14832787611) (lf 3162383)) (node (node (lf 5704458261) (lf 1008923974879150166) (lf 5704458261) (lf 5704458261)) (node (lf 499765) (lf 7674566188674247294990) (lf 499765) (lf 499765)) (lf 108203214782563847118798886) (lf 3514795)) (node (node (lf 6241296397) (lf 9372026952319524274228) (lf 6241296397) (lf 6241296397)) (node (lf 5436416069) (lf 127553281785876) (lf 5436416069) (lf 5436416069)) (lf 7584211023) (lf 113260301500421)) (node (node (lf 7046766629) (lf 1022421578950361108) (lf 7046766629) (lf 7046766629)) (node (lf 1761491) (lf 7231952430489609371686) (lf 1761491) (lf 1761491)) (lf 136355885383860) (lf 1008905281503756340))))) (node (node (node (node (node (lf 548871) (lf 1080962875541815348) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 124804502634516) (lf 11879653543) (lf 11879653543)) (node (lf 51133264076883) (lf 103365233573926) (lf 51133264076883) (lf 51133264076883)) (lf 991351)) (node (node (lf 7379454317793767374980) (lf 1144039658738401380) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286629) (lf 1044959920871243838) (lf 33538930286629) (lf 33538930286629)) (lf 1720474) (lf 3195157)) (node (node (lf 810731505810817156) (lf 1144031963700510806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564847) (lf 8560036925811680657422) (lf 1564847) (lf 1564847)) (lf 135805189808295) (lf 3506533)) (node (node (lf 10478164998019837231116) (lf 8486466157483194499150) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 7047159881) (lf 90170020102166) (lf 7047159881) (lf 7047159881)) (lf 8523735119) (lf 10604306516))) (node (node (node (lf 1597579) (lf 1144027563976278094) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1022407285701640218) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 120958090969136) (lf 48934106587207) (lf 48934106587207)) (lf 13872496543863466164312)) (node (node (lf 9961448974183116652550) (lf 98966650126380) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1859678) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332690018385) (lf 3440943)) (node (node (lf 5972893719) (lf 1144009971319816236) (lf 5972893719) (lf 5972893719)) (node (lf 12685090993) (lf 118756785979406) (lf 12685090993) (lf 12685090993)) (lf 108807751456828358694338600) (lf 3441009)) (node (node (lf 6509830161) (lf 8855473100950141190230) (lf 6509830161) (lf 6509830161)) (node (lf 15906513037) (lf 114359544709146) (lf 15906513037) (lf 15906513037)) (lf 13577312605488510795824) (lf 139648580960261))) (node (node (node (lf 319495) (lf 136347495596039) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 1022431475360464928) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068102) (lf 12617236540) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 208914994659388)) (node (node (lf 3288604689) (lf 1035923582410866734) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544167936022) (lf 7674566187574735667212) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 123709823844512) (lf 3227973)) (node (node (lf 14564139161) (lf 1144046255204073516) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 6936714443421567451156) (lf 1613893) (lf 1613893)) (lf 9150634525732254580904) (lf 3391869)) (node (node (lf 1351717) (lf 1022401787203895308) (lf 1351717) (lf 1351717)) (node (lf 114912858267791) (lf 8560181050895361425440) (lf 114912858267791) (lf 114912858267791)) (lf 958547) (lf 126452763508780))) (node (node (node (lf 79791760605869320014184452) (lf 1144031962022789206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914795094032) (lf 1044959919260631078) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 127557308317776) (lf 136904298930391) (lf 136904298930391)) (lf 3416479)) (node (node (lf 10134659219) (lf 1035941174596911182) (lf 10134659219) (lf 10134659219)) (node (lf 12685041819) (lf 114358605185036) (lf 12685041819) (lf 12685041819)) (lf 134705812644037) (lf 3490133)) (node (node (lf 6241345557) (lf 1144013269855010868) (lf 6241345557) (lf 6241345557)) (node (lf 127008023044291) (lf 7305793440084505690132) (lf 127008023044291) (lf 127008023044291)) (lf 925805) (lf 125353386082309)) (node (node (lf 8486285992611741450374) (lf 1022425976594284558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206729) (lf 103365099356196) (lf 15101206729) (lf 15101206729)) (lf 8121131109) (lf 1116988373152940037)))) (node (node (node (node (lf 286739) (lf 1144013269854748677) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 1022405086409916438) (lf 12416524453) (lf 12416524453)) (node (lf 46734814781461) (lf 104464745218086) (lf 46734814781461) (lf 46734814781461)) (lf 7986798679)) (node (node (lf 1812062219) (lf 1144040758115811430) (lf 1812062219) (lf 1812062219)) (node (lf 93091568025198314593337380) (lf 1022435875957178438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 794717) (lf 3227927)) (node (node (lf 10256777027746147745798) (lf 1117015863494377568) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325167) (lf 8560081961807954444302) (lf 17114325167) (lf 17114325167)) (lf 9076870067985174806694) (lf 3424615)) (node (node (lf 88521357582479) (lf 9150666037728258162766) (lf 88521357582479) (lf 88521357582479)) (node (lf 15638012103) (lf 101165136543766) (lf 15638012103) (lf 15638012103)) (lf 16175194319) (lf 123155906617440))) (node (node (node (lf 7158066364012550996100) (lf 117656804573268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1022431474957811738) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 104465953177656) (lf 48934106488855) (lf 48934106488855)) (lf 136905641238745)) (node (node (lf 113811198828687) (lf 123155906297900) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857884217955877012) (lf 7674485122781442850828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332555800609) (lf 3244337)) (node (node (lf 3825475609) (lf 963883575726948396) (lf 3825475609) (lf 3825475609)) (node (lf 855787295642878112) (lf 5903633724897170210836) (lf 855787295642878112) (lf 855787295642878112)) (lf 136905372803303) (lf 3391859)) (node (node (lf 123705863954577) (lf 9150612004428334268512) (lf 123705863954577) (lf 123705863954577)) (node (lf 129757137731780) (lf 6125057710773940551712) (lf 129757137731780) (lf 129757137731780)) (lf 132507191877809) (lf 95666437472300))) (node (node (node (lf 1368199) (lf 1008923970718318599) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 1044959918857977888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1108004270018969750) (lf 12751454270) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 69826975096895)) (node (node (lf 10805715087) (lf 927840489888661556) (lf 10805715087) (lf 10805715087)) (node (lf 8120639541) (lf 90169349013516) (lf 8120639541) (lf 8120639541)) (lf 827491) (lf 3162439)) (node (node (lf 10671579283) (lf 8486430111093989425198) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 7010510426915794632724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 892971) (lf 3506557)) (node (node (lf 125906229436579) (lf 1022420478901846028) (lf 125906229436579) (lf 125906229436579)) (node (lf 130855844044942) (lf 120957017227296) (lf 130855844044942) (lf 130855844044942)) (lf 2007267) (lf 136348368306220))) (node (node (node (lf 1384583) (lf 1117015861816655968) (lf 1384583) (lf 1384583)) (node (lf 16174686383) (lf 1022421580829409328) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930329) (lf 127558113624156) (lf 136904298930329) (lf 136904298930329)) (lf 3211529)) (node (node (lf 10403111059) (lf 117658348077140) (lf 10403111059) (lf 10403111059)) (node (lf 104466222563482) (lf 127552744914956) (lf 104466222563482) (lf 104466222563482)) (lf 9003074085041039229092) (lf 3277145)) (node (node (lf 2214764557) (lf 9150593965840568942644) (lf 2214764557) (lf 2214764557)) (node (lf 8486466154191170060422) (lf 107762072190996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 892973) (lf 10603560965)) (node (node (lf 1384489) (lf 15234875406) (lf 1384489) (lf 1384489)) (node (lf 16174948497) (lf 11006623780) (lf 16174948497) (lf 16174948497)) (lf 958549) (lf 1144009971790233646)))) (node (node (node (node (lf 1204357) (lf 963883579015348302) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 1022420479572934678) (lf 15637881001) (lf 15637881001)) (node (lf 51132995510293) (lf 846773493277622320) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791)) (node (node (lf 10403045515) (lf 1144046255204073477) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447603) (lf 124808529166416) (lf 103916265447603) (lf 103916265447603)) (lf 69825498701911) (lf 3490077)) (node (node (lf 711652314142883974) (lf 1117018062517633124) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 8560136005003482988558) (lf 17114325151) (lf 17114325151)) (lf 57731273498697) (lf 3260777)) (node (node (lf 105014032031887) (lf 1117024657037197396) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564335817) (lf 120956346138646) (lf 14564335817) (lf 14564335817)) (lf 16040911023) (lf 126454441230343))) (node (node (node (lf 303109) (lf 125353251864660) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 1044959918455324698) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215052822) (lf 104466221613116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1121531563521933528)) (node (node (lf 7600842271574581174406) (lf 136350046027820) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228325415) (lf 7231790286609372577804) (lf 4228325415) (lf 4228325415)) (lf 12986944728738600517664) (lf 3424565)) (node (node (lf 10805780631) (lf 1080987063388209196) (lf 10805780631) (lf 10805780631)) (node (lf 104465954111648) (lf 82473304375316) (lf 104465954111648) (lf 104465954111648)) (lf 132506789388457) (lf 3252619)) (node (node (lf 1008894837821472912) (lf 9372063005305799114848) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129757137633420) (lf 8117414157129253093408) (lf 129757137633420) (lf 129757137633420)) (lf 132506789224625) (lf 8926167084))) (node (node (node (lf 335879) (lf 1035945571099918422) (lf 335879) (lf 335879)) (node (lf 8781505959783715618958) (lf 1022418281489170468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526426882133) (lf 127556503011396) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884563509310)) (node (node (lf 11879456909) (lf 1026919681690992692) (lf 11879456909) (lf 11879456909)) (node (lf 12416622745) (lf 8117414146134136815628) (lf 12416622745) (lf 12416622745)) (lf 1892579) (lf 3342663)) (node (node (lf 1269907) (lf 9150593962542034059310) (lf 1269907) (lf 1269907)) (node (lf 1630279) (lf 96766955749396) (lf 1630279) (lf 1630279)) (lf 1941731) (lf 3408255)) (node (node (lf 8412526037914533249156) (lf 1022435872064864268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192783) (lf 6936723459416915230756) (lf 62128917192783) (lf 62128917192783)) (lf 2023635) (lf 95666437783598))) (node (node (node (lf 1384581) (lf 1035953267547095140) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 882806688678707256) (lf 1466419) (lf 1466419)) (lf 1117012018962432152) (lf 3326217)) (node (node (lf 14161240211) (lf 131951999451220) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 82472901722126) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3375457)) (node (node (lf 6241394701) (lf 9150611980239078457396) (lf 6241394701) (lf 6241394701)) (node (lf 5436416071) (lf 114359142055956) (lf 5436416071) (lf 5436416071)) (lf 1957999) (lf 95668115906606)) (node (node (lf 7046766631) (lf 1022407285298987028) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 96768163708966) (lf 1728595) (lf 1728595)) (lf 16712114405) (lf 98961684070407)))) (node (node (node (node (lf 1204359) (lf 1117005965339246597) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 124804636852246) (lf 1400995) (lf 1400995)) (node (lf 102762974726246480931749908) (lf 107763951239216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577781975)) (node (node (lf 3020038157) (lf 1144050653720461432) (lf 3020038157) (lf 3020038157)) (node (lf 101716973625493) (lf 1044959922616074328) (lf 101716973625493) (lf 101716973625493)) (lf 1843297) (lf 3309863)) (node (node (lf 963857191810515078) (lf 1144040759793533030) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819341473) (lf 104463134605326) (lf 12819341473) (lf 12819341473)) (lf 66528037642341) (lf 3457387)) (node (node (lf 855771900802187406) (lf 8486511197877514797142) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15906513093) (lf 6125057707475405668378) (lf 15906513093) (lf 15906513093)) (lf 1974385) (lf 131951999639664))) (node (node (node (lf 1351813) (lf 131948912214021) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 1022418281220735008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 114361826410556) (lf 119311441649815) (lf 119311441649815)) (lf 1121531562716496056)) (node (node (lf 5435957263) (lf 95668115505198) (lf 5435957263) (lf 5435957263)) (node (lf 3422871575) (lf 82472767504396) (lf 3422871575) (lf 3422871575)) (lf 123709890896033) (lf 3309881)) (node (node (lf 12416393365) (lf 1080989262411497516) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 6936696429023057936404) (lf 13356277955) (lf 13356277955)) (lf 136905372803241) (lf 3449251)) (node (node (lf 12013838499) (lf 9372026979807314968678) (lf 12013838499) (lf 12013838499)) (node (lf 44535523106831) (lf 8560172043696106668064) (lf 44535523106831) (lf 44535523106831)) (lf 1085498367919390896) (lf 123154362794028))) (node (node (node (lf 335877) (lf 1117010363385823237) (lf 335877) (lf 335877)) (node (lf 62125695672361) (lf 15235055652) (lf 62125695672361) (lf 62125695672361)) (node (lf 103972048106303450790821912) (lf 127556637229126) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 140204243271870)) (node (node (lf 14027202705) (lf 1144013272002838580) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 107761535320076) (lf 16711622809) (lf 16711622809)) (lf 57731139018789) (lf 3375445)) (node (node (lf 4093911067) (lf 9371981913024715604014) (lf 4093911067) (lf 4093911067)) (node (lf 98531217785703672605851654) (lf 101165002326036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859755) (lf 95666571689989)) (node (node (lf 6912598055) (lf 15234859020) (lf 6912598055) (lf 6912598055)) (node (lf 15101206735) (lf 6936804524210208047140) (lf 15101206735) (lf 15101206735)) (lf 1728691) (lf 1026916381612605486))) (node (node (node (lf 1646737) (lf 1117018060839911524) (lf 1646737) (lf 1646737)) (node (lf 12148170899) (lf 1022425979681292348) (lf 12148170899) (lf 12148170899)) (lf 1802450) (lf 3211535)) (node (node (lf 5704687637) (lf 1026938373388664918) (lf 5704687637) (lf 5704687637)) (node (lf 499757) (lf 87970459942926) (lf 499757) (lf 499757)) (lf 108203214782563297027211302) (lf 3375461)) (node (node (lf 6241624085) (lf 9372062981116543303732) (lf 6241624085) (lf 6241624085)) (node (lf 5973286981) (lf 5903651740395191353366) (lf 5973286981) (lf 5973286981)) (lf 7584210991) (lf 113260301500423)) (node (node (lf 3825606697) (lf 1022425976996937748) (lf 3825606697) (lf 3825606697)) (node (lf 14430134467) (lf 8560118003799113007142) (lf 14430134467) (lf 14430134467)) (lf 2023543) (lf 1008905281637974068))))))
set_option maxRecDepth 524288 in
private def p21333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a603c807700e601d40348d550a5e09bc2c8821d060e327c128440d89a21614308840c89ff12e437c8746881b077c27e42c38ba210ec31d406980d217e413d8b6c80d301a403b801903ca358c01f803b008213b427f8d690586103417d87d31022201418281df17b208ac568440d807a00fc3d787d10f621f1c18281df17b20a345a742c380d201dc00c81e5007600fc02082c30f26183420687d3100220142c48219060a133c0ef8c0917b22b4426f822709fa1a9c11f440d80d201dc00c81e5007a00ec01f840d0fba21dc18281df17b2300c5688b4f044e0a2c5f9832717f510362b781c904f217c4306806900ee00640f2803f0d7a0c14206828f056e2f6a206c4cf0d721aec39586c30e0a1d4439a84e50c96172c20687d68f2700f401d803f0fde2044442888f0392077c5ec8bd7168a2b343d4816302de2e7c5d7818906522e0c15c8bd4858700f401d803f0f5e1f443d887c10f8e1624182860d0be215ac0ef8bd915a22d3c161871182fa192a35ec03f17d113fe18484ff0ee20bec3bd44ff808213b4184879300ee006403481e51ac60c243b8877b03920c2401e803b007e1ddc3ca81df17ae2d14566831f02de2eba161c279099e1d343a5872b0e7e1c4435e84ff09fa0b0c1ab851109be0a2c5a84d6b8bda15ac3224d6389ae358a6b4c61516cd2e165ef8b8505762f5a351c72b0d45359e5f38b63051630b21dcc03b00820fac1dc4d6582c628921e8c58f07c60f426b1c52f0c2e35626b0c1dd04b608fa6afcacb02c62e726aec1c917cd356e2c783e30b7d354e297858b0b752db601e803f1aa5299e2ae85be83e307c45334b678b1a197a5a8c03d00822d445b384f916d92ffe2c683110cbd2ff601f804117aa2ffc26f8bfc9ab3162c2854d578c32119c31b4d558b2209bc2dd44ed89aa17dc29984ec9aa70b641564d518e561c12054c0430151353e2c084fa8ce31cdc33880669a6334c40334d4d8e061cfc3a54d4b8272021a69dc1a91a7611826a4cd391a6e18ea3a0c6eb0d171d043454d4788de021a69bc1431a6d1cbe3a4872f0b951a1e3a186869a8b038c0874d438276045a6a0c46f07e70fcc0434d3f8e7e1af269ec5f30e631cfc39885ca8d6b1d2435a46ed8e6e1bb233ec7410cf934ee37687370d3119e63a186789a73051469bc0db010d34d61cb86369a6334c43384d338dda34c639b86d89a5f0c9c2dd4d2d8096096234dc7370d35221e4428887010d34ae06980869a53051c0434d2784e609c40434d258b2209521a1c3fd06860daa691c5991a43199468fc5d708fd347630d85930cbd3406680865e8dd31cfc3744d1b81be021a68cc72b0e21345e2d2825b04a1345624385d70cc9344e66b85608df31d2437c4cc589a23312688c6090b02194a687c0d1016534362ed84849a170d6c27d4d0987c20f32639c395010d150e2a18c728ce719cc0334543843e08842a146bf8dea1afa683c3150cc5341628185469a0715cc2dc4d018bb20bb267fc57b0ca51c7e2c885be8aa71c7c2a94cfd8b1a197267dc403005d120624085df05e9199e333874699f3087418382f099ef08742b04cf582b22574679c22102b20bca678c07f010606da677c5870cb11bee2c686628cd319a437d4ced81de047a675c57b19d3183432944758ade1c74329447188e2020c23a4ce782aa1012672c61d089f0c2c3304449889e175c2244ce38b121834182865499c3190c3a98cdf8c12160432a4cdd89a213fa38ec7530c9119ae335871d0aa5336e28984fc99b31c3c3ac4cd789b2136c0174cd586120bd2669c60b0936194a668c5a50e4b1d1c3a48724999f31d43914ccd8af61952665cbbb16ca05bc56e4cc9815e08741898254998309742d3475399821d4a353c6a70e1f1cfc3874cc78432097411f4cc586b613fa65fc65b197e08fa661c3fd08a133063aa87448d531cac3544cbf8d521cac3ad46738e4219ca65ec33f06d90ac601f82050376075a153c2a70ba60ac265dc3fd090103ae07680eb0bc132e613d82ec996f17642ef844697870de41c18bc29957140c1c78caa996b135c2828560978f06ec0ea81d30bf60aaa5dfc1bb03a92ef65de8bc706ea2efa5dec37b07022ef2659c5950ac132ae0278caa9963013c1048086820703a40814caf81d204fc0814cad80fe01f40358cab83d200b41b74ca980a20e3c0434ca797a616845e54ca581ee00ec0824ca381d20a7c08140a38076028a64fc04f193d3286102804f037607a2123c2471939327e0f48019010d3276027820703d51b3e3a086ce993718541874c9987ce021a187c59b061e197a64bc2dd05be021a64ac399010d269e07381089117246c184888a928716741e9488b923626fc0aa89a71286222c3a9866b0e8a123c4c5495d8bbe121a445c88b11122574649c2f51923087c1108405880a121a647c365005d31fe26785f30ada31fa646c27b055d322e26a84ec99131a3c39b8680968f0be40e480ff168d321e16c82aa8def31d437b4c8586a200ba641c3fd08fd32062f8856f05f6191263fc1c909c9269e24b89a718fb055463dc3fd090d31e6188866298ef0cfc1c485f706a931d63aa8752931715bc17f864892bb1834140888b0cae194c18183050aee161c48d895d13160874057825904aa081c0f44c73890a177c1794543890a10162018405005d15062a080850a85) (ReplayFast.packedGroup 6 0xeb42b04e398502087c1794e37827a041271ac13904120b82719c3550aea15822d8c033018a19b22d5c5b10b561582358c6d70d29099633a86b104c938c62598c6a9c5f020423c4e2d80f611e22cdc0d907e90c662cd83190cc538ae2aa83b49c53051423c4c718b4231c2713c513069938960778bfa9c473804082847b0bf203aa668c56719a138861bd86709c3f0b5419745cb9a32172a70ec4e906a906fe0df81d69c3708140f24e19887e046a70bc42308e5385607481049c27187432f4e11812203340594cd199a2190a707c20f03a938362f7848b0c8d31ce0208c729c17152c32a4a99811e02a24cdc383153125fe2b785ef0c89259e4b3897f0bea266a4b3c5e90bd6259a704cb450895381e3048cdf19b21ca23aac3890ea938166458d790ea9380e020803b076538060a0810a9bff115407f8dfd87f2106a6fdc13702391a1e343868c9bf31adc1484df784f237d607f82909be707f43394df18bca191a6a0c2ff0bde35026f7c2ef05e217642ae865e9b4b25b44d681c9126d0c5618a8da49bdb03bc08c4deb8aba0bd26f4c0ff030d32fe2c48cbe9bcf165430f83690a1137960e485f309c5378e2fb84f49bc3180c3984ddf83920a3a6eec2e70bc1372e2338dca9b4f198433185d91b4d376e30f85e09b2316546c84dd98aea375e2fd8c8a9b8717c42b78dc29bab14442064dd38c2a19826e8c56f0c85373e18583010cc6157465c4dcd8be217bc4b24dbb860e36ea6e5c6191b8d35ee2f88d7a9b9309e42f88dc0886b115c21a4dc78bf20b6431d4dc5826a045a6e1c2fb0c95370626886110e6136fe13d82ee9b7b08841784dbb843a363a6dcc2fd0be2191a6dbc7030c5536d60ef8c0e990f17e46434db3827604726d8c0d5076536be10481ea9b5b01f404081b69b5714442774da98b9a174c32f8da78aba0bb26d2c59b043a34026d1c1df1805344e0ac815705d6344a6d0c27b0555367e09b81169b3b16742b04d3184f617821edcd3107b5366e3ab8d998cce190a6cbc56b0bda190a6cac0950145364e0a180869b230da41e44d8f860232e26c6c61b0b2619726a3c3071a8d362e36186d89b13190c2a586529b0f14446c2c4530c4d360e3a986449b030cfc1b54d7f841607926bec357079135ee17e864a8d830d2c36080669af315d41a98c8a9aef025c0584d758cce1cea6b9c3e5099535c6015836c9adf06d464b4d6d842e15126b4c5e70a2a18a26acc6b10ce9353e09f81069a8f08741764d4597a62f343128bb49a8719d435882669a8315bc3254d378d1619b2687c09717e5342e04b80b29a0f0f7c1e44ced8c2a1972136c26d04d6021a66dc4530c7d334e2cd86629993034c05b4cc781ba06da65ec49308fd32be10a8544995703bc08b4ca38bd2116c31342698cea1ac413444018892111c200811698ef15ac3254bc7841a074a5a8c2150a912b4630a87488eab0cfc1b747498b3219723a1c4570c4d1cfe0258b508e7b0fc46a04737807e2f1a399c60f1a151cb62688ad08587175c161472b808a3512394c4d11a9d1c861098d368e2f15fc6634715827e328a270c4cf09c113ee26884fa839b00dc0e641cb806e072a1a6c03906990d2e01c834a869f00e41a740a180660282087c045021d040601a8100814f010c05341e1808e07821afc04906bd0d86024836086bb01241ae44fd89a213f2370c7490dc11c063a487008cef1d5433b470b8eaa1c2a364c7210d911bf639087168d071c8434146db8e421b6a36ac7210da91b4e39b87148d8f1cdc363468f8e6e1a3a361c7370da51aee36186ba8d4b1b0c35246e78dfa1b9a34bc6fd0d2d154e39585528e371cac39447038e7e1cf235bc73f0d6d1b8e39f86e28d9b1cfc38146c18d821b3238cc6c10e351bc636086f08dbb1b0436e46d78d821b5a37ac6f50e311ac637a86b08d3f1bd434f46c58e861b122e5c7330b9519de39685ca80cf19dc03346758cea019a337c66f00cd19b63368066981315e42688cda89c7133c27144e5899e1392382c4d90e092fee0268d4297e7012c6874be989ae35625edc3e10d711a9e2b986a6877315cc1dc434380a20d0a5ecc59b1a0d2f5e06b80a297ab014465e4bbf8b3a33225d7c04d19d92e8e2c38cd2973f08145df4b83807a32ba5bfc20b1955040e01e810296db024c05141e5809e07920f3c04f03cd07a602781e883db013c0f6436f80a20dba1b6c05106d90dae028836a86e301441b841eb809e07aa0eac03f03a9071626d81c4868b13641a24109807a0422082c03d020902d602580b48a1f135c28749a7807a269a08cc04d0231046e026811a823f013408f411d809a047205bc04b016d02c602580b08167012c0594107807a041a08bc04d022d042e01e810a89df135427744f389aa13ca286c4d70a19142e26b850a8a13135c28441d3807e074a0edc03f03b5075e01f81d683b300fc0ec435580820d52278c4d509e113d626a84f489db15c42764229808231da112c229044a2b3a5a8c0b101321582597c1df0a36304255ecabd165e058c5bf4b4587fe10040174ad18b0213f2566c5cf0baa18da129c04b009e094a3cac56d039208ba3c9cb1f0472303a3a3cba102ba2b4a39acb5f02b62e8a320c6190896174431d463f8c7e17343204705871a0e4c1a246f988da351a35ec13b027218ea35cc58f079d1a9e2c783e10b7d)) (q (ReplayFast.packedGroup 6 0x2e4339480d8cfa029a150c4d509b60a82401c8031356147c4d848038a2a146c4d647f78246043a3f5c0c704d11dae5548aa10c4a29ea3b1c4d709b607a2364c4d509b608440eb468995161054550463194861054524450789aa13641aa450595422a6c2598a50820300f4080426582420992275c13f0215139e26a84d700e201bc2a2434f869e27640b78a04869f05cc0bb89c28563356413142a58baa173c1cc8d3482a7126c472414f82a6053c66b42a1841e075a104ca91153a10bc50f410181d2024c66b4059873216dc02bc0df07e901562bd86010ca9000e022800315ed014e1c184a7077a0d746c583d8800f04ec70c400380a601245918057087e2c9c1a782a515e6000c5908229067e0d8c2fd84e704122cb2001c2a515e60d3c0248b2300ae10fc5938b2b0846014c0238b09082a1d8c00187f7000e0a8426e82b11606137c1458b2d162a18c471a4007809a12a42538aff164a04dc06e80871962081458a828b1605000e20a80070006015402c828502021a24364834a854b0d3c0248b2300ae10fc5938053008e2c244d382a5054617e42fd8b03162a0d8c59084eb165a082c68244eb8c4a137c4404363867e0d521a7c0491646015c21f8b271656108c0298047161202141b1838f07160e2465081e9165a2c945908b030052129c26f82a1082a2bcc4d38e370bf6132c43442a1800e015402c845d069e070e36486ee80af014c0238b0900922c8c5bf8b2d00ae2c9c1508083010a0e2408e811b164200a407780e703d22be457981c3082a211c4168459106606c40ad8afe8543015c59380491646011c5848b7f165a0a8408d8137026a04e45798b150c7e18944238861082a104c22a8b21165221c41ce84ca8543014c0248b23005600a4073836f15e6070c10485fb06aa2c8420a88471072189426f8b1505422c0a104c053008e2c2471a8b150c4a211c406841505162c8458184eb06a9070e0248b23008e2c2428285cd0bf208a42fb8ea716422c0c20a84df1071015e0248b23008e2c245bf8b2d00a604ec1c6811b08ee039c2fc82290c6617dc5798b21162a0ac4581828b09be200a029c0471612012459189ef00a604ec21f838d023600ac722850706dd014e0238b0900ae0824105863f162a2c9c5968625040e27bc0248b2300a62bfc4298b1f026e070c2228e451656198408b88a103620c1443887eb09322efc41141c3808e2c2402b8209041618fc58a8b27165a1894423805315fe04dc08e886103621154427405793de012459180471612014c57f81370ed62c5402b811b0052391428381e880af011c584813700922c8c4f7844500ae39140e1811703d206247568af91c6a0ca414c8b1902ca2bca429c1370322047408b80f100ad1dae0298aff026e011c5848049164627bc3b58853088a39140d6811690a7046c65685071c891dae0298aff026e011c5848049164627bc3b581e90052070c02b811a8ed72c9c0238b0900922c8c02689ef0a06141c7568b2d1c8a189408d876b06c6021a02bc443088a1782029c1a5008e2c240248b2313de015c22184450bc239140e1805303d207b404082070412045c186833680a7012459189ef088a110c2f08423164e3aac0238b090a063ab459680530c4a2c5471a829705322c640b88af280a7014c02a80591a75015e593804716120124591885309ee140c2838ead00ae2cb2079c6990351015e4f78e451d56011c58480491646014c02a805900ae03cc58a8625108e046c041813515e606a420a869916421b4c19f852709ba0d52079c1391c6a046c13f80f30bc1214e593804716120124591875516423acc6508b7f160613cc59684df1072214c22b88809d672dfc75981390c7d3ace08d8b7f005218fc758c20903d1213e593804716120124591884f1066115c4388ead0eaa2c8420a8af31d5f039c09a811a9d5b140c28386369d5712a45954ea98376074a4a5c5f10bda252a753c1d7056208442854ea58502087c1764d7f8a1e35fc2844ea389ea08446454ea1822e31f408d4e9f82b236f2729c5e71ca5305e06e80df06692b6656c8be5044e305a6d8c0dd1b613a762b983ef01aa0ed237bc45b0c021bdc25b4e9b819e35da74cc5b50b5e158274bc8bd0932230a0d1c04d0096068a74ac3091d2705544ae8c9299f7087c67d847e9d2332441794e8f8926120a649c15519253a3618586fa9d171704196863e9d13325c043853f0c7d3a1e306865483b7083c0ed4e858b1614bc2dc4e839b06194a2e1cd270b83170c2aa85c09d0315cc73fc3eb0b711cce26887329cfb190c6ba86268c2709e430986769cf718743304e798052079273bc35707aa0f2273ac70b0e8939ce3a6871b0b4539c61858dd29cdf0da430f84469cdb147c3134e6b82aa0bba734c14b18f5399e35b87030e620a44205862a9ccb187c28441af835e35ca731c21103b5398613c86769cbf144412d85a49cbb0f7c1d74e5b8bae32f272cc5d90551395613d8e549caf055c72acc8d055204fc0824e538a3e1382380c7010e75394663a86548def1bdc3294e4f999e194a726c3fd0bc1392e2458e498bde190a723c88b1361382606e84c1036d18b6317862d0bc10446014802502223822659c36f19660daa722c0f301e21782721c091019a028a342c6d70d09390610d81e30b2e094271fc0e3020138f62aa83b29c77) (q (ReplayFast.packedGroup 6 0x1cc20f1c1e31cbd3db626f834c89030874240438987120f227b5c5f71d453da61c286709ecf03fc4084f658b3a0f3a7b1c9410a2625127b0c6170a113d7e2ba8ef8901b189c204880c8a1f013c028850e9ebb181c13c8bb69eb717ec698471783be1c5a7acc14b030513f62bc851b0c0613f27abc57519153d5601a8039083d3d4e28d86030c513d462ba84f09e8f13447a34f4f8ada1382102c205054d00b601683511d451d0e2f487429e5f17a47974f4d8db22c527a5c3df1e9316741e447438c0a1d0a7a3c60f0e613d162c9861b0a15399e22b841a976f17a473344358c0a10d25b0c3df07692b5e5b08ad702de2eda7a1c17b02fa2eda7a0c13f1c293cfe1ef83ce9e7b32444ae82f289df17ec2774f3b88ee131268ac2f50aba34521d5c3ab0ac13ce607f8b609e6f15541d74f3587260d52799c57f0b49321629686170a1513be2ba8c8b190a13ba798c0670dba0f6275fc5f70a5a3afa797c60508ae18aa38cc7190a4d3cb60288367005d3cae06c8b6c9e530f541d847238e161c8a793c51b13713c9607f897c9e47177c173848497e709445f982589e4332dc5fd84509e3f15242774f1d9d4602141ca81d309dd3c6e6488f1992ba0bd2642c1cf19093a8e27a8ea303a53c5e2b9858f17b60f2472183630765396610e831305e9383e13d8e5901d2323470782aa9cb309ec72a81d50102083c08282aa9ac3162c2de8d6117d104e62e68e58823304e408c4e5f8b2e094472f850a9d2305547484f1581ce0462689c5731a25138e2b585ed09c53c4e201847e99330fb464c465f8c2a197a788c5f30a3e3bea787c3fd19793c362aa85cd0cbd1c062b685f30a3e3bec3808de48f2b0bec10c825d19021e54785c6a50ea1360e6c1865487e70fc41f94f058a26103277dc2cf0c0e18a26cdc5671b3538ce2b38f0483870dfc0e14389871238ca14cc13f053133ee1108cfa9de701ec70a4ec787063bca02cc38b00b138163008ec6822301d40884dc581ce371239bc5751c09081610287369dcb15ec7434ead86f23bea552c0bf154908ce06182329c1304f47044d698c0635a2729c38f1dc92dfe0a28b7e9a83082c756480d8aca394a399c5830e651cb62488d408e5708340ea47298c121cb238ac1210e551aae304872884cf00f438a40cd817a099c40686aa812303340484f09827a3852001c04300050d8e1c4836290c303344304f078726141a6c0c3891b012f561c48bd4973f00fc5cf4d9b9b363a1a771c27f1dc53c166c18e869e07185467e4f018a6a35e2680c30b1a013bfe1cd847a9dfb175c2424d29842634a2058c13f016128161cb84768163281458f4091812238442ce80b09df710a41de835c9baf074c6eb81d49df317dc2774ef788ce112277ac59d07993bce25383c107b13bc675981049ddf035c5b64eed81a235da5a8c55d07a5016602c836916a13bae01183549d73050475c81049dd318642284a1f842a287a773c0df042a16dc13a4ee58a020f141b64b518b6e2d42771c27d005d3b8601681d49c3706ec70d4edf8b1e3b762b985609db710141a5c157005d070e0e1834a96cf18745b34ed98ae62f6c39fc24501a21cfa392c7250b4d3b5e2e885d70c750b0e22486190586111a76ac4d909ae176c2ea84471c5b0e2c1b640f3817603ca12bc07f1c59093e12b855d049d19ae26885790cd53b4e41a8ed1891e3b3e24888f09d9b09ec1808c868453335c114833f0bc20a040174ecb8e9a35442724d0b819e342a692c26f1a493b0e06a8b6c906b123c244849103623b0c23f883510623b262ef8c929d8f17947414ec58bae174431b4ec3831a120a656c37d06760ef46564ec187961d542ca83ce9c670cfc7194ebf8aea13ba70cc0130399128e19d8e18893b128c24e4ebd870219ca75dc03906fa19ca75cc01f002e05041cb80869d6f0e340434aa5811e2a9275ac4bd028a11ea759c0250145070e0e1845c9d5b140c0f44eab872a0d52754c38f06dd38d60a38635073611da710c39308e5387630e8a5c9c330ddc1ae4ded842e021a6acc1891bd934ee04480b9015134d629985710b7534167228118996303bc08d4cad88660d7264ac21119511eb63d687a9010d2e0e2cc866296ff0e5c2608478965303a452c4b2780923882590c015003a021a58fc0eb02092c561bb83bd07b10a8e03d807f08f50a660838299054617821f2c3e50df12c0e14e8b8295f302542b04af7872a3872579c2051d512a961df80a8953b00ec06a80868da30dd419d835d06961b143684a5d8b321992125c5e50c890916122824b0ac108ce11380a0845b08b42a7823294b305040824a4387ea15cc1db4a1f81be3252502c2a309d5273e4e7817502be271a4fdca9f09522a924bbc09719ad25d651884b3145d25ce1438a5714e60a344fc488192e625dc28d897483e322040f88a5c93ef033404880b0939f28ac0ae89ce93b329cc0ba89cc9303050423d48a1826a039c0824287914227ec14389f691430a241458a58910307f40fb8a5290e321c40b8815f13e521c64fd815b1455214e06080c913a920e641c89cf02de27ea41cc17110a518c62ea85db088e156c1e489f5148e2914524863110722932434c29f0541218604880b490a705d44e1484f940612cc50048478d22043a41cc3bd08522602419c10f0e821172029c42900a520b607481089047) (ReplayFast.packedGroup 6 0x4460368110929315c452143b98c162522197c3b9065d384e26a8f5a9c1718247c54de58ae63dca2b6c56d1bc908a602882289c0715cc2dd4df78a2a26ea68fcd1f0cb9376e2e68cfc9bab0fac1da4da387d616fa6ccc20d067135ee2498aa29a430fdc65e4d038a5613c24b5c59512d533be35d84ee998315e42d14c4b9aea328a5a3c61d15f30c4433049558c3e25524b5c96b1f652b761eb8cc094c715ec2d14a438b16380a39cc73b0e72199c63a8e0a9067049c41949b18bd63bea4d6c5e71cd926961fb84869343126425a499f893233ba4b8cadd02f62d924b5c3691f5d1c7e1f5871e92d32be4051495586d211424a9c58f1a0525262c3849b0cb524ee03e807b05c11efe04087be8e3f15cc38f493382d22b2a494c3eb0b81172e26885cb081921ae2bd858711d1203645e8de7118d0d462ba8351005d1ffe2e88cbc86a30d441d746658e0617a426787fe813b199404e830b06122442277c5e909dd1ffe40687308fb7135c6ed472f8b2e3992332c09d0612181c3328fb70eae199c2f484911ba222ba332c09d060e0c2446145518ea6365a2a6c58f1db102b6397854d0aa202b432145938af638ca286c6b7051d0cbe2b9804100763dcc52142678bd2399a04ec267013a3474746830105ee17a4286874d0e962f6468c85930d6e17a4197459392d625b47d189488a1b12447c7432f859e37da18ac5670c85099e04e8def062a14343ed815504ce02742f484911f1e1d343a586a90e06347433282cf129224a44b6896b065e1c5a286c1550fb621ac74f82671f4a3a9404e86231906384c244855d0b260bb42e9893303b2143430385e91f1e1d2c38187ff059e23523ffcf53135618a218ac315013919967978f1f1341099e04e8cb90aba384c3ed827b05de36ec75285e91a3a348433284890b9a143c70781d104ce368416487ff0ace366478f47ff9d4a36ec0f6809d19721574709827b05de05543ed893712aa26c417f872d065e368a3edce8d01390cbe3a5899f1f42242a133c0e91e12099c082832f0f7f01ec13a450f84f6395a286c96d126e2d1c4d644ef859e09e417e8df484a70d941a2409d813a13bc4b8850d0bd215d449d8155090e17441fb85df0bae3dc417a8ec90aba013c28787bf0ffe1f6c1298e61060a298a49dc09d09de25a44b8486b8506055c177425390d6077c3ed409d8a1a094c10e84ef12e2135431185750ac23e0c2cb893b05ee254c0aa8f850ba60a0c1408f231d4624cc1d4809c92a7181c2f489531c66360c2b7893692a717a448688d5121612447d88db89277135410e85750ac2165c7528e9f19f2351c0ab85d3126715d47b88f1d005a01bc01744ef860232e42ac8dbb0a1a254c277893312760bfc4d249338c4611c4180827b05de05546dd85e91bf2312c22b8fac8e0337546bd450d8a1a25c438089329bf30c14461470184a61c040aa895d1f0924d60a181b684a709bc1294701921a2424457870111a91436180827b05de05544888dbb126513be180827b05de05544888dbb060217ec13d82ef02ae395470d81551972157474f86070bd215c42fd8f71126a14ac286805109dd25a630385e9092225a24b8c5e912e2124416782791b7203fc17e8dd59bf21d2a4b4c8c31f6e1d5c3338f8e92a731f448883010bf609ec177815709aa376c63e8e9f0c0e17a449ac5fb1ee212444618fb70eb61d5c68c86671ba21efc49a8dd509dd24ce49984910c0e254a499c3011d4a09ec1778e0f0ba20554303893308fd094e2b9821d0b22094c1288cf709b6135c2ee81e905ea01dc7bd495392a63edc3ab86671b72365c4b4495392a625247dc84cf059e0bf47ae49338912230c7db87570cce365c39689329f73365c4a94fb7860a39426edc3fd1bb53ed628d86070e1e1c0c27e82b70c513ece1fe8e6f18f5267e3a587030e9a34644cf89a109fa0adc78f4fb18e9a1d2c68c87031f61340e1f08d02823f391408f4fb19ea60adc27e41e38436078a7d7c61f07fa1144223850902263bfa7d6c9a11f5712446cd4fa9829632ea6cccd990e753e9e17d8d82880f101c3984d9b8af6366a406c5e90a3e20327d2c82d02120a0c1774e6f8c3e0da47378e2508a13e8e0ef84fc8e5f1cbc39887570e96382a7d0c7031e8e0acc7974e61990239843a24f9f8a3613ea7cec60119fd3c5e1f08f169f37135c2a08aa89f330b2419b4f978dc21c3238fc26f0e3d3e562b88c8a9f2703e47c8c74b0dc6106a705ce0b0c85067e430819e9f1f190c323856f05fa24a27c6c5150e51361e6f38d871cdd3e2e2c08cdc9e730bf479c49ab8a3e26aa78fc5e91e5e3d4c4cf4f1d83a63c7478f4f8982aa32ea7bcc03f007a0aba4d2c62308e23de44d24f15826a3c527aecf5d0e953e1e5bc8c69082a31527c2c1551cb13e0e2bb857b0b02158426b8e469ca3162432a415382a623f2056ce510e890276056809c833b06840ce8097016933de2c88cf69f03310461d841516c53dfe04480b901413df61c784489db33b643534f7b82b2055c66b4f7988ae31027bbcbcf16f205bc5754d15976e1d2a18bc31702aa34527bac2e90ac1380e29585bc948701e4020803b00e6290c7014f7387c20eca730c6071cc13dc6020803f09e9399e1fc8e66886b0fe421a4de189260ed23a8c4d11bc11aee35d87509edf05547474f478bde0fe47a3442b8856)))) (q (q (ReplayFast.packedGroup 6 0x338c4db8cfd1a3a26d438b89b28fff263c10e8f188e93081472a47438392296a2c1c58319891ce613d8f728cab243c181887310de3a4a2fcc5f501fe0a522a5c58d1a0110d6184890e855b024c01741cb840a00fc01e82ac800b07e413186af0d3619c400281ca87db0bac64842059b5210d41028f9b11f502562b985bf076602545eb423f892624fc1db83ed16d90816102823e8a1315cc1f5893e84d30c041848332840b15ac10282690c0e1ffc04e8c4b1c95081611f82690a2a10d410285d1090e055448f42058b9a144410285090b16152a102c2050a9709a411f851f086a174c7b98922840b14442a585cd0a222fa42b98cb50382081421a85d1090e026c2fc8c7d0f5117e61b380511db5081621a85f911f610d410289068bf314442e68be90ae617e465a45fb979a05d457445f987c20fa41b5802700a2006c0e08ce68b7b062c685420584d2181422b8435047e174c2de87431e5e26b428882c91ee6248c18083f904d2115c11f85e30ba617346048be9013a08142458f93132d16f64d4873a849735d412543698b2a0da44aa819307a510d67cd84348aa3330467044358b7a0c146dd84350aa217e413485d1197a027474b84970e9223022dec4350ba211fc24485bd197a09a42fc809d09321544300823f0bc615ac72587390e8a361c63a86550b12228a2dec5f9086a09a4300823f0bf6178c2e885bd197a027422d84990916238c39c89ad1e2e240a2dec5f9086a09a42e88d848aa317e421a8269047e17442a888490c02362c28a8cdf0eb21c0c65185bc9b1724046c2c4970b7915462a88849860a21242fc8269047e174466089970b7933063a6874b1a321c0c7c682b71ad115462fc823f198236ec46384910aa13306134823f0a2a18042f185d10b9a33026b0c3051b3515462a88ce299d30c146c145f999d208fc2e98f730bf21d146dd8c7519c622fa674c5d31ee61ffc4784cc19c0e337c1ab8759088e1c0c6c241a7834e060a2deccbd013910d67cd84348a9715cc2e785cd0b162fa476e82430b79116e22d809c886b09a421a8f830a9530262c58e809353199c49e48a39b7622f2424cdbb118d20361b283c88a9722ac6dd8269047e15ac45f858905fe381221ac2690c02178c4248d110ca6195c671854b0b0e10d46dd88be886b116c725874b0dd21c0c651862b0a220ae421a8dbb101a2302424c23f0eae199c2fcc48f1b2d09a64248269047e123c6cb874518ea17e47cd8dbb19c6232a134c2691145265e2b58e4a92a311546fe493f89260eba424c5f9109209a43ff89b6909336ec2fc88490ffe222e671895690931d5c333823f1b2e35ac24882f70bf2174c6da88f884d3376c13485f91116265c2bd893f0c1a17e411f856b108a21242f186551b061d5c17b86671b2e12242a1815511f124fe13485f911160c146dd8950911717e42e8893f090e222c0aa88ea911717442438cbd0bf2222c4c7c155121d25ae2518d8b1629222e134896b0af608fc44585d108fe12246cb874d0e36346465e856b0bf2178c24b898f120a1d2448e85130c1233846048cd10b461aac11b83d506ae3d24465498f8ba20554243496b9116174465e82690bf226d424b892118fa26a24a0c513123924fe44582690bf2174424c849b127e32f44d1493f84d2222c24c85d10bf232f463e890e911708fc49e8269111615ec77d488b8ffe222a49ec4911b2d222e11f85f90ad609a44da8e4b0e8a31d4445898f0b0e33a2445c5f9136a09a4326823f0ad6392c3a28c751a22222c3a484711352115463547498bf225aa134c93d114609a42fc85cd0e9223aa49ec8a304d217e449085f90ba232f4487823f0ad623e42458d970e9a1c6c1eb857d0b4e173418788cb04ba22da451c2690bf224923efc513198109a618485f904d2228c44f8e9284d3173457c423f8bf608fc2fc85d3060236d448b423f847e17ec2e983011b6a23ca120c5911db908fe6dd87df12821ffc04e85890c023ebc32a87570cce392c2b385630a9e383424585e31ba21d7433487590dc61d6c354845b0e7218ac651893d0bc6122c73582030a2217ec2e6893f1ac22fa41ea81dd097208fc120812f018e010c134838102e210827d7c3051281361e2f185d11b0d3eb62b38fa58922190a4a0c93d1b1a25027d0c5671c9525064a08f9b8ba63dca7c7c5b30ac13a4602480471c1539ae01a8039084136d61848e6a927b36d474885890c0224f418186550eae199c396893d061217ec4584db5927a0c246e789418bf6246249ec3011b9e3a4411a85fb1d4a24f40f68db51282077c17f8c069b6b3a4411a83011d4a07b46da893d8602373c74885fb13720c1449e82ff186d36d61828db49f170c041774da986160c046d44f838ffe0272748cdbb0fbf17ec3ef87dd0ba60c0474888c49ceb180c2b3851b1cf913f62b384fd1cea190a7b9c309060239aa7b6c3c91ebb0e341b74ded873237b27adc59918f13d0e24b860b19fd3c8e1888dd29e3f18043294f1d83920a5277dc74518ea33a2764c39707953b1e3a28c7519c5090e10381c10486079274fc089014d391608e81170c323912736cc2516ae105460f4e679b860bec0e4850d8a1a1d2a732c21d1b39138e2718d4d1b2d368e2b98da29cc314444d84e5789aa3e6a719c3811ed91ae60b78f42805b15d401643e387c61ae2521c0bf1d8d) (q (ReplayFast.packedGroup 6 0x644520810710e11fc644881010bba351c17e894c8e87135c080895f0bba351a080c4d709b608d40f68a690202135426b84db03be26e43a183090fe20b94180831f12f607644a281c914aa28ec513823902ba278c72189ca8fe308d4150855f0bba0ce41798e9b0fe229b411c89e48fe3135c4ec4101846a0a842ea855f0bba135c2e789bd0fe2077c3a18309063a0c941798101057626fc4e0863b1c4a285c4ecc2ff128904065398a3f02e2276408089f8937f135c2ee855f05e60a842e782bb059e25ec6d08dc50202285c5078175138926f626b84db12c11d0e26b84d51372157c26d8d8f12f625140ec874292c307b453442a199ce2aa47098ce70ab613542ab84d7137a258454f85bb152a26fc16c81df054226ec529496192c22a7e2ee8d2f153d25864de85571c26339c2ad85bb1ca225824dece130b3e26f47288e54937b26f416c8d751a5e157c2ee8dc11a16396c17d8a6c9a5f339c5548e131bee0c6c1938ce71a5e39545348d871511396e12e8d0a9cab135426b895f12c2144c4ad49c19382077c4b14df78ab6157c6fb4e518ab6157c2ee8d471bef0c1c1938250953f157c6e04a3d947a291254ac9bd09aa135c4378df7137d266e4cd8387070a2a524cdc99b153d28f651e84f9149d37f66fe8aa89c7315ac2f68ecb1b2d384e26b84db1d6126562478491132937f653484f91525376e0a78e589123157c2ee84d509b6173c6ed47f19122077c3f84ddb9c1e0bca6c5c29d09d533ee5548a8b09be297a4ddc9bb19f625f2673cd8b060e339a6c5c55b19ce157c26b84db042e07a412885dd064e0bb26c3c23714e1339e6c582d90d92339c6c582d90d92135c26d821703d213545348a5f03be376c4ad4ce789aa135c4dc897b19ce25126a4c2170baa135426b85cf1ada35246c34ddb929a37360e489269b17135c26a8541042e32546c5855b0abe17742ab85bf1b830c841764b219642028a6b2cd6513e705bc0ae89f29b6b085c64a4da9842a17fa6c5c55b0aae0c9c2df4d2f8ab6155c6974d878ab6155c2df46898d122832125c24b0c5135966b289f49b0b29ac52b8227139927f652d8a75051627f26bfc5d50b9e18ea6bac4d509ae25e4289897a9a6f297c538822713bd34ae26a84d700fe01f42a249bd89ae26f2685c4d509ae3d8a4dec9bd0a3e144c4e049bd89aa135c79389bc9a1316845384d0189aa136c3954cfb8392251a673c1c914bd335e31d839b195d25de0778976998b0e6c2a24cc1854632d61cb83f499473c944cc4c95873217fa648c5590aba16ea5f4cbe9168605dc55d4be982e62fa2647c39707e611ea625c3971a552fbe5f78c29044e2bb2604cd1119b2382a601c09d08612fa60be8aca97c72f3c63484b318c52ec607f81c916912d862aa83ce9657277c506816f14a12b3e01e803b007e2d24567816f176126de1c08d36896312c42578c60936b116c31549b38a7a14fc04349af979e05bc0ae8b791c2a2eaa4d6c5cd0ba2206a4d4cb25078631624d1c5e51ce9263e6328c5d077e2caa490c58f00a2012c684490f8b0e3c7a297c52f1ec121b617e84348d770bf46dc86bb0529207601f8c9486d70e34003843f00560daa40dc04d00a211422cac81d103600ba056c0ad121e21b4787859490bb09e41678bb68b2b0ff4491890d093223a463d85951cde246a2cac9230c121e7c486849911d231ec0ac879d02ae335c641848907fa165442e886f0bca248446d898f132f1d5c3338dd11169263e6718dbb1191248643784d105fa36e413c82cf0e962edc47b485d87fa1864490874b0e8a1adc63a8ce3119236ec46d85f105fa09e42f085f711ee22d448a80ff1e3916561408c8f113502b6487886d124602b41c4c903092e2432056c86d121e248c42e879d0f3e02b40ab815919ae124c7898cfb07be16541d88e2b071116561ef8e4316da3cfc1e5807f0b2a0dba42ec903093623a2056c923015a0814180827b1ef20bcc79e855d009601441e9885c815b240c6e6860d0f3e1e7447b88db1e360fe42488279060602b244dc5d91e4121b6487886d0612226a436c1550612068c749886d18fa216a436c15503463a4c24b8f6f10d9217642e849b103925be1ef895796c2390c1e5490f86160c5c487495581fa19c2490cd971b72245470988da921f39ec4878921121a24e672d866092431254481490f970623a218bc15512ba0c5a44dc923113622647494895885210bc5cc489380a23ada445c305119521ce13d8f8a90df22544498e951241212607f8b7a8fd707fc3f547ff832a38921b4c3fd06d23eca38bc431092624840aa84828d5316641e94655893223aa2c1c60f0b0517fe26b84d50a8d10d62b386448863263c163843104f610d41774431886210d44b7898f058e33e44ab89b303be38e40f6865512720be4601458584220752218c435086226bc4c782c71c72195449c82ef05e2176413d855d1d4e25bc0e482f917c510c64c782c719f221cc437843505de09ec71c82ef05e2174c2ec82830ab215741108ea31afe0cfc01742c7860225bc49c8c810e8a31d4163830b060e222c4db42c7860225bc49c8c810e8a31d43a58d3f0e9a34642f8898f0caa1aa42ec85ff05ea08744ab8e51136e187430d89a3136609e40ef858519ba370421882c68d530c044b7893919021d1463a874d0ffe255c35486551272) (ReplayFast.packedGroup 6 0x136c0ea8a54814b02940f781e909aa136c0ea8e1303e102960f48a8b0596029415084b3075204fc49589d689670a8454582cb14060ea43f889d685430a842838a8b05960e7405284b307521fc44ea4507814a0a8425981e915160b2c1ce884f075204fc401815d13a90a861658a8b073a266c0f4862505420294283863d13be057432589ff1e8228b2325c39d0c9604fc70a8a388c9728041de8a068c7b0ea4545450785962a2c3f883a913bd0a8615080a502620b24545839d0a0e020c1d488530c7a019c36e83d913aa05740b788028c7b00d401b80330d92270a150ce130541189638b8a8a83d32a2c16581e90c4a0ea44ee462595160b2c0f485d50b9e18f4052839d0752275c4ea89cd0c4a12cc44841e98c960294545816f02ba28240f48a368c970294545864b02de05744fc81e91451192e32580a50baa173c31e8a8b05961fc44938a030a0e020c495ce1502ba28c2493c6251123124c218480394023854517464b814a2a2c165839d0c96213c3f8c16f0149192e0528a8b05960e7428380831c2a05744ba42cb95160b2c325474387de34aa364c9cb10d22732325c557076a2a2c2ed8507090a01fc5b645178a2e05840af8a808a2f28cc0bc8a2a883f0e0c1ec8d3308b90a86024804714c902960528a8b083e145c78385d50ab6176c26a8363088e0f245498a9b15422a9c1de82a08a2f27bc72185168a33342455445178aae0ed2092c1250861107e1658a8a849b37f442b424789aa135c2db8cae82670fe420f40a59516176c12385190a2e289402180a50baa156c26a84d90b9e27240198d6502d602e40b48f0714962904524839d0e2e362c5e18a47079a29147558a3f0c7a0efc52781330c4a093228cc2471516135426c85191a1a3c1c1ce87170d921d0c755864b0fe22a140b489de8fe317542e78d8b065618ec3b9c76b10de1d8e5548d0915351d0e54580a51a1a1c5c3648763073a156c1e6874315160e7478387f102c6275c4ea877313b51fc6545839d1e0e28045038a030ee70efc15047638e2e3c1c2ea85db088d1d0e4e9816313fd1c5e26a83628d932a2c686839d145e029451683bf0d910a8621484a705411b265168a8b073a156c1e68a2f1e0e28c42ea85db0d92111c51a842905411b262538a348c97156c2ab85b88a332a2c12385db0a2f0ea424244f999121c52270c5db090d091e12385db08fe0294545855b09ae0e741e78bd509c206460c88a97077e2a42270ca8b1e0e135c5ea85db0baa111c1ed8209073a0a8454d8aa7094e2a82150ca8b073a3c1c24482a08413138410442a185420bfc49744e189c210a42168a1a89c32a3c2198a1c87b704dc6ac42a18ab613542ab84d7130a261c2b585ed0c961d346a884e10a22144c28a85b9159a1c5a123c247014a2a2c2ea855b0bb6135c52689f505420f3c5238bd5078229147838a490a0a111c21484cb13050c4e02680ef01990a861ce8a4b07420a82165c3910a0d0ab64fa8a4b054305f44e44265828a06da12cc0d5036d093626a84d7131a2624289851907b5091e54581e981d2141c041810483af06240db419187820f0c546418d8baa176c0268051089904d61cb8980824b135426b8802823b117422d84608203156c2af84d709b61d8c6d6818d031609540f640cd89b6136401d82ac812f09641268254800b13545cf804f0ab6157c2ee84d709b607a4709824d00ee025c066830705ea29d412a8a5b026a29bc7218977006e274450c822701860494495892d0a2e0012066c24d1c2613545cf804f0ab6157c2ee830705ea064412a409789ae136c0f481ef00ee09340668e1309aa2e7c027855b0abe17741818255023a295c5358a79006e0bd40eb8e43020225dc04b89cd11621dcc4598a1513f2030c28b851304c904762ad855f049a0c0c12a84d709b607a403b84d5173e013c2ee82b905ea075c7218977012e284450989c513e2089c14588a6811f0a8453d808f056e135c26d8961011e0c0c150811d1552156c2af84d509ae0334128826f050e1502080c55b0abe091c12a408f811e040418e8a88850f175426a84d70b9e335c31c424d89ae136c10381e883af075c027855b0abe0c4c69681d6848f390c6c241d78bba376a080c10103ae0c1c08041d7823a04d20c8c9fd012f00f426d84d9012e03a401741358ab6157c12880cd150d047615085d50aae173c2888d550c722a52080c101011e0474180894c823b040449384d512b617b408e8959091e37443a68d510ab6155c2b685110b76395208ec19109ae136c0f681010542175426a85cf03ae253409a8a5714b6294c16783090576258c31d8a110276119c08e41d78602023a0c8c4d5011e136c18081d8826b37344ad40cd89ae136c10581e8811f04043a187f114fa0a842ed85dd0b9e033450b808f055637140ca8486811f023c4a6830d11bd033604782a114e6177426a84d709b6173c02282bb024a29840f481ed049a091c65081ef0416279453682a9150602f440789791aea145c6a1408f854229cc26b84db050a0b2c09a8a6103d207b412682471942020410589e514da25cc541808f020628aa047c4d5011e0334289830d123104d61508a73050a135426d82bb142e13e40c88081026a075c14344f9850a0a8453984d509ae136c26c80e701de0a1c36481d71506021427c8a7f18f60dba0c8c117032a))) (q (ReplayFast.packedGroup 6 0x1d401e803b0082124c1d88f8715d613044d740059b76072c2f787a900160c543a28c75000a19343068cff01fe1ff43bd8c7d0ff5002e00281cb032636ec427840a800b064c002800b109e1f2a005c00508ae08740e584910bde1ea4039803b008201e42cf857b0ace0c54005874d0e36004c1db83b309260f541fa85a31b3a137c0524013839617bc0028491062a1d2c3718457001600f402080130a22137c2898b6b02661f1c24983a30f76379c3de8b6907ae1eca009c555039617bc3d4800509220c543a586e30e9a1c6c68c800b0ace15ec2cf8dbb060e08742048cd114c6124c1d1825b0f7a09444a883d703ba1eec3d987291b2224b2005c2770ace1ea422b81cb0bde064c3118235007a00ec18a874d0e961d1468c871b0dc62aec63a857b006216942d3838503fa031400580a10cf61a6c36386d3039a1b2429380130372108468880531c15002e0fe800b011602340e6866b0e321a72018c1f90186098c35786ad0d3619e40e6800b0141001622b8031000a07240c98223067b105443d4223909e064a002cdbb000900c622b87a90af615bc0e585ef0326188c01e803b0062010455d8b6f141608ac113822316c610d45ab874d064e0cac68c871b0aa62d7c5a18407067a07ec09780c109be0e0471986cb0d8a1bd43378e910a4d115e01e803f169110562fb803f008215d427a440b81fe201a204c03b00821f2c1d883d514c5101e2bd85a4858b17d430682790cee103c14a4277832601043e084ed0f95072e0e581930f5201d4039803f008201dc03c883709da17dc75f884109e613d464f85670af614442aa85590f6e36ec3fa8c8105f617c43a685930e360c0c68b41cb839635ac17f87b6847f05740ad8aba83971ea43a28c750396183411f865319fe1e142c388411256205211fc831092e20ac63e878483971e140d88dbb0f6e1fd40e48ace832708fc2f2892f0326072c6dd87f519020bec0e482cf04f214320e5c1cb05fe24ba0e5cdbb047e1ea43008193099e35ac3a5840703961d346a88665125e0b14002c235100e08742c8830704de09440028edc839708fc16481930f52180449784cf058a15bc2f2803b008209dc15981cb0b26360c40385871bca1fca203c23f03261ea46b5874b0e06180449784cf058a13742f28d690c563cbc203873104ee10240e585fd100a1f6c3fd440980ea01dc6dd82e0880f00f4020840b08122dba162cc8105f60b3c13c8d14832724bc3d4823f0bca180403a804100ee256c3a587031b760b840c9883710020b3c17d82910c55064e6dd895b0e8a31d43a587031a7e101c3d4823f0bca00fc020819309e613c42e685d10ba615542b882c5082a3e143bd441592b61d2c38187a9047e17943008415059e18aa20ac92f05f601dc03a8dbb05c2256c3a587a9047e1794300804105231adc1678279176e0a4420a8a76858b180441e87f51082142c16782791f3a077431582c508a60434216844b1055064e6dd895b0e961c0c3d4823f0bca180428886270326115c4d887f48327256c3a58703047e17943d486010a2218a4167895b0e961c0c11f85e50f521804288862708a636ec3a6871b080e24bc2b78019100a1fec2cb852b043a0c1c30f88070af6169472f825b1a8209543bd8cb70892064c72c4407925e15bc3d4823f0bca180401e803f09a213dc3ad87590eae346438186671902190c32282f7128a217439486290c4e0b2415387f5056a101a27bc4f712b708fc2f2892f12b315bc17f8644928b36ec40044f78f5208fc66f830300e601dc03a807909ee327c49786010e96251428d885d10f61644137894d843a094242ec4d1007e0104288851b09e213cc2b882051082201c17d885c928b1d2c381874d1a321ea411f8cdf0bca180431482b70e5124be3db823f1b761ec4248882199de36e23d1c6b709dd0b1e2bd85671d0508fe3e7823f0bbe121c0aa87a2847f208442285ef0f5236ec4058279060e08740208d4705ea124407f86bb039221fc26a8575043a3e146ce823f0caa0b1a410c56f05fe1ea430688450bde3a0c3d1857b0b0e21bc4958820851f0b3c13c828e86d30da463d492d8f8e20140e484e2925709bc5df49278932243a448c4990b0e3a0a43bc51b10ed092e2f2828d0516092a433c4cf1a79158e2b1856b0ace3dc443d48538ace19223d4c7a919361f446dd884d0f52204403a8073007a006401f804100ee01e45d888870aea3daa427c57300d11ea65ec889f109a01d401e807700f236ec1708811059e1ea4433847708ae3d9c5ae47a9913e21346dd8811059e09e403b807505c20c1c2f4821d0f523e24244884f102200f401d8f671566224417b885291230bc45ac818902ea2cf2427c89f109a36ec40882cf04f201dc03a82e10bd201e4244884f05ee3d9c429c7d10ade1c02427c3071a8e17642ef844b1d6a0cca411c467098d200e01f80410aea200a3fec811092e1ff2401cf7109e217dc2a447f188b639d238bc78b09361e0236ec33b00ce1b5c70b835c8d93137c70c8e328a07082c1c785030a891ac6019804310451a267008205163d192e1ea84c28c7b02941a3868885970b2c2284625814a0d1c2ab83b28a0f04f40db44b38d621fda165c3c70543135c26c8e2c848f0e6412341f186760d720f4c1ef040207f40f440a595163c1c54584d509b23aac05241e989aa) (q (ReplayFast.packedGroup 6 0x136426b80a51d520d1c1e68e431bc9092e00289530d4e08541f0858f17b60f2476c80d1071e32a42e785db0baa17fc23586bd089508e60a089810472186423942398282388a116c22d08b610c422a8904845b23c4477845911f102de2b98d6309ae354c74282431d3102ce0028c96813302dc05983f5013209020fec0051bd9079e6788478801b1a0c36a80a9001a0d720c9c0050bae18dc76b82171b2502d601a80331561027e0a08688811700147bd8e4c80f315d44b74077847608e46054075961a2c1411b8b1a80e715a410c825d045d01a604f82610459014e13c82cf04a101065b1816f15b500fe00285d90bbe206c129802e807b00dc6f9403b824e043a018c4210b8e106200dc005010e34a410a86388033165c6428af31d7d005e2b885331df10056096842d023a1d0438a4013800a01346a54007887e001c015836e800b004c0188069000a00f401f801700363474029801900e600543f0856700761fa43018b7d04962fc200cc03f008213cc78684f0802b014c00c8077000a00c400d8d1d03ce01d400a40538062006c68e80530032010403b80790a8a152432f85551ed501d6628823d182101ce018801b1a3a005c029826300762234289887e8077006c6e98030802b006c00a8073000a022c05a8b1d003201dc0028031003634740f3801500e6022c05a8069007a00fc5838b0115e208dc146828b161e2c5c1938b12802f006c0298017032621ec018851104ee07f46e9886e80370c2c018401780a6064c43d856b0032005400b808b00361654018807700f201d46c6836d0a8a222401d8f0f10b500ee03485f1007a00ec01f873306b61c345718b7317d6199c146871080eb014c0c9887b011601cc03c83f500e9064e029803100ee01e46c6880280eb010401d80530762122403484e303921f2a018c08b00d2014c018807300f2226441385f100ea21d41fa83d70062159c00287ef0afe00ec02083b109120c543a6871b065e169a03ac031109a1244249803100a622641db874d0e36101c0c9889f00ea01cc01f804100ee01e420a888718aa137c5f644078062159c00287ef0afe00ec02085a309263ca20c9c0310a22147c0c98884876f00c4029889900d20cf62f8886c811700c4029808b113201a419e87d10062159c00287ef0afe32043ca874d110a1c6c2d2851103250cf601880050fde0cbe12e87d081170c5c0028777065e022c12e8770865f014c7ad879c81170c2c01f804114ba173430a807900a601dc30d854909e6006c70e836f0ac601a42f885991a4612241e4864307aa1d343a5871b0e06022c437887b03fa26c2045c0050b4e16a42bf82630fd101a6034803110222be43bd406980a6201c00287d30062204400c807700f2186c30a81e7100a202c2a48b2e80a7213c034805305ee00c4746889f0fa2259c426856f04f20b3c07f84910e0101a603b80750062204403482e11016001400c81e50fa6005c19e830b1a3a2d9c402811b03be022c40085711ee1022e03b807909ba14542a38b8917fa0ae460640698062022a029c03100a601a4045c8110c2a0cba034c0690aaa022c01882fb076d022e03485550062022c1dbcced0fa1022e03b80690aaa0104276803100ea01cc03c808b19da221a045c03f1ab9014e01f8031000a01d400b801900ee0edc44f880b0f9e0bec04581e505c209e4029887f03922e1408d8b47022d014e00287e9007a00fc020857100a613c4422888d0a2218440ef85cb180a103c5a643b780ea01dc1db82e10f6200c440882ff00ee001400c81e500ea005c6168c07056e0aec61b8b910622045a1dbc07700ea0edc170858d18f20bf4167803d16b203fc3c243b780621f4401882fb000a1fbc03a8073003200fc03b807903ca0b841678bdf17f207240ef888700a6223a19ec5cd00622044197cbff0ef50a4660c8ad304562f7213bc005003201dc0f28f4484c707f443b42518be6377a111c1df0b0507f628f8515111107360b18ba0832700fc0208f5080630014009826300621f4c17d81cd0aea088a018c0310026098c2b3857b03fa1fd43068305032507f6018859f0026098c12e825100e6001403b82750af600f401f80410bde09dc0fe8b55182a15d427884170a22334213bc01305fe098e01885670af600143d787b70f62183418285ef05fa360a128c0130062001417b81cd0aea088c3d787b7060a072a111c00503fa1f5c4a587d30fba09e424880ff03921aea0fec03103fa3b1c4bf41fd8fea1e5441b41cd800a07343eb87f50be207f20e6c031000a006402085ef086a1d2c3a286b718ea07340fe87d304f213bc24880ff0d761fa40e48f6b0fb907f60188ec7086907360028ce30f5d072e2f78faa811b03fc1334031806202343db41b98b1614ba046c013006202320c9c5f11f4d023600287f519021d1463a8ce30fad022e2f285f11015014e2b880528063001401887e5011621bc671875900261adc27788068117001401887e519c61d5c333893d067900c63068031109e00143f485ef00ea010403b87af00260b843e98c8105f60b3c3a582911b6d014e01f80411a0500c6427803119c61d74334803b0082004c40585730a1237941d9832f1806116c3f983d509122682018cce3109e1d5c3338c810f9e1e8c3ac4013840a00f401f83011919002e3a98314800b072c24881cb000a) (ReplayFast.packedGroup 6 0x17dc2f041af82823882099c33101d7083415440ab843a0c1c12a40798c2e14b42fb863880c30d8c048405f84ba3cca02dc5670e3a3d0a01bc0d704e9000603c81dd0be6000402d806103623c8c441876d0bee00dc29d805f10ca119c30c863b09960b7c2a3405f8bee00dc2888f2300be212c79181b1015620941ef84ca815717bc01c80350e661c3437081330912131a02fc511007200d4229805f109620942f783f90e663e5c20e40379e4606c426886111aae2194055884b006e09e4134880e81573c8c16c880f04f2212c01bc3f90bde00e401a86770d661b7c01b8cdb0839018673887a6806f00dc01a82c905b2203c2f8829280bf1db429d85110af200e401a845308ce13dc1f2884b10ca17bc1fc841d0c1e1b9468c84fb06ae10343f680ab1de9016e02d86151e46017c03085330f35017e30a805f00c333f443c405f9e461e6c2b8858d1cfd016e441876d00c2225a000c1dd0002016c02f80ea80bb17dc23386190c6e18ec29c853b05be06bc028805d08b106be30c84671dee10040d7801281d700e40528035092632f440985d70efa06c4263809f09222de2053c5ef1f5901862fb853312523c04262846f0bf9017e2ba84931cba3c3c3aa83df0926255a02ec4fd1ae500060ee800100b71d9c1f38790800317cc03c80eb06b616043048ba30eb6346427d85110eb21ba424d8c09046217dc0ee8033006a0a2c000805b00ba1d842ba8d790e6e322c5728b75074204fc62c85a1184209b43ea405d8dd20fe415f8f4680b7127c02d805d00c2017c29487e30da61bf434c86ef05ba0b043cd81a903620c345dd400180f217cc1ad85810c122e8c3ad8d1909f614441dd81dd0002016c030805f0066167c27685711aaa14a43aa871315ca19f443080a716450afe15f843885bb01740308439086e0fe4231428b860a0ee2075c2310eca160430480eb08de11b414588590a66005c17d85850ff20744271428b846203ac41484530eca0a2c3fc82dd19be0c0c2a88788851700e401a828b0eb21b8c2488030851709ec14540eb846203ac16c8dc70c7e1764288828b0eb634642068dbb0fb103ae11885810c121fe417d80eb10b10bee2f885330ae21ee46aa856f05f633a43ec40eb84621fe43b280eb0bb20a2c16ec7570cce0cf2145c76519be0c0c29387888463119c14584670c32372c075c5f70c7618dc29c82df05ba021c27e8039014a00cc01a84cb01b22aec0758d4e80f301e411843e786121542118cf0f10bd01e601c8035108617bc03c881f046222745d187590dc61422118ccbd0bae2be43d0407983ba21f41ef85750846124c49f875500f107761188039006a15ac2f684e50e0e1b9c0ee85a507ce114c690841c87cf15ac2f684e50e0e1b9c24986ff0e1600e401a84dd07ce13340d88f0f0f121426248813289bb137428486030bea3b5c65e46038be61d7c78287688a130fac26681b50366143401183550a1117d616f82dd09fa151c26645a58b4a15ac27286ff09261c2c2f987d50bea3c1441f45f587d63c3c41485f5099a20d43c145f587d61d84237846d0b0a131428886a70e66204a2d2c56b09ca1b343a585ed1ba21ed2131c453098d077664d856b09ca1bfc2f9871f03ba144c44b871f18ea3c3c42c82631e962e8c40c42638e3e3c3c249875504c620641ef8f651c860ec2131c4930776098a0eec71f0ad6139436687270dfe00dc01c8e390c0612240ee82ff0f91077617b8c9b0af2168c2d283d504b6077417e8dbb101d07763858c7519be1ca418181dd066a0cc412784c3036a0b7402584f6846315ac27286cd0e961c2435287cd006600dc64088090bea0bfc11845f5843236ec3f345f38f8a15bc17f80330be619143a786970e961b8c01a85f5030e052c41d89a51ea9180e2b58d6b1a9a13922fec2df0c7d17d6248883a89cb00dc01c85ed09c917ce2f7883a800b001462545e7800a25da2e5c0051a91171e0028c8e8b8700144d945a9800a224a2cac0051e350fb600283ec8b0b00142e14583800a344a1a8c00506a1158e0028f3c8aa700147964551800a3a4a2a3c00519310fce00283f28a870014771452f800a3b6a1f2c00507c908a600282288a4f0014649450f800a287a286c0051d11053e002814e8a1700145a2426d800a09b227ec0051add13de00286f889eb001469c44f3800a1c82271c0050e7913160028d26891b00142a14405800a101222cc005195100be002802e810f00140434457840a0c7c1918f09190e0a9c2ec827d0c7214cc2c243b983be0ee21bac3750db9115656d822717cd11362f68c76884315ac2f385511b2d0ee62c18cd90771047e2ed85d70ba2047a20cc005072e346a04ac55d012900561c1801483cf05140f344178bbe226a197c5f11ccd094e246832e8137026c12941d7826e075a20ac5e509f907c61ba81f0800f0e34003440f81723a7a205c2051b4110261028d308553081415442af840a0aba155c2050555101e10285fc827f04fc0a0863e879b081470743b78ae637521b7c2050a1d0d762fa8df4869700141cd82151a710d0e09080e3086600344234015894e0052197c5f51bfd0a2e028804d07fa1864226427780a201341fe8ee884c732f47478f0f1b020d0c1c5838d07623b0c262409187be341c1e580911c5509867d087531e85094e002821f069509464a983e10b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x8043398381075214ea14ec29d1c01067e0cf86888da3035413246bb8862027447841ed9b5e07b202fc56900bd1ab60908e3e812f156c04b4259827a0962134c20f04d11a362eb809e8bcf012c2f345e98bd21fc233ec5f10e0119ee17283368bc31784484466b8c6611ac722464997921b445e041138226066a1ffc6490bde3e421b1cf3506c60ffc2284197832e0cda089c113087e3b2423d4627983a2e34308c2b91825166e0698cb48aab156c1e7440f8e2a1a3434886790d063dfc12e840e8a77315c35d8c1e8a13308c1de8c20880b30c45cb82b918990c666328c7118510c465cc8c330572313a13ec4d909ae156c7b641ed9c3607b413e82a884af3bbc313423d874e25a20f3ce4f0b4d06660a68873020d010e0698d768003167c021866b008600040a081990cfa3bc20ccc04300020504502859f1b1a19ec35281990d122ca40cfc15d0819066602180010282167c6c6867b140a1d8c23884bd1e123bf404f404399da156c30a809f0001001e16c8338800336340008043170636cc00381990d51010e0008db30dfe00040218001027601341ed811b0052009420240438622334c6d98495033d0006387800080470a4438540018dfe39c4000825716da1424000c001064a374c18c81e7064a19842eb870680031bfc761859f0002363433d8b7f0632079c25e823c800333b42aa859f0dfe2b442cd80d5028a0c640db84bd08da0ebc00080a31642009c29d8f348003051437f80d5063206dc2cf8ad10b3633b425e8dd30c2a0c8c2aa83af1b1a188c000861117b227dc021846d093e1a7431c837b0d5a0d0c2fb871106aa07bc0114291852226a44c743198dfe1c341888319170621840d046e78dce1ba45a146e782e61b9a386cf230e19166e1cb84c10b350d0e1bd8b2518b22e546328c23017a0d0a388c2911e62132605f80cb1621095e12b80d9099108f634e823d02ce103237fc6ff0e1f39c424984708dff39c4372814516fe1bfc23b470d836211c2335cbd90cd619f413a470b91d6268c47340c58186031461146f58e161982304c0c30c1101060208bb88d731bd4344423f847e1ae459d470b8cc617646f545fd957e05bc59b45f58bea17f2384c17502e22aea383c4bd08fd06f60de85608dff0e4c1d846fd95de2f4c37cc16f16f91bd6352816f0d391ba60bc8b628dcf05fc5dc46e597d23dda370c16f15a51b4e140802e8d9b3bbc19b46cb97961b26573816f16ed008e01184f68d77168462945098d7614245bc816116751b1e2d08b2c8d87056c0b88ba48d5b04840958b8e8beb031c2fa46658a12199435646bb8a12056c0b98baa8a1314245ce44df89be1aec6af46c182c6059456d46bb89be056c35cc16f15811ace5cd8b8d0b422e52357cb9317160adc5c746ad9886057c5d5401b81ae006a352cad315de1684573447980e201b423c469d96ae2df42d08b76853b081414e8638847b318c61385a118dd01de34d8bb280eb01dc03a823d18351a6e5ab815b17411a266538bb28ccb05cc0bc81611671197e32f86648a5b155c1d742a7854e0aaa1cacea5029a14b2153c395054d025e2af8096847b08f45fa45438a860aaa021c045008519ae042866a8cfb01fc03d84768cf70e6c2a4866b810211da332c14705c1197e0428e2e89ff180c2b384ff0c9118ae6b289c913e6270c0ad89c68c53292c520816d144901de03b80748c4f18ac3138629156206045a0462b8c5605d40b88179157118ae56b817302ee2ad2314c17f0d722b22313cac50d722cfa308c38d06e1125609d8cb083a7159c73985f1086900ce01a803900662ada0dfc1d3037e1252021c0490085147e28f89170a36244a2f0c8c311aa1e54457451f8a3e250224ac4db0bc10f9e1f384948c07180c218460f94e217821bdc60f18ce0dec62c460f870a0ddc62f46098172031458545fd8bfa2bec05c8ac28c0b181430480c5017e2aaa304cac701722bf2302c0c1019202ec55746038a3626aa2fec0c101762ab2021c04315e917d605e80c3155517ce2fb8c8a8b4b00e4360413385aa04ca2c0c3bf154a1a140f8454d832a37122a3c2031ed1079610381e48a5b36f4017452b8506105a1a1c3c30685115607f88be8523263c1e083bd16450896148822508a907360e68ad28a532884398452783560cda286cbcf03022b2a284cbcf02ce2d0a0fec14301ba07f2002c04b00090d7e19d86c30d8e389c1af41bd837a074a27ec203006a04ac59344b3885e12cc75644fb89d22e7a08cc0ef023113960a2847289c70b3c43743b987722e0226fcb431676057455d44dd89d2398a068c0cf01a20cda268c57b0c1a169c6678ccc892b38c4632413985b204e4153809f1b8d118e115843989be0d0221bc1751581109e03f808504e9107656c8225185110365d08ba70b422eb21f2c61907c90fc6592840f15cd0f9e25584a918c10f967be8636877312ac5ca4251860a22ea125c15311da244424a890682a7054c24c849711c506b612582510a9906ae0d581ad0b850e5613e81d486831f0c1f388b0861b06d40d9830d0b8611b42608584861b06d40d9850d0b860fc474542fb8a2615b216ec6050e1e1c0c3a884fb084e189a0a6c283029a0bba15fc5e913690a4e16786070c55002e0058f42851714ac7ca42698536074a12ac39506820d52118c12708c21d0401d41dd89aa) (ReplayFast.packedGroup 6 0x2f670687450e9e31d433484b9034a0cdc1818e868043008463e88fa8043025c30c8469017a17041f780d1002e17dc31c80b3004209a2068c301132a0bdc2298c7d117217bc396874b0dc61adc48c88df01fe072420d85c90bf102f604b846908d618d405e853f0f5a114c04b8301132a18d405e862f0a6614442b98619033e0d1c45c85ef0e5a1d343a58d510dc603420cfcdb1066e0b8c72640d19e9e00c407f8978817b0c2413b8526812f001417b8453017a0c040e681a51da603444b68993012e24da068c19f12ca24c40688dc2839b07344b68993126e124404bcdc301fe09e43a586e30d6e00c42fc8347038e025c6d241cd839a31f447b41cd9c1a31f43a587450d6e31d467188db119206841838f98834309e41ae419f9c1a03463a78669015a12da05ec00505ee114c4ca89990bde0c04651897d128e370c3a586e30d6e00c420d83470b920a540e389bb012f15d46f140098a663bac2e14005800a00242cf832706560c74143809709aa135c2cf8a511cae2a6c30184ab154d025e2cf8287072e17542ed847b0276067c1658096814302f45af403d81421b22011c2b916bd00260028023007a31f40d08327063a034463d8eed04d6167412283c90aea10f42d4800908d6101a0d0c023007a3d94002859f07fa31ec1e783cb1dde38f421f843d06c60b9c0ee819f884e1efc23d4023800a008c63e8d0f18f5065e5da8bbb05722e02050c4ab16f605bc5764023807a0284234839307360e34002859f08a631ec77783b10912109c397815500450286002831d06560c9c01e82f7084639ec0c581a118f6320c5948eef0912065c11a80a1033e11ac13b826c833f1aec1eb88ed11c223ac2b3857b0bde381430083b90956360c15c8bb4832f0014195831d1cf6068417b819711da22f47638852832f0014195831d034200f463d83fd0b3e0a4421e87bf1dde2ca4195847b060237742fb85e107ae1b2a057c5670e4a214a01ec18b000a31ec1cb831d0656065c040814108d6320c777859f00ae0da42a4803d01be06840578274832f320c1cb847b18f6167c00283970746062c02b861919860f147ba418b98f603bc09d8ea0815315ec2bc891e800b320c00285d503161d8c1cb8197074a146426a84d70b9e122417b84531552277c0cf84ff015229420cfc16f1419065e14e89808317167c00285cf09ce17542ee808b811631ea089c793046e08ec58440a196ee0fc427c8b94800b0284002814500663bfa07ec1cd16ad028663d800501423bfc0a3867a817b05bc56a40338c3200ca050c619000a00ce3178c7b00130b9c7264005800a320c00483970b3e330475a847b02760284019811305ca0682019c005001202846418397073a11ec09d81471d6a26041d28423032e08fc0198abc8143320c004859f072e001423d813b0102330475a8981074a00f61ce83a31bce00f46ec84f11eae173466183c5037900f628f86fc80130014004803d054610ec5b68486807b00f400488a10d7202260c48c7a807b002400288a10546099435c4009801200141518b6d18f50026002803d19061a94359842300123ad41c6839318f62ca40c5869d0c120a4438a834301121a442d086831a762c42004c0090d4900f635282a304ca00260cf8b290d71001630c846b000a00246638329063e18e44d6855080130014050843b00121b440c484868013028421f800500120a441bd83cb0c320a7434e86a5007a30ac588843f184203141488d3b039a1a040c484fd0cd6304a01ec0c5000600f401a8d3b0d0219fc0b18679081a3dfc0c4825f12aa2382050c0a1000a186422885d101530ca431c40a18d66320c00280090c320a7434e846b08d2108c02883190242011401a80a1184630ac58883c109920e1438a86910d0619cc69d81ef153a1a92050c121008a00d401e80bd081e1c5435281db0d2100f63638b24801311ac06781b7031631ea002c46b0c3211a46418423001210fc01e829d0d120e941ce80050bea2ef405a8b4317a62ecc5e88bc917822bfc10083c3015203f432440058d1200140f7859f0b360eec05a8acb16862ecc5e48bc10c92030c07e80a08153012433780670d8a1b5c0f040a180920dd2044caef18be315c59681f101121a14054403d990600f41d280090c320a74050823e83c30cec7138360814310ec30c80a10c663772050c7ff066d00f6004843f1906186414e846b08d2108c1bd869d025200d418c86b9075214ec01e8c230a1230ac61080c909560d7c7a6403d8632031c01e8c6718be12ac1de896a807b0dec10085a118b2012436e8e43052100266418619053a108c004868917020e941ce8033816a01145658b4317a62ecc5e081210e2a080406189b6801300f464183a50c320a740fb8009001f1b845ab400987460e742f98619053a108c1d280090df22bba004c0c7024601141d2839d006608041d68abb16de0e0433a866f0cda1a7c33c86c50d16043c004800f00220284119834d04ba2d242898b9f03c22d4a1d6c123008a1c540b786911d7a2b7a0fbc29d0bf900f630c829d0d3a00d43598123008a108c38a86910d160eb46118c2b01920e14336803d03ee080c5ee8bf718260a6c57943ad8d66108c6418619053a1a7438a8691006a048c06386b90d6601140edc6e918ce0ea41d685f318ae3aec0ff81f9186a2fc414d81da8dd3)) (q (ReplayFast.packedGroup 6 0x51428f816f01b606420b7c16f0ab6155c2df801b0026147c2ea855f0bba135426b85cf067636b4662863906460bb213ec14501aa064619d81b682df004c00d851f00420b2c009851f0042006c2ea85cf02de0a8c31c416f8ab6006c2ea85570026147c19585bf0cba008426b84d91eba136c31a8eb10ec637f4723401b802605bc0c8801b1652109a00dc01b03220e94150827d1dde064400342a18a2e18a213ec0131c0205ba0c8c01302de050400d83970a3e0084239416f82de0d3c00d8f2b06b905be156819102de18ac19d855b19da023c26b84d90026147c0108f5d02a60f4c02582a083230e9400dc27d0baa173c00d863905b2064213ec33b0026147c2ea85db09ae136413e802108d20d3c1ae831308a20db4721855484fb004c28f855b19da0a94047401b8036176c286848680370cec009855b19da023c28f801b069e05bc010827d02a5006e009855b19da023c1cd851f0baa176c2e782a50042206c235835d0036024c28c42a584fa085e0a98aa683233804009407f84220aa2009cd7f00260b6427540138baa173c31d8013032201fc03580dd0b962b320c8c51f0baa173c31d833b1269004e2ed801308fd033624b8499102d004e26a85d50b9e18dc26b863b019a0a946b68217048e1a9c3a18012819b1894270851f0baa176c26b84d9074a0c4c225833b019a3aa456640cd8bb61754189844b0a0a02941a3855b09aa18c41e482091c222674428899113060d24066819101c227a44f689e713c212cc4f542ad855a10dc68642a189b613640ac852e80273b5415080130412173c2ea863b016618f4417451f8bb632f228cc55b0aae16fc69580a286bb0d744388a2502ca27d2213c9cf084e27240b48a248a1b17542e78b291e8218ea27ec01f09f9142606a8ef0868333ec69b834089f3156c2ab84f90b7513fe038806f0bfd13f6036810489f336d42df44e78d0e1ab2271c5ad1f1d12de138823288c31abc15c8180853b09cc2ae8559098a0a742dc83911f2910de05283471e5614b21f2c6070c1a24921a7c839139229040bd89f4855b0d3c15642e185fa0bfc453417784d205da0adc15b09ce12dc5a1408581060214170417f9d8605fa1ebc0050001057e06d850682bb057c0ae439589c6236a0c9c61908921184225805107ca064a0a8c39502a200ba0c0c2c11801057e0af89331739057e0af8436814313e477780a082ff0f5c27f818102fe2aea25ac4fd096a05b40bf8b3a89ff2b6c0be8b6289fb2e945b18167188502860508bb489f31cd45da44f1874a134a161c2c308b218fa273c6c302ca2e72269c0410e122b2c0bd8b4289732ee462384ab187d12de0af8b3a896b2de45d58165188512c65ab8173976605cc613442b84ee10aa257cc211622307c2c08ba0895b1564533448d8b1e2d842df410b8d1e00ea084c10b021201ec75941118c32044221ccb3316960b045ad441d988a2f9461c841d08710ec61d88f371c863cfa230c5cd0ba2112a226c3c1153110961c183d91a661092215c46b08d2021a213c9cf1481044608581091c020442212c38308c106f673182110aea06f220dc6c116c5103e212842a881b097405744078afa2b721fdc48f07990a4e2f5829287e3131419843ef80fe028a1f3cee70c7d05765dc8adb02ba2e921ebcaeb188605ec5bc43cd921e1d4c6f843cb8912192a1e2c1b105b90f0e2f78fa485bb124c26342b59ea60ad416e43b989a60fec39843ad8e46168a1d5c5d90c750dee75283cc86770c240aa833a86eb31045c8842d188d0d8e2c8826f1a69036606c8e3b07560d862b983ae86bf0c24439435d90e229020adcb631772056c5d241a98e8e2eca091c123035105de56d8177188505be5268a0702de276a1a6cbc516e205bc570425f8dce097c621434381ae2c820e2c21f0502071219dc1a30b290c6e24383198ba2175c31c42e3972630bc15d8c0e85970e5c27242a38736139213acbcd04ea2ea2143c2a307ce0a1a151c3e717990a7629b8535010d0a1e5e884a7179509d60ae8ae8847b163c13782731aee0f3a0fbc1cd091a08f40fb815902ae3c4c017828108fe1aec2eb82751b8e20b213acc8711e23ce446a423d839a08f20bbc177177108f60fb8ece81b3036411e426b98d22e5c2178c5a84d314340ba817915d5097e3738bcf02e22de211fc21d060e349211dc39107160d1211bc6531a22161c2c4894e83ef055424641db83b62f8a0e6c1cd03ed08d62e1863684670fbc1f4808683ef2f3c63484a918d90786100867283b712c45e684ad179507360e68bd1095e31aa004c53d0011073625084a51799067e0928e56829f157c2ee814f19a9044e5bd8aed02de2f42068c601197d02660698098817b163c1e94021804217742e7808b8c3209dc0454097809601441e54021812e0084235846904ee131204bc61907fa102463e8005015a027c47b884911b500ce2478db88043339464180970066380c2bb85c107de008405e846b0c3211a42448c7d198e0bdc06885e30c66191c19b8745060631d474340d18c721e1c05940bd9906025c0198e030aee17041f783d50ae635546a986a70042186404f846b08d20bdc2298489073a0e941fe8c7d09da331c664819f0e9e19a405e80d1066e1e3c05940bd85ee02f425a84b9063636bc74b8113001d067e248872d089a0d02068c2e5090d) (q (ReplayFast.packedGroup 6 0x35407e410b82ca2e82072c0cf16ae03145d081651831033e0738e368023124c1d6849300222e3407280cf031232ea067c0cf184a00445c6810b1c4a2e82085c0e509263ea2072c011171a124c61383db174203940b38b5681cb00447578b8c819f033c5ab80e500222e340d88dc481cb124c13140cf8926309c0b38ba1019e00440628b8c819f124c0b940c581de06246cf40118022124c1d64011893e0044611810b1742039408684bd185230942168383106603145ab8e6d02c60ea456940c5821a12f46128c29085a042c5d080e500761a44341849f0022308c09e816b15a6031409380cf089a2c42093c383024e0114216803b0d1616c434886db046207bc58a83dd1842149422c8c2a82d704f4284410d821604340b6410b82163c245ab410b82d63c245ab80111846127c25e8c29184a10b40858b110e2a1a4436d8a42821730a47848b571846390c2de8ad3077603141c1842d01c60f6408586d882d7309c0be8ec315a5004624f84c1097e30a46128c27024e10b40b58c1f08220dfc4198011038505ae25f8c2702d62d5c1d0817d15a505ae25f8c271e122e840b583a115a50eb65d98179834a12c40bc88a1171905e60d284b1184e05845d0817918322c0c17283ac884f3714721800e82db309c5d0816d076f30641d7c329063e189a1d6c61118390d56238828686872bb456584a915d10a962bf851b075a3e8a12ac1b50366021a013c5b709990026249857307d6095449f8343099a035401381b3001109561a180270a660fac2b9846708de24fc249825500123a7424282a501ae0b9c213434389260eda013c027061a24a424983b700da01bc0388342804f24a41f58493076e1334237846d004e01bc1a1402792520fac24984cd08da0edc2b983af01ae13dc1068ef906aa009c5eb445d88261172259c5991a3d11e62188463813a112a1aec6bd06b90d661ac851d1c0d0efe2738714816318640588640845f15bc1df8f0b045d11466be86aa88970cec47843f188d2008423583f0877f15bc322400d817e0efc00644378bca39f2213c5c11c6a0ce220ac2ff116d03e607c81d8849b0934467440d901a00ba204c57f08190f4e18586f4862b1adc10442978c32081431d82970629082610488ee879319ec19c43b186020cd2009c0130b550eae00984e2837b004c0de436d80263dd206cc01301b10906009824086bb004c6824139802604e21a7c0131cc9026600980988693004c3464239802608e204fc013013d0d06009873e862b004c7264313802633da170c0131b3902c600980b08597004c76f42b580261022122c01304890a6600982988563004c74c42ad802632ca152c0130c590a8e00985608537159c531426585aa0b5c1f9425784f2233a126c8d311b2088c45d4247839217e210bcce31191082627788d283d315642ae85b883c70cec17041d98602102a0a8cea502a106fe17f88b8833f0c1446041998bca0c543a587030af2146c15a8414831b15e47cf416f91f2222c0e5415f8c3e078c2a9872e829f0804158413589de23aa092c6010c16241201fccf5050200fa080c5d30755029607f867c811f0f7c1d840398612066200dc2570cc9004e2ed847f002617542ed801b00e200e404784bd103638a201cc01b00720292047c01b031a004c27f8051009e013426b808e814b004c27f8051009e01342ea85db09aa135c40d84790412218c428885510ae14544fd8a3c8073004c00d84ff00a2013c02685d50bb6135c40d80390976023e104824c8073006c2ed85d5103601b4038801308ee132a00dc0390036124c0528135011e040400d84930026053c1d282cb0249053e2ad8557068104d601c832b00720c9c04781010926004c092c76b069210c2047c1010072124c009855b048e36a41c783c9011d02960a7815e811f17542ed84470ab61974047833b042d00e600d8039027a0292080c01b0926004c2ea85db08e226041c688a108a10296156801a807300e400d84930026156c2ab85bb033e294409a8aa715522a8425481248073135401c801303b100e6180801309ae13542a0801b0ab6155c2df8c950102176c0818486803700e4052831300363404195829a814b0c4c00d84d509b61cac1d2832b0072156c2ab85b9037d00e6189801b0926004c6d4814f19e1006e01c82a30036156c2ab85bb037d00e6189849304ca0a8c00980a5007217542ad85db0bba155c2e7865d0b7605bc0478aa70c1e283455489df14f60e040f481250186058c0958499092e28e40808a69008e19c433986810d2234ec38a89ef0bce288a151c3130926004c1528c95029e36b2132c493065203541d282a3029e0992189c31316550d265538a5109522a821a0c5b9033d0c4e18985db1dde121a189c49306260e9459543138ab6155c2df819f8026067c5538a9b095629420dfcaa9002602941a385dd09aa135c67d82af037e22020ecc4d70a8213e419c401b8bba135426d801b03b10b2e434829a855b176c70a8486854b004c2ad84d50aae135c2df85408037006c15542a38026156c26a855709ae16fc2a087728537029426a8a851552277c2318a5e837f2a14506828d14bd0086233802082df05bc052834709aa0d020b7c5d50bb613542e7820f053606fa00dc0a5068e155c26d820f1bad004e28f8013003605140b782a18676331a0b7c0130036) (ReplayFast.packedGroup 6 0x2fec6e2802b01e22d8c01a82ef064a003c06581dd187607c436b8323185a0094095806683bb0e4c79a81dd08f5046e09b811b07b62e9413e80e7083507d61b58c3c804b30b40fa81ff040607ec0b48c07183231245f380251875082e0628ba482d330b40fd816917cd081e450815a83fb0ae461b41f78176390c58c41e7894a12ac62183a5187d05a661681f50406301c27d8c488223058470a8ba480e309fc154402580e200941968c2c80e3044462080db041a04f407380e9103a01c45c88ba51cf230f461f8249085e160458c402585920094015816915e5072e16a8d990551070e10884e91dc22bda028c20d00a1070630b861f08ed06ee19f8e53073e35040e082a28373081c02841ab84923bb2072c15901c905460ac802e829b05340a841a991be072445c40f9859203e20c4c493104503360c4802108d211ac31a801f182e03320d1c15900e9066e679840300e9023e25681731921018613981068063124407f80308087018404740118022010a072c01101c906360088254831300441f8417d802209920a8c01102a105ee008829c82f3004425b4173802207f20b8c011046905b600881f682d7004411941698022150a0b3c011061904e600881aa8137004404d411980221062088c0110695043600885c6820f00442e140fb8022165206ac01107d903360088584816700442c140ab80220d4204bc0110ac5021e00883f280eb004429740718022143a037c0110a1501b6008826c80d7004427b4051802213d2027c01109e5013600884c4805f0044017404b8022021a00fc011016500762bc851b031a39dc2d14011867600743c0801102d9007604b8011809a007c00887791e1e0142008c04d02ce02ac00f801d009e012c2498f0f00ea096c036806f00d601c402687ad0f16182c0088567003e0f5408683df0e2d0146036806f00d601c402680ab0f5a1e2c30580110ace00741ea8051009e012c127894304b61c5c08640ab803e007449c401180221e7c026c01d0221007e008806b00e20fd4028804b0d5201ac038801107ea0f5400f82f7002201b4035804b00de01c419d879f002a1eb43ba857b091e02ac057877904b6017a00fc01100d601c41fa8139014600740368051003e012c0838b511b1d007600e81550099028e278825e809b01b4037806b00e20c2c3d680110f3e0c0c0e58786803b0074036806b03220074028804d098212fc224833b0f16059c06a401d80d60074051811880230334004816b02d205c402880cd00960f4438b80110f161e0407d8b7f052105c6066801102d60144025804d08920f4426082910f0105ae06681b1002104e6036806b032104460aa81a2819b01b4035819100232484008848f092205c42254011819a3c3c088801102720cec3c0878b02d601440dc879906b613f41a641118272044419d871682233c3c066c011027213f40888113019a049a0b8c06d00e2124c64183eb00123cea0b6c05100960a420b5c7a5079a0bfc3ba41658c420ad209cc16502aa04e20b4c33b02cb3a34036806f00d601c43d641399d1a01b4035806f00e204e43d6813902ca059e248878682cb012c3ba898b0e8a31d4671823f0ef104e6025804d0335049e19d8014823313f426f411180da0144026807104ee11ec224410d8af6079a085c5650fbd03ee028804d18d6225462e40d580a2013413540bd8a220352021cc7b02b2055c2c7857105460d3c04d821f06ca103402180bc81e70ff430c81dc81cb03d436940d58aea17ca055c2ff081101ce19d88dc80d30f8c2c783411ab5017e2ce80aa805b008414b4015802a24441858dd308f100564578463086200b4461801500be235200ac01504ba086417f8077038e01cc11786a10b8a31d41828ccc80bf005412e821905fe17c419e8795045e1d3448481c70e3617dc2ba8dab00bd00b62318431002a22bc17f878f043a0c1c6dd88d50be20cf43a6874b0e8a35443518c7500d223945d188fd0b2a05641fe86190222112c06a859712160bec48485f7005a0774140852e81ab235445782a317e615d45798bb1121101a635b821d002a1e342ce82a30aea242426782fb039215b463f8523121601a428885211bce23f43068279058a0ee414a80fb0b49005648680151d1a244200ac90d002a02c610e824080ef0c0409c4015918622bc2258ec70e590046036807100de01ac590400f801e2ecc07283b7001e2ecc008833b002a2d5c283825915a605a47798ba0802b005460c807702f62b4a03bc00f1766005460c80d516da042a00ac00f176603941d7400f80ee2e8400a8c25067600440bc8b2916ae003c0b883a51c8630646148c2316220f0425588e5091a24341eb891105ca3d946fc8c1c80ef005461281a50022052c0d4869b14b200941f78238802b069419d8c29002a108c2168b8d1e2a01dc08c83c8802b004461484a9067623f422980f3171a00540588478802b05e4008801516ad03ce0bc833b0022109c6e28b11001e0e9461184a902620e0c08e86ed01e503f60dd8d40802b005461183a5001d039606780e51846037400881d717422d5c0b380fd074a309a072c0cf16ae03941948c1302560c7c60e80c5174200d409b804d002204340db818f1852000c58884c907822a6434085471856049c10582b717ed049e0438c7308b20e6c2578c2108523092086c0cf018a)))) (q (q (ReplayFast.packedGroup 6 0x3541d5400d801a04f470a832b009e036c006813d007206da01dc133009500a6276803a80471184171400d86760cac1968325004600a400682e304860bc4761897080470cac1928023005303140284023864a0cb41958041004600a40c08b8e80533a940f2402386560094195832d08160104011832d01120a345f08af3178e300401482c11b3e2e3a044c32b065a0c944538ea519f22f1c7618be104562b52020c02306560cb419282b901120104144809903b23a9467c8bc71d86229c5c3822b157d02660628cf88113008c04482890081022615b82b906560cb419281d91d4a09440f288df1bde03145c540238046013c06d81370321008e1928b65166e0cb401140678872019c5a782bb1669019e15c82b7166101966ca80d8809f0cac027806383c60092028c2ef0506367a027c1b306560cb40278e150815013e1928872808b11b429c863e80830cac012403b854e0414014872b00e100d630c80210c750096012800d01822ee2006c025006a2c6405c8adb017e30fc0318041188200345c8809f16c6038c0908c4706ea00ec34a86f1008a0e9462140458942117201ace43004a2b6c0618c19001a2e441968c2d064a07f2012c0411882014401280bb187d009601a8b1900a2127c0208c41001a2e4404f8b6301c6048462383750952128401d8bb918861a4434a80dd004a0e9437883bf15b6013c22f86b105a20cec49a8c2c806b014424f80411882311c2538c3f067600d41b9837903ba026201ac0411882014462384a7187e0cec06984a9177200341ba8b91013e2d8c0718121006a011403383bb078e30f406381f11876019404440c7808200341ba8c411722027c5b180e30dae1a5401d4067813e2d8c2de8e11025901961c881ef02d2050c0254051801a0144020837480a30104620800d1722027c5b180e3009e20cc0278041188200345c8809f16c6038c2098c430462124c22d404f8082310404f838306fe0e1c1bc8c3f1876312461e80a302e630b40068b91057606ec6034041809e010461e404f809e014404f8c47014630fc06380651772019c24f800d17222d8c0718121077a10cc08786910db60f62020c09f00a2056c0208eef018e003c0f9820103f2301c62480fd17cd031e02780511772019c24f800d1722027c5b18121006a01140518c3f018e19c434c8122818f0df461d8051013e01041d4825e80a3013c25e809f02fe12d2027c0c7001a2e4404f8b63009e0e4c1c68c3d00a21c542198c4680a330ec61f800d17221a4436a8cad188d013e0638c3f001a2e4404f8b6301c60484064814509ca11ec2118623021e1a4c34886bf009e30b402882bb180e06e400781ff05a5013e0068b91013e2d8c0908035008a013c31a800f1892032c1c281e080a30a140068b91013e2d8c0908035008a30b46b38051001e032c0ff86731d760e1461d84dd189103265dc809f0082311c0f38126818f027c0518145054102ee2538c46813f00ac7848e3701da121a044c66d0d1600ea015cbb9188e00ac24f84ab095230fc6208397047100ae0938089028200345c88bb9188e00ac21181051652027c0708ba5087a1fdc0b08c3d0d22310c0ae86d509760ea461f8c3b077a128a015c0890056311a04ec1cb009500ae0a0800d17222ee40828b29013e00ac070809d187a10cc088815d0fee310c1d28691075230fc36a8cad187502761c681c11eb9022616e8126801b0224757809d0176003405184cb024d02ee0068bb9188e12a462084ab187e0e5c044849f0175019e0648067187d0276044800d092a081a044c00d1772311c063818b188212a40678c3d088a110c04480d7013a3e044d3843101ce081414c863a81af311c0068bb90316310425480c708950226623800d1772062c62084a9018e108c04480d70262032420f809d0849033e0068bb9031631040988c470952031c211808906f2047437586cf03e230ec06780d7987e0e841ce8176819f108c044818b18820de40068bb90262031c62384a9023a1bbc36d80c907b1030606081f715b5031e044800d1772127c0638c3f0996032421f8c3d00920ddc0678b63006a04a4798800d018e132c232813b03de012c06b800d018e132c712820681e3233c07f88e081af0034067820709a6065406b8334819f031c00684cb0882027a063c00d05ba12ec621800d02762ee408880a280cf0f7c0334089801a2284051800d01120eec6238c3f09960ef40fa40898676022205dc13b08e50226450800d1772311c00a84ab014630fa033c0c7018202ec60c8adb163221841d38244801b033c08d808900ce30fc623800d1882129c00a8067187e311c0788b190782003408a84c281e32d8c72180f0825b1b045d24115801a31045b1812d00ce30fc62384a70236108c58c80bf022a2b6c1d48f81083d04565b18163041503c6360820a80cf046c0eb8ba503f603c408a8e3700ce2d8a078c18f01e107ee0eb8cbb023507761e38c3c83af063c06e81d6831f082c25f8fa902370cec6fd40f1826e331a033c3a50d8100961ce8f80801b00340d88dc51b3e003425e80ef0969003609b811b001a009408a8cc6804b04dc750400d818a2e9408d843f187a108c6238c3f06ee0ef4012818f022a2c642c0800d18761bcc24e8c431c6e0ea420d4025988e046c21f8c3d187e0ef41bb80c5009210ec2208423026e) (q (ReplayFast.packedGroup 6 0x5478788ef060a22fc6dd88d105fa0cf4741874b09361c0c4708f11009e23ca025c57b07ca007c2f285671b061244017c2ff1155007600f85e50ace190c3a28c7500aa0c0c3a587030e9a1c6c2bd80fb02b2055c00e802f1e1e0054493804b1f6a36ec47388cf1cc2057a017c5e50ace190c3a28c7500aa00bc0258ba3033d012e67188bc805f17942b386430e8a31d47ce874b1b760c5424d88cf05fa012a00ec01f0bca159c321874518ea3e7402a830301f61d2c38186b70dc60f9400e8baf005e36ec10487030bca01841498279081e10b451040618e06179446883f91e5e0acc15c8528805f338c46088bf011a099c79780f91175007600f85e50ace190c3a28c751f3a015418180fb02961d3438d857b1e1e0da400a801d005e146c4d184a714c500be67188c6803b005400f85e50ace190c3a786970e961c0c35b874d0e3634641f28dbb0b3a007446c829305fa129c2548061015e061411388b2803f0134218848f003e00bc4928ceb0eae199c4c588b6803f007c492802f80fa0c2c039833d0e9a1c6c0268431116e01bc30e8e1d061e00ba037c07d00e60cf43a586e3009a10c4482825311f1007e0268431003e1954037807300fb0c0420a802480df0da448e8c7b009a10c424785670be20bf419e8ce1004a1d344458d5105d20b8445b82fb0aea245a026c06f00e601344928dbb02dd01be787833d0e9e1a5c026892505fa17c42b3857b120a04946c188f9060612441fc80ff01f60ffc0a584530306069416e404d91f2159c1e1874d1a3201bc02688ea80df363448e8f0f120a088c5ec88ca809b124c259404b919e238412b8567059e029201dc47d056900be2b488cb080e23aa00fc4971209006e17c8de8802722e418288a4800f1ce413d80070556028c0068323011e32e2003c0070102385404b4007800e04f40438cc6800f025416e83e1003e08140178007012a05b404b847d074a05941ce801b05160ec419c80d5053e004c01d841d007205d45e8403b82a6089445c402f84f60c2c67e854b1b7e01440998c170bae0b5c025823b0135007e00f802f0076037413d82f31c2a028a01dc27b005e0bcc01d82d503963c24205403b803e09ec01782f319720c24655809500960e2c224402f803e09ec1028221043e01bc01d80df012605ec02581d504760aa4157802f064203a46df403b84f615742ac801f0076026402680dd0646012c03f8c90809b157400f8559013205ac03e804c81330e642dd404d84f6007c04e403b803e0134043803b198e0cd2026c03b003e01f470f81b702fa014201dc3090442087c037814d047609ec00f804d01ba00ea026c3090442087c037814d0476007c0268334803f025416b81d9027a007c19c400781320b6c205813d000d026616c8099012a041c31f409981ba001a04ac27b012a321c13d80950556051c157820f021902560a08099021a09ec04a8e090395026604a8e09000d025618481551b7d024e10980ea809f3c3c02740918e961d646c4404f892615d47478cbd1cba02441ef83b51e26024c07b8353055a02ac760821b13ed00f636f86e318ea1d2c6c4402b8652018a001c01f000600ac1a4847e805700ac001800d0dc900ae77780030905006e00f800304e2003400d8141009a04641c98360803f000c00f800d098e073423c400386760254027802b001a134c00185b50b5e0db2001c26f001a007c74680951dda124c00a802b009e134c089831d19960c9c0508003091208f430282870d9600f422980b515962bfc5a183c11a7604ac47588ed11521a04327856f0a8e10da04ac04f0056003426f404f801a007c1d28eef0676124c63d8355002900ae006809503c6013c015831d01f50256027800d003e02642498015012a027c05b83a5045a09d205bc00d050d027e0278c7a8133013c1af409598f611c2044c287024d013e249801f08f23d040068b29050e16d42d7804f001a0bac158828680eb007c19b406b8712248a01cc49306860052014c3010049009e16c801f06020ce4028845702ce009c0ec827b027a0bcc66384ac804f0c0416c8051003e0ce422b81390635001e00f8301000d007e781833b04e201ac0068273003e009c0148039063a00540f184b8807300a4006827304e2007c013806b00723804033c287002900e6139800d04e2007c0138039035a09bc05b81eb00d603ec5d78eef0226054c47d88df01fe019a014c039003e06b405b802904de3b9c1ce83e906320ac41b8821f04420d1403a406b803e076400f8039001a09cc138802704de02240358eb907cd02260d7863f038601da035c57304e602541d983ab027e3bc2032c5df033501862f5828e80a30cc40068332808310ac161402980a209cc1388041001a007c013803900c205040d780291c010186028800d00350146028800d0dca0c740068273003e1b3403285ad06321212028c041003e0504030831916521212020c00d003e18fc2db81db04e609c4093802780d6124c013863e803f09cc00f853d008207a416f8321064e3a9417682f10ba617642ef80f502e21c140a8404185be05e201cc27104e618642158039003e14f476280410716111a020c61904e609c4215803905be05c42e9801f0a7a0c8419381e905d900e613882730856003431f85ad0b6600e4020804f86da0cca020c0fb007309cc138842b0c7e) (ReplayFast.packedGroup 6 0x337c0058497006200864638369118100160f18015000a235c2f6856b0042002c30688908043005400288d71ad61d1463a803d043a1d3468c859d05c2011c46b8f4311a60da464188d90746144c2284005802a0014039860d007a015c2bd88a7091e016c23a88d3093203cc03e8021001500f645d8ce30eae199c70688d0800b00542478df10e8a31d445380610016188c3268ce311760c1c2ce8025000a253402f8af31c862fbc00e84970092234c01e836911ae108446c40698be217bc4684031843a015200fc59f00610026004801e80cf01a400f400f8b3e003a003c007003d009e013801e80b3033400f40118022007a02bc363003d000e001801e80ab090400f4017802e007a028c0b3003d01364a4801e80973c5c00f40498626007a023c2cb003d010e2c5801e807b15c400f4031803e00f402180311e1e3a5c1b488bf1da217a44634031917e00c47878e968063159c2bd8f0f119600541fe8c7b06d21864725848b056a052c463874d0e961d3c45d871b0dc61a5c22a82fd030612a425580310216074c1a380bd1189010e00088cc807f0b9c01f403d8002233400f88c10ace00f43058497002a22fc2488e490e8a31d4666849308fe17442eb88c1117e0fe42f78aa306ba19dc15e8b96807b007c00e80018002113a01cc12f0fd5007e00f833b11ed007e19d801f091617bc4cb80391246007c306849f015a122c2f7803d1a22085c3298e471b7621ac46d836904a6240a01fc2830c320ff420b8cf5045200fa01cc0391ce221ba01cc01f093e188c22d830b0cc615746c788db072a0a4c39d82fd0d6a068201bc3f90c2500d6766830105b2025c784800c805b124c0278042801b003419c401f89220cec09385ef00aa248c00f860d005a36ec03780ad11920c0c2c489970cb500b602a892311b609e401688c9060a162445a872d0e8a31d40568658805b03fc17e8307116a15bc396867d0e960b2435b80510bf2072448a85f700f200d448d8f471205007e19d812700aa17bc437801f1042236a00fc9231b76085c3ab866712b222d2006c051063a003400f815b02ba00dc0168108806f0c74006801f02ba000c67c8036805b0c74016401f801a0c7400f82dd1652124c12f401f808e000c185831d0606003400f833b004a096c01c8177009611fa01ccdc51652019c1ea83a5007217ec0ba8b8117a210b403589070ace134200fc00d06420c747778049004a09a459480030612153432084490072007c02c81751a8901265948088806f083401b4047801a00142698eef02b500b63a4836f00e20c844394023808e01243d58c090f2d00861b2852a800b0c74002804d0cc10016001833b000a008408f8baf090d008619d8127000a0c9c18e800d032e0c4407d824b00d612ac25284050046090c0d5825b05ee02bc2bb83cf07460a8a002c3fd090e0c040168eef00420cec02b8015105a09bc193800d022602b40028287029211241c5806c80af0cec777800d00061efc0818113003a02b2016c3fd090e000c641802108f203bc00682e906763a8471280830f7e0a1c02b83a305c100861fe8327063a003403a802d0c32008401a84470c7e17dc1c782150a8a140c280836718f606f40e281a280fb03944ae407b850a03ec41680ff09262de2034c57300d20fac6f08e1100163c3c49f8d81052101be16c830100a100ae24f8ed0801701f4015801511c2122c03d807f11da002c471857b1f421d3c34b874518ea1d2c35b86e30e9a1c6c2b3877f0efa01bc6758ce3119e095c63d814b05fa03c40d085f90306061c0d382cd095612a414d85a700620e04113814e80ff00ac00a807b11c23e843a5830b0cc634742ae88e71b1e095c7a38e7b11c501ee47088e91d1a23b403d874518ea338c05888bc80fb17bc470406f9146193400e802711d2338c3ab866700dd00ae470807d0e961d143a786b718ea1a5c03f88e900aa23b47728ce3060622f445188cf026a087447082570056119c249846f08da238c0368f4709023c4c4738e41034500ae47082dd034a00ac454810105fe12440788f5905e901fe03e874518ea3a344768ce30e3e22f203ec8e100f71cb4454406f814e238202ac30b1271007e00f886e80030c2c37a8bd9009a2e0c30d86150c3a00041e281b11b9e12540ce893b00dd0006026861500aa00340004055809a18745d785d90c36185402a8d8f05da01bc581893b16da124c37240558aba198a026c61508f20f4c026830106160c5c30e8baf00aa01f45ec807a80fb1bec30a861d0cbe24ec0428b8307ea0a1a03dc317009a18745d780550616186c037c06f07910156185861b1b5a0ca45ec805480df3274011406189320fea02ac1eb004501361858da6801f230445f88cd04c22322000c0550002013443740019e1e003c02a88f711de00042b38d8d17b223d445f82a507960662007c00f00aa018403d8f0f00de0974456407b99ca240a037cbd9118101861858b8309220c2c68e842317b2373c0f18df10e9a1d2c68c86e3011a093202ac58d1b45010623386190312372c0d981b5005610040c980410c7e0e3c08b85311ae1012e652807b16d9007600e801f009623ec2f285670c861d2c38186b70dc61d3468c84ef11be081413d8dbb119a3e8c48f87db120e099c07c8f2e8097124447d401d803a007c1f2804b0af617942b3848f0922))) (q (ReplayFast.packedGroup 4 0x1d3c34b874b0dc60042009c1a9001d004600a848f000623ec129801b1cd2241a007c8fb000f0bf42fc400580020c0400181bf0049000e00c802f002a00ac0028dbb0c9a17bc00880031ac2003a001c005004e004400a802b000a0bdc326822d0006001c021809700a20dea003c4710c42025c01d8c688007001c0018dbb009a05940f68065039e0712008c5ef002a00ac0028dbb04f61834102864d01161f6c00e8011001612642c38091004608dc38187570cce392c6e8854f114a22dc00988b30ede077c15f86f706b200e406840118022012a00cc029000b001400a80330e8a31d417e85f10c1a338c00c82c71a22194c2c3800b002a00c4019874b0dc6008412988be803300f41818015000a00cc3a28c7519c609e43a586b70e9a354417e802b092e12640058019114a230400f8011118a014c197856d11960b2428880590c7d006600a8499001600f4328800500661d2c35b874d1a3208741a780191b920fdc23f803f00aa167430682fd07463d2422883570a26337447982b7034100fe00a8499001615d41a740198932002c18180fb043a125c13c80330e961adc3268055003a011c00c8901007e03ca023c2fd008e0da445688ff048e23ba023c2fd122623d412388b2807b005400280330e8a31d4671860d005617c44cf86571b36) (q (ReplayFast.packedGroup 3 0x34034806305ee10d43a28c75001e234c005cba3009e002a006c2d9060201dc022800d03a20632007c003000a0174020400580063c3c00180090ace001447d8919120e17bc1e184cf07f21d14309803511bd00160018009006a001446888f30c1a0cf413c874b1a42219a003c30300f5001600180090ace0f0c3a28c75092200d4772830300f6234c5d1802d0015000e0008003000a237c45c8c810e961adc00381c704f2003a003c0050006237c45c8c810e961adc13c85f1002a123c0088013123223ec2778007124a089c00b8f5f1d7e14440548cd08027237c45c8c810e961adc13c80128023000c46f88b91902) (ReplayFast.packedGroup 2 0x33b0002000c002801d00cd001600280030012003c006806900c60bdc21a8745000e23ec48388df092235ec01b400780060024002800d00d2018c17b84350e8a31d40078011000e002c47740078922000c00480070b2500460018009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21333 : (runProg 6 (evenMask 217) (s21333,get4 s21333 0) p21333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h62 h64 h78 h86 h91 h93 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s21333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4290,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z6146,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2125 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z171 68),Z4683,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6554,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R (R u109 Z2344 109) u111 111) u125 125),Z3385⟩,⟨⟨Z464,(R Z5024 u15 15),Z464,Z464⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6957,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,Z2645,Z3776⟩,⟨⟨(R u14 Z672 14),(R Z5708 u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u4 Z1834 4),(R (R Z7201 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2817 53),(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4542,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R (R Z6229 u64 64) u128 128),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2162,(R (R Z7672 u64 64) u128 128),Z2162,Z2162⟩,(R Z3050 u91 91)⟩,⟨⟨(R Z251 u38 38),Z4727,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1329,(R (R Z6686 u64 64) u128 128),Z1329,Z1329⟩,Z2455,Z3527⟩,⟨⟨(R u4 Z548 4),(R Z5051 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1637 96),(R (R Z7015 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2678,Z3823⟩,⟨⟨(R Z756 u111 111),Z5798,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u102 Z1963 102),(R (R Z7342 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2878,(R Z4109 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4574 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,Z6310,Z1155,Z1155⟩,⟨Z2225,(R (R Z7762 u64 64) u128 128),Z2225,Z2225⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z345 4),(R Z4928 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1358 27),(R (R Z6778 u64 64) u128 128),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2498,Z3613⟩,⟨⟨(R u68 Z587 68),(R Z5182 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),Z7078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2713,Z3866⟩,⟨⟨(R u65 Z849 65),Z5867,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1986,(R (R Z7467 u64 64) u128 128),Z1986,Z1986⟩,(R Z2910 u128 128),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4611,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1198,Z6410,Z1198,Z1198⟩,⟨Z2267,(R (R Z7836 u64 64) u128 128),Z2267,Z2267⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z387,(R (R Z5002 u15 15) u106 106),Z387,Z387⟩,⟨(R Z1444 u91 91),(R Z6866 u111 111),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2581,Z3708⟩,⟨⟨(R u14 Z656 14),Z5309,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1789,Z7133,Z1789,Z1789⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z3934 u106 106)⟩,⟨⟨Z940,Z6034,Z940,Z940⟩,⟨(R u102 Z2059 102),(R (R Z7521 u64 64) u128 128),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R u121 Z2945 121) u125 125),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4301,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z6162,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2138,Z7597,Z2138,Z2138⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z176 1),Z4694,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1300,(R (R Z6598 u64 64) u128 128),Z1300,Z1300⟩,Z2348,Z3417⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5036 u15 15),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z6970 u64 64) u128 128),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,Z2660,Z3783⟩,⟨⟨Z732,Z5740,Z732,Z732⟩,⟨(R u68 Z1848 68),Z7225,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2821 53),(R Z4085 u15 15)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4553 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z6250,Z1090,Z1090⟩,⟨Z2194,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2194,Z2194⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z303 u15 15),(R (R Z4910 u15 15) u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1336,(R (R Z6710 u64 64) u128 128),Z1336,Z1336⟩,Z2461,Z3540⟩,⟨⟨(R u4 Z557 4),(R Z5081 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1644 96),(R (R Z7033 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2692,Z3829⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5811,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u102 Z1968 102),(R (R Z7391 u64 64) u128 128),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2885 u64 64),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4580 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z6330,Z1161,Z1161⟩,⟨(R Z2237 u111 111),(R (R Z7768 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z352 4),(R Z4933 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z6789,Z1394,Z1394⟩,(R (R Z2504 u111 111) u128 128),Z3637⟩,⟨⟨Z595,Z5201,Z595,Z595⟩,⟨Z1720,(R (R Z7094 u64 64) u128 128),Z1720,Z1720⟩,Z2717,Z3875⟩,⟨⟨Z882,Z5970,Z882,Z882⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z7473 u64 64) u128 128),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,(R u57 Z2928 57),(R Z4173 u86 86)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4651,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R (R Z6446 u64 64) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2276,(R (R Z7845 u64 64) u128 128),Z2276,Z2276⟩,Z3337⟩,⟨⟨(R u65 Z418 65),(R Z5008 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1481 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2602,Z3719⟩,⟨⟨(R u14 Z660 14),Z5397,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1808,Z7146,Z1808,Z1808⟩,(R u53 Z2757 53),Z3958⟩,⟨⟨(R Z967 u91 91),Z6078,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z2068 102),(R (R Z7538 u64 64) u128 128),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z2949 57),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z6178,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2147,(R (R Z7632 u64 64) u128 128),Z2147,Z2147⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z202 65),Z4708,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1311,(R Z6642 u111 111),Z1311,Z1311⟩,(R u62 (R u14 Z2367 14) 62),Z3427⟩,⟨⟨Z523,(R Z5041 u15 15),Z523,Z523⟩,⟨(R u96 Z1589 96),(R (R Z6981 u64 64) u128 128),(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2666,Z3789⟩,⟨⟨Z737,(R Z5754 u106 106),Z737,Z737⟩,⟨(R u68 Z1857 68),(R (R Z7256 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2836 117),(R Z4097 u15 15)⟩⟩,⟨⟨⟨Z35,(R Z4562 u106 106),Z35,Z35⟩,⟨Z1101,Z6274,Z1101,Z1101⟩,⟨Z2204,(R (R Z7729 u64 64) u128 128),Z2204,Z2204⟩,Z3093⟩,⟨⟨Z328,(R (R Z4915 u15 15) u86 86),Z328,Z328⟩,⟨Z1340,Z6733,Z1340,Z1340⟩,Z2469,Z3550⟩,⟨⟨(R u4 Z564 4),(R (R Z5153 u86 86) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7040,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2701,Z3837⟩,⟨⟨(R u96 Z794 96),Z5843,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z7410 u64 64) u128 128),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,Z2897,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4596,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1177,(R (R Z6346 u64 64) u128 128),Z1177,Z1177⟩,⟨(R Z2241 u111 111),(R (R Z7796 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3231⟩,⟨⟨(R u68 Z366 68),(R (R Z4942 u15 15) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1409,Z6809,Z1409,Z1409⟩,(R u57 (R u53 Z2518 53) 57),Z3644⟩,⟨⟨(R u93 Z639 93),(R Z5274 u106 106),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨(R u102 Z1744 102),Z7099,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u53 Z2726 53),Z3879⟩,⟨⟨Z905,Z5994,Z905,Z905⟩,⟨(R Z2028 u111 111),(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2933 121),(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4663,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1226 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2289 u106 106),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R (R Z5014 u15 15) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6899,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2609,Z3732⟩,⟨⟨(R u14 Z664 14),Z5402,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1816,(R Z7155 u111 111),Z1816,Z1816⟩,(R u117 Z2780 117),(R (R Z4050 u15 15) u86 86)⟩,⟨⟨(R u4 Z973 4),Z6102,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2073,(R (R Z7566 u64 64) u128 128),Z2073,Z2073⟩,(R u62 (R u57 Z2953 57) 62),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4537,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),Z6198,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2158,(R (R Z7651 u64 64) u128 128),Z2158,Z2158⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z213 65),Z4718,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1317,Z6666,Z1317,Z1317⟩,Z2409,Z3471⟩,⟨⟨Z541,(R Z5046 u15 15),Z541,Z541⟩,⟨Z1599,(R (R Z7000 u64 64) u128 128),Z1599,Z1599⟩,Z2670,Z3799⟩,⟨⟨Z748,(R Z5785 u106 106),Z748,Z748⟩,⟨(R u68 Z1863 68),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2846 117),(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4567 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,(R (R Z6290 u64 64) u128 128),Z1135,Z1135⟩,⟨Z2215,(R Z7745 u111 111),Z2215,Z2215⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z335 4),(R (R Z4920 u15 15) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1347 27),Z6744,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R Z2480 u64 64),Z3568⟩,⟨⟨(R u68 Z580 68),(R Z5175 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7058,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2706,Z3858⟩,⟨⟨(R u1 Z814 1),Z5856,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1976 102),(R (R Z7452 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2906 u128 128),(R Z4153 u86 86)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4605,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1181,Z6362,Z1181,Z1181⟩,⟨Z2248,(R (R Z7822 u64 64) u128 128),Z2248,Z2248⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u68 Z373 68),(R Z4947 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1433 96),(R Z6845 u111 111),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3691⟩,⟨⟨(R u109 (R u93 Z645 93) 109),Z5297,(R u109 (R u93 Z645 93) 109),(R u109 (R u93 Z645 93) 109)⟩,⟨Z1771,Z7118,Z1771,Z1771⟩,(R u117 Z2741 117),Z3883⟩,⟨⟨(R Z915 u86 86),Z6014,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2052 u38 38),Z7492,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2938 121),Z4217⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4677,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6526,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2293,Z3373⟩,⟨⟨Z440,(R (R Z5018 u15 15) u106 106),Z440,Z440⟩,⟨(R u14 Z1517 14),(R (R Z6931 u64 64) u128 128),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2623,Z3759⟩,⟨⟨(R u14 Z668 14),Z5407,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u4 Z1827 4),(R (R Z7169 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2807 53),(R Z4056 u15 15)⟩,⟨⟨(R u4 Z982 4),Z6126,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2086 57),Z7578,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2976 121),Z4277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4291,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z6150,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7588,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z172 68),Z4689,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6562,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),Z3386⟩,⟨⟨(R Z487 u78 78),(R Z5025 u15 15),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1553,(R (R Z6958 u64 64) u128 128),Z1553,Z1553⟩,Z2649,Z3778⟩,⟨⟨(R u14 Z675 14),Z5718,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u4 Z1836 4),Z7202,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2818 53),(R (R Z4081 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z6230 u64 64) u128 128),Z1082,Z1082⟩,⟨Z2189,(R (R Z7677 u64 64) u128 128),Z2189,Z2189⟩,Z3052⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4728,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1330,(R (R Z6697 u64 64) u128 128),Z1330,Z1330⟩,Z2456,Z3531⟩,⟨⟨(R u4 Z551 4),(R Z5053 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1638 96),(R (R Z7021 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2679,Z3826⟩,⟨⟨(R Z757 u111 111),Z5799,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u102 Z1964 102),(R (R Z7352 u64 64) u128 128),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z2880 u64 64),(R Z4110 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4577 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,Z6318,Z1156,Z1156⟩,⟨Z2230,(R (R Z7765 u64 64) u128 128),Z2230,Z2230⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z346 4),(R Z4930 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1363 27),Z6781,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R (R Z2501 u111 111) u128 128),Z3620⟩,⟨⟨(R u68 Z589 68),(R Z5183 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R (R Z7081 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2714,Z3868⟩,⟨⟨(R u65 Z851 65),Z5958,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1995,Z7468,Z1995,Z1995⟩,(R Z2911 u128 128),(R Z4168 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4612,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),Z6413,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2268,(R (R Z7839 u64 64) u128 128),Z2268,Z2268⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5003 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1474 93),Z6867,(R u93 Z1474 93),(R u93 Z1474 93)⟩,Z2582,Z3710⟩,⟨⟨(R u14 Z657 14),Z5311,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1799,(R (R Z7136 u64 64) u128 128),Z1799,Z1799⟩,Z2753,(R Z3935 u106 106)⟩,⟨⟨Z956,Z6046,Z956,Z956⟩,⟨Z2064,Z7522,Z2064,Z2064⟩,Z2946,Z4237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4302,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2140,Z7601,Z2140,Z2140⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z181 1),Z4696,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1302,(R (R Z6626 u64 64) u128 128),Z1302,Z1302⟩,(R u62 Z2360 62),Z3422⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5037 u15 15),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6976,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,Z2661,Z3784⟩,⟨⟨Z733,Z5743,Z733,Z733⟩,⟨(R u68 Z1851 68),(R (R Z7226 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2833 117),(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4554 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z6254,Z1093,Z1093⟩,⟨Z2195,(R (R Z7687 u64 64) u128 128),Z2195,Z2195⟩,(R Z3075 u64 64)⟩,⟨⟨Z317,(R (R (R Z4911 u15 15) u86 86) u106 106),Z317,Z317⟩,⟨Z1337,Z6716,Z1337,Z1337⟩,Z2463,Z3545⟩,⟨⟨(R u4 Z560 4),(R Z5082 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1646 96),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2693,Z3830⟩,⟨⟨(R u96 Z790 96),Z5838,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u102 Z1969 102),(R (R Z7394 u64 64) u128 128),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2891,(R Z4119 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4585 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1165,Z6334,Z1165,Z1165⟩,⟨(R Z2238 u111 111),(R (R Z7790 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u4 Z353 4),(R Z4934 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1396 27),(R (R Z6792 u64 64) u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2505 u111 111) u128 128),Z3639⟩,⟨⟨Z599,Z5202,Z599,Z599⟩,⟨(R Z1734 u38 38),Z7096,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u53 Z2721 53),Z3876⟩,⟨⟨Z885,Z5974,Z885,Z885⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z7478 u64 64) u128 128),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,(R (R u57 Z2929 57) u61 61),(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4656,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1213 96),Z6450,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2278,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2278,Z2278⟩,Z3341⟩,⟨⟨(R u65 Z421 65),(R Z5009 u15 15),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1487 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2606,Z3725⟩,⟨⟨(R u14 Z661 14),Z5398,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1813,Z7148,Z1813,Z1813⟩,(R u62 (R u53 Z2758 53) 62),Z3963⟩,⟨⟨(R Z968 u91 91),Z6082,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z2070 102),Z7550,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z2950 57),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4513 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),Z6186,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2149,(R (R Z7642 u64 64) u128 128),Z2149,Z2149⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z206 65),Z4710,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1312,(R (R Z6650 u64 64) u128 128),Z1312,Z1312⟩,(R u109 (R u102 Z2376 102) 109),Z3428⟩,⟨⟨Z526,(R Z5042 u15 15),Z526,Z526⟩,⟨(R u93 Z1593 93),Z6990,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2667,Z3793⟩,⟨⟨Z742,(R Z5770 u106 106),Z742,Z742⟩,⟨(R u68 Z1859 68),(R (R Z7264 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2843 117),(R Z4098 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4563 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,Z6278,Z1102,Z1102⟩,⟨Z2207,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2207,Z2207⟩,Z3094⟩,⟨⟨Z329,(R (R Z4916 u15 15) u86 86),Z329,Z329⟩,⟨(R u27 Z1342 27),Z6737,(R u27 Z1342 27),(R u27 Z1342 27)⟩,Z2472,Z3563⟩,⟨⟨(R u4 Z566 4),(R Z5172 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7042,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2703,Z3839⟩,⟨⟨(R u96 Z803 96),Z5844,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z7433 u64 64) u128 128),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,Z2898,(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4599,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1178,Z6350,Z1178,Z1178⟩,⟨Z2242,(R (R Z7807 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4943 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),(R (R Z6828 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 (R u53 Z2524 53) 57),Z3645⟩,⟨⟨(R u109 Z640 109),Z5292,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u102 Z1750 102),(R (R Z7106 u64 64) u128 128),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R (R u53 Z2736 53) u61 61),Z3880⟩,⟨⟨(R Z911 u86 86),Z6002,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7488 u64 64) u128 128),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,(R u121 Z2934 121),Z4190⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4664,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),Z6494,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2290 u106 106),Z3355⟩,⟨⟨(R u65 Z428 65),(R (R Z5015 u15 15) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z6900 u64 64) u128 128),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2610,Z3754⟩,⟨⟨(R u14 Z665 14),Z5403,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1818,Z7156,Z1818,Z1818⟩,(R u117 (R u102 Z2782 102) 117),(R (R Z4051 u15 15) u86 86)⟩,⟨⟨(R u4 Z976 4),Z6106,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2076,Z7569,Z2076,Z2076⟩,(R u57 Z2955 57),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4538,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),Z6206,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2159,Z7656,Z2159,Z2159⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z218 65),Z4720,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1325,(R (R Z6670 u64 64) u128 128),Z1325,Z1325⟩,Z2418,Z3491⟩,⟨⟨(R Z543 u91 91),(R Z5047 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1633 96),Z7005,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2671,Z3800⟩,⟨⟨(R Z753 u111 111),(R Z5787 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1864 68),(R (R Z7292 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2847 117),(R Z4105 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4569 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z6294,Z1137,Z1137⟩,⟨Z2219,(R (R Z7747 u64 64) u128 128),Z2219,Z2219⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z339 4),(R Z4921 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1349 27),(R (R Z6747 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2491,Z3570⟩,⟨⟨(R u68 Z581 68),(R Z5177 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R (R Z7067 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2707,Z3859⟩,⟨⟨(R u65 Z840 65),Z5859,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R (R Z7460 u64 64) u128 128),Z1977,Z1977⟩,(R Z2907 u128 128),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4606,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1182,Z6366,Z1182,Z1182⟩,⟨Z2254,(R (R Z7829 u64 64) u128 128),Z2254,Z2254⟩,(R Z3237 u61 61)⟩,⟨⟨(R u68 Z377 68),(R Z4948 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1436,(R (R Z6847 u64 64) u128 128),Z1436,Z1436⟩,(R u121 (R u117 Z2551 117) 121),Z3692⟩,⟨⟨(R u14 Z653 14),Z5302,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1782,Z7119,Z1782,Z1782⟩,(R u117 Z2742 117),Z3884⟩,⟨⟨(R Z916 u86 86),(R Z6018 u111 111),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z2053 u38 38),(R (R Z7500 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u121 Z2942 121),Z4228⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4678,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2294 u106 106),Z3375⟩,⟨⟨(R u14 Z452 14),(R (R Z5020 u15 15) u106 106),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u62 Z1518 62),Z6934,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2634,Z3762⟩,⟨⟨(R u14 Z669 14),Z5411,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u4 Z1828 4),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2808 53),(R Z4058 u15 15)⟩,⟨⟨(R u4 Z984 4),Z6130,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2097 57),Z7579,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2981 121),Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4294,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z999 68),Z6154,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7589,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z173 68),Z4690,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1288,(R (R Z6566 u64 64) u128 128),Z1288,Z1288⟩,(R (R u109 (R Z2346 u101 101) 109) u125 125),Z3390⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5026 u15 15),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1571 27),Z6967,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2658,Z3780⟩,⟨⟨(R u14 Z676 14),Z5719,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u4 Z1837 4),Z7205,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2819 53),(R (R Z4082 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4549,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,Z6234,Z1087,Z1087⟩,⟨Z2190,(R (R Z7681 u64 64) u128 128),Z2190,Z2190⟩,Z3072⟩,⟨⟨Z281,(R (R Z4904 u15 15) u86 86),Z281,Z281⟩,⟨Z1334,(R Z6702 u111 111),Z1334,Z1334⟩,Z2458,Z3534⟩,⟨⟨(R u4 Z554 4),(R Z5055 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1640 96),(R (R Z7026 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2684,Z3827⟩,⟨⟨Z758,Z5801,Z758,Z758⟩,⟨(R u102 Z1965 102),(R (R Z7361 u64 64) u128 128),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R Z2881 u64 64),(R Z4112 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4578 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,Z6322,Z1158,Z1158⟩,⟨Z2235,(R Z7766 u111 111),Z2235,Z2235⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4931 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1365 27),Z6783,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2502 u111 111),Z3633⟩,⟨⟨(R u68 Z590 68),(R Z5186 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1706 u101 101),Z7082,(R Z1706 u101 101),(R Z1706 u101 101)⟩,Z2715,Z3873⟩,⟨⟨Z859,Z5962,Z859,Z859⟩,⟨Z2009,(R Z7471 u111 111),Z2009,Z2009⟩,(R u57 Z2914 57),(R Z4169 u86 86)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4617,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,Z6422,Z1205,Z1205⟩,⟨Z2273,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2273,Z2273⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z5005 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1476 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2585,Z3712⟩,⟨⟨(R u14 Z658 14),(R Z5378 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1802,(R (R Z7144 u64 64) u128 128),Z1802,Z1802⟩,(R u53 Z2754 53),Z3938⟩,⟨⟨(R Z964 u91 91),Z6062,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2065,(R Z7528 u111 111),Z2065,Z2065⟩,(R u62 (R u57 Z2947 57) 62),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4303,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2141,Z7603,Z2141,Z2141⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u1 Z182 1),Z4698,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1305,Z6630,Z1305,Z1305⟩,(R u14 Z2361 14),Z3424⟩,⟨⟨Z493,(R Z5038 u15 15),Z493,Z493⟩,⟨(R u96 Z1587 96),Z6978,(R u96 Z1587 96),(R u96 Z1587 96)⟩,Z2662,Z3786⟩,⟨⟨Z734,Z5744,Z734,Z734⟩,⟨(R u68 Z1853 68),(R (R Z7237 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2834 117),(R Z4095 u15 15)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4555 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z6266,Z1097,Z1097⟩,⟨Z2196,(R (R Z7696 u64 64) u128 128),Z2196,Z2196⟩,Z3086⟩,⟨⟨Z321,(R (R Z4912 u15 15) u86 86),Z321,Z321⟩,⟨Z1338,Z6719,Z1338,Z1338⟩,Z2465,Z3546⟩,⟨⟨(R u4 Z561 4),(R Z5083 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1649 96),(R (R Z7036 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2694,Z3833⟩,⟨⟨(R u96 Z792 96),Z5839,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u102 Z1970 102),(R (R Z7397 u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2892,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4586 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1172,(R Z6338 u111 111),Z1172,Z1172⟩,⟨Z2239,(R (R Z7793 u64 64) u128 128),Z2239,Z2239⟩,Z3211⟩,⟨⟨(R u68 Z361 68),(R Z4936 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1397 27),Z6793,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2506 u128 128),Z3641⟩,⟨⟨(R u93 Z637 93),Z5207,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1735 u38 38),Z7097,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u53 Z2722 53),Z3877⟩,⟨⟨Z887,Z5986,Z887,Z887⟩,⟨(R Z2026 u101 101),(R (R Z7482 u64 64) u128 128),(R Z2026 u101 101),(R Z2026 u101 101)⟩,(R u121 Z2930 121),(R Z4177 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4658,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1216 96),Z6454,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2285,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2285,Z2285⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5011 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R (R Z6882 u64 64) u111 111) u128 128),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2607,Z3727⟩,⟨⟨(R u14 Z662 14),Z5399,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1814,Z7150,Z1814,Z1814⟩,(R u53 Z2760 53),Z3970⟩,⟨⟨(R Z969 u91 91),(R Z6090 u111 111),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z2071 102),(R (R Z7563 u64 64) u128 128),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u62 (R u57 Z2951 57) 62),Z4249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4514 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z6190,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2151,Z7644,Z2151,Z2151⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z207 65),Z4712,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,Z6654,Z1313,Z1313⟩,Z2406,Z3430⟩,⟨⟨Z532,(R Z5043 u15 15),Z532,Z532⟩,⟨(R u93 Z1594 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2668,Z3795⟩,⟨⟨Z743,(R Z5773 u106 106),Z743,Z743⟩,⟨(R u68 Z1860 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2844 117),(R Z4102 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4564 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,(R Z6282 u111 111),Z1129,Z1129⟩,⟨Z2212,(R (R Z7732 u64 64) u128 128),Z2212,Z2212⟩,Z3098⟩,⟨⟨Z330,(R (R Z4917 u15 15) u86 86),Z330,Z330⟩,⟨(R u27 Z1343 27),Z6738,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R Z2475 u64 64),Z3564⟩,⟨⟨(R u68 Z574 68),(R Z5173 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7044,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2704,Z3841⟩,⟨⟨(R u96 Z804 96),Z5847,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z7443 u64 64) u128 128),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,Z2901,(R (R Z4149 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4600,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1179,Z6354,Z1179,Z1179⟩,⟨Z2243,(R (R Z7814 u64 64) u128 128),Z2243,Z2243⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z4945 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1431 96),(R (R Z6838 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3647⟩,⟨⟨(R u109 (R u93 Z641 93) 109),Z5294,(R u109 (R u93 Z641 93) 109),(R u109 (R u93 Z641 93) 109)⟩,⟨(R Z1762 u106 106),Z7108,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2737 117),Z3881⟩,⟨⟨(R Z913 u86 86),Z6006,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2030,Z7490,Z2030,Z2030⟩,(R u121 Z2936 121),(R Z4213 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4670,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1231 u86 86),Z6498,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R Z2291 u106 106),Z3357⟩,⟨⟨(R u65 Z430 65),(R (R Z5016 u15 15) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6910,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2611,Z3756⟩,⟨⟨(R u14 Z666 14),Z5404,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u4 Z1822 4),(R (R Z7157 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u102 Z2785 102) 117),(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u4 Z978 4),Z6110,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2081,Z7574,Z2081,Z2081⟩,(R u57 Z2956 57),(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z6214,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z2160,(R (R Z7659 u64 64) u128 128),Z2160,Z2160⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z225 u101 101),Z4725,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨Z1326,(R Z6678 u111 111),Z1326,Z1326⟩,(R (R Z2423 u15 15) u45 45),Z3496⟩,⟨⟨(R Z544 u91 91),(R Z5048 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1634 96),Z7007,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2674,Z3801⟩,⟨⟨(R Z754 u111 111),Z5796,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u102 Z1961 102),(R (R Z7306 u64 64) u128 128),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u117 Z2848 117),(R Z4106 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4570 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,Z6298,Z1146,Z1146⟩,⟨Z2223,(R (R Z7753 u64 64) u128 128),Z2223,Z2223⟩,Z3102⟩,⟨⟨(R u4 Z340 4),(R Z4926 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1353 27),Z6749,(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2493,Z3575⟩,⟨⟨(R u68 Z583 68),(R Z5178 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u1 Z1666 1),Z7071,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2709,Z3860⟩,⟨⟨(R u65 Z843 65),Z5861,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1982,Z7461,Z1982,Z1982⟩,Z2908,(R Z4162 u86 86)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4608,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1186,Z6394,Z1186,Z1186⟩,⟨Z2264,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2264,Z2264⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z378 68),(R Z4949 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1438 96),(R (R Z6855 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2560,Z3696⟩,⟨⟨(R u14 Z654 14),Z5303,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1787,Z7123,Z1787,Z1787⟩,(R u117 Z2745 117),Z3885⟩,⟨⟨Z917,Z6022,Z917,Z917⟩,⟨(R Z2056 u38 38),(R (R Z7511 u64 64) u128 128),(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z2943 121),Z4230⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4681,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z6534,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u109 Z2328 109),Z3382⟩,⟨⟨(R u14 Z453 14),(R Z5022 u15 15),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z6940,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,Z2635,Z3763⟩,⟨⟨(R u14 Z670 14),Z5414,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u4 Z1831 4),(R (R Z7172 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2809 53),(R Z4077 u15 15)⟩,⟨⟨(R u4 Z986 4),Z6134,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7580,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R Z2998 u106 106) u126 126),Z4286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4298,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z6158 u111 111),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2137,(R (R Z7596 u64 64) u128 128),Z2137,Z2137⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u68 Z174 68),Z4692,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1299,Z6594,Z1299,Z1299⟩,(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),Z3413⟩,⟨⟨(R Z490 u106 106),(R Z5028 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z6969,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2659,Z3782⟩,⟨⟨(R u14 Z677 14),Z5720,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u4 Z1838 4),(R (R Z7214 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2820 53),(R (R Z4084 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6238,Z1088,Z1088⟩,⟨Z2191,(R (R Z7684 u64 64) u128 128),Z2191,Z2191⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z4905 u15 15) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1335,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1335,Z1335⟩,Z2459,Z3539⟩,⟨⟨(R u4 Z555 4),(R Z5072 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1643 96),(R (R Z7030 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2690,Z3828⟩,⟨⟨(R u14 Z773 14),Z5807,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u102 Z1966 102),(R (R Z7387 u64 64) u128 128),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2883 u64 64),(R Z4117 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4579 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,Z6326,Z1160,Z1160⟩,⟨(R Z2236 u111 111),(R (R (R Z7767 u64 64) u111 111) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z4932 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1367 27),Z6787,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R (R Z2503 u111 111) u128 128),Z3635⟩,⟨⟨(R u68 Z592 68),(R Z5189 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,Z7085,Z1712,Z1712⟩,Z2716,Z3874⟩,⟨⟨Z864,Z5966,Z864,Z864⟩,⟨Z2010,Z7472,Z2010,Z2010⟩,(R u57 Z2917 57),(R Z4170 u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4618,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1207 u32 32),Z6442,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,(R (R Z7842 u64 64) u128 128),Z2274,Z2274⟩,Z3331⟩,⟨⟨(R u65 Z415 65),(R Z5007 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1479 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1479 93),(R u93 Z1479 93)⟩,Z2600,Z3713⟩,⟨⟨(R u14 Z659 14),(R Z5381 u106 106),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1805,Z7145,Z1805,Z1805⟩,(R u62 (R u53 Z2755 53) 62),Z3950⟩,⟨⟨Z966,Z6074,Z966,Z966⟩,⟨(R u102 Z2067 102),(R (R Z7530 u64 64) u128 128),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u57 Z2948 57),Z4241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z6174,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2145,(R (R Z7604 u64 64) u128 128),Z2145,Z2145⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z186 1),Z4706,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1310,Z6634,Z1310,Z1310⟩,(R u62 (R u14 Z2364 14) 62),Z3425⟩,⟨⟨(R Z515 u15 15),(R Z5039 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1588 96),Z6980,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2665,Z3787⟩,⟨⟨Z736,Z5747,Z736,Z736⟩,⟨(R u68 Z1854 68),(R (R Z7247 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2835 117),(R Z4096 u15 15)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4556 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z6270,Z1098,Z1098⟩,⟨Z2198,(R (R Z7704 u64 64) u128 128),Z2198,Z2198⟩,Z3092⟩,⟨⟨Z327,(R (R Z4914 u15 15) u86 86),Z327,Z327⟩,⟨Z1339,Z6725,Z1339,Z1339⟩,Z2467,Z3547⟩,⟨⟨(R u4 Z563 4),(R Z5139 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1653 96),Z7038,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2697,Z3835⟩,⟨⟨Z793,Z5840,Z793,Z793⟩,⟨(R u102 (R Z1971 u101 101) 102),Z7398,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2895,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4595,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1176,Z6342,Z1176,Z1176⟩,⟨(R Z2240 u111 111),(R (R (R Z7795 u64 64) u111 111) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3230⟩,⟨⟨(R u68 Z365 68),(R Z4941 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u27 Z1398 27),(R (R Z6805 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 (R u53 Z2512 53) 57),Z3642⟩,⟨⟨(R u109 Z638 109),Z5263,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1736,Z7098,Z1736,Z1736⟩,(R u53 Z2725 53),Z3878⟩,⟨⟨Z899,Z5990,Z899,Z899⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z7485 u64 64) u128 128),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R u121 Z2932 121),(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4662,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1217 96),Z6458,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2287,(R (R Z7851 u64 64) u128 128),Z2287,Z2287⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R Z5012 u15 15) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z6883 u64 64) u128 128),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2608,Z3729⟩,⟨⟨(R u14 Z663 14),Z5400,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1815,(R (R Z7151 u64 64) u128 128),Z1815,Z1815⟩,(R u62 (R u53 Z2762 53) 62),(R (R Z4049 u15 15) u86 86)⟩,⟨⟨Z970,(R (R Z6098 u64 64) u128 128),Z970,Z970⟩,⟨(R u102 Z2072 102),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u62 (R u57 Z2952 57) 62),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4520,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z6194,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2154,(R Z7649 u111 111),Z2154,Z2154⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z212 65),Z4717,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1315,(R Z6662 u111 111),Z1315,Z1315⟩,Z2407,Z3456⟩,⟨⟨(R Z540 u91 91),(R Z5044 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u93 Z1595 93),Z6999,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2669,Z3797⟩,⟨⟨Z745,(R Z5783 u106 106),Z745,Z745⟩,⟨(R u68 Z1862 68),(R (R Z7289 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2845 117),(R Z4103 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4566 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,Z6286,Z1134,Z1134⟩,⟨Z2214,(R (R Z7740 u64 64) u128 128),Z2214,Z2214⟩,(R Z3099 u128 128)⟩,⟨⟨Z332,(R (R Z4918 u15 15) u86 86),Z332,Z332⟩,⟨(R u27 Z1346 27),Z6740,(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R Z2477 u64 64),Z3566⟩,⟨⟨(R u68 Z577 68),(R Z5174 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z7052 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2705,Z3854⟩,⟨⟨(R Z806 u78 78),Z5851,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z7449,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2904,(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4604,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1180,Z6358,Z1180,Z1180⟩,⟨Z2245,(R (R Z7817 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4946 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1432 96),Z6844,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3651⟩,⟨⟨(R u109 (R u93 Z644 93) 109),Z5295,(R u109 (R u93 Z644 93) 109),(R u109 (R u93 Z644 93) 109)⟩,⟨Z1765,(R (R Z7117 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2738 117),Z3882⟩,⟨⟨Z914,Z6010,Z914,Z914⟩,⟨Z2038,Z7491,Z2038,Z2038⟩,(R u121 Z2937 121),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4674,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,Z6501,Z1235,Z1235⟩,(R Z2292 u106 106),Z3359⟩,⟨⟨(R u65 Z431 65),(R (R Z5017 u15 15) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1500,(R (R Z6916 u64 64) u128 128),Z1500,Z1500⟩,Z2613,Z3758⟩,⟨⟨(R u14 Z667 14),Z5405,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u4 Z1825 4),(R (R Z7162 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2806,(R Z4054 u15 15)⟩,⟨⟨(R u4 Z980 4),Z6114,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2083,(R (R Z7577 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2974 121),(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4541,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z6222 u111 111),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2161,(R (R Z7666 u64 64) u128 128),Z2161,Z2161⟩,(R u121 Z3039 121)⟩,⟨⟨(R u14 Z242 14),Z4726,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1328,Z6682,Z1328,Z1328⟩,Z2454,Z3505⟩,⟨⟨(R Z545 u91 91),(R Z5050 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1635 96),(R (R Z7008 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2677,Z3806⟩,⟨⟨(R Z755 u111 111),Z5797,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u102 Z1962 102),Z7307,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2859,(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4573 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,Z6306,Z1151,Z1151⟩,⟨Z2224,(R (R Z7758 u64 64) u128 128),Z2224,Z2224⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z341 4),(R (R Z4927 u15 15) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1355 27),(R (R Z6763 u64 64) u128 128),(R u27 Z1355 27),(R u27 Z1355 27)⟩,Z2495,Z3586⟩,⟨⟨(R u68 Z586 68),(R Z5179 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),Z7072,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2710,Z3861⟩,⟨⟨(R u65 Z845 65),Z5865,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1984,Z7466,Z1984,Z1984⟩,(R Z2909 u128 128),(R Z4164 u86 86)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4609,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1195,(R (R Z6398 u64 64) u128 128),Z1195,Z1195⟩,⟨Z2266,(R (R Z7832 u64 64) u128 128),Z2266,Z2266⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u68 Z379 68),(R Z4951 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1439 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2576,Z3707⟩,⟨⟨(R u14 Z655 14),Z5306,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1788,(R (R Z7127 u64 64) u128 128),Z1788,Z1788⟩,(R u117 Z2748 117),Z3906⟩,⟨⟨(R u27 Z935 27),(R (R Z6026 u64 64) u128 128),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u102 Z2058 102),Z7512,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z2944 121),Z4232⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4682,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z6542,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z3384⟩,⟨⟨(R u14 Z459 14),(R Z5023 u15 15),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R Z6945 u64 64) u128 128),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,Z2639,Z3775⟩,⟨⟨(R u14 Z671 14),Z5416,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u4 Z1833 4),Z7173,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2810 53),(R Z4079 u15 15)⟩,⟨⟨(R u4 Z987 4),Z6142,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2123 121),Z7586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2999,Z4288⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21333 ok21333)
