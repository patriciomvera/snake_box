import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 8043744286519220420662) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1044959919260631078) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1153043563551637572) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 139646903238663) (lf 1006739467) (lf 1006739467)) (node (lf 130854635831438) (lf 126450682986572) (lf 130854635831438) (lf 130854635831438)) (node (lf 103366625961301253300994070) (lf 140752723886174) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2023543)) (node (node (lf 10256777027746147745798) (lf 139647037456460) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107957911) (lf 8855473100950141190230) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087639) (lf 855787293226024980) (lf 6376087639) (lf 6376087639)) (lf 14093884496544902398014)) (node (node (lf 14832607393) (lf 1135039056419192944) (lf 14832607393) (lf 14832607393)) (node (lf 2089151) (lf 124807187431444) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798918) (lf 140750106165284) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 9371972910223507357750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 794701) (lf 1022421581366280248) (lf 794701) (lf 794701)) (lf 1974385)) (node (node (lf 1187981) (lf 837769595174993974) (lf 1187981) (lf 1187981)) (node (lf 3691405347) (lf 1026943867054456908) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 1153022669072302092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577650871)) (node (node (lf 3825410069) (lf 139646903238740) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 9372081016405773746266) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338137) (lf 972880883672088598) (lf 6510338137) (lf 6510338137)) (lf 17249067233)) (node (node (lf 12819112087) (lf 9371783757939645825076) (lf 12819112087) (lf 12819112087)) (node (lf 14161600707) (lf 124809334931478) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 999902483181191216) (lf 62129454227529) (lf 62129454227529)) (lf 3227943))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 1008908577555513402) (lf 11879653541) (lf 11879653541)) (node (lf 6107619411) (lf 15235514556) (lf 6107619411) (lf 6107619411)) (lf 958515)) (node (node (lf 10805715087) (lf 102263641702458) (lf 10805715087) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 1080981565829988436) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 1153011674090078222) (lf 15101272217) (lf 15101272217)) (lf 1153056760913527000)) (node (node (lf 50031738707979) (lf 1035947770123173978) (lf 50031738707979) (lf 50031738707979)) (node (lf 11585104751532957909018) (lf 9372026979807314968678) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714764448) (lf 1153025968546758682) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3383707)) (node (node (lf 999887088542466190) (lf 8412724202890844700724) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 125357547602052) (lf 1022408385615937568) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145129) (lf 8191246182614638837816) (lf 16175145129) (lf 16175145129)) (lf 3326265))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 15906349221) (lf 8855446063959214129210) (lf 15906349221) (lf 15906349221)) (node (lf 12544308436063486623764) (lf 1044959921273897028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1859795)) (node (node (lf 12013723795) (lf 117656804573260) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135033558256894036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675210) (lf 140752253468686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1711436586065756268)) (node (node (lf 14698111115) (lf 1144037459580928096) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 140752723214348) (lf 16980091061) (lf 16980091061)) (node (lf 59930430971941) (lf 7969849211738563002400) (lf 59930430971941) (lf 59930430971941)) (lf 3293455)) (node (node (lf 2617548835) (lf 8855274924974350483510) (lf 2617548835) (lf 2617548835)) (node (lf 598087) (lf 103365099675684) (lf 598087) (lf 598087)) (node (lf 1941707) (lf 140751985410136) (lf 1941707) (lf 1941707)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3211609) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9371909859828724056118) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 124807187660848) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 8560289158177139441734) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 98961684070407) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 981902372551442508) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748167) (lf 5903624713299868942348) (lf 119311441748167) (lf 119311441748167)) (lf 7986798679)) (node (node (lf 118209782161559) (lf 119855827861588) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 9372081014206750490710) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195735) (lf 140750106034196) (lf 123710025195735) (lf 123710025195735)) (lf 141304358887647)) (node (node (lf 14832607373) (lf 1144046255204073479) (lf 14832607373) (lf 14832607373)) (node (lf 3825606689) (lf 124809334915092) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 8560081975002093977638) (lf 128108608413863) (lf 128108608413863)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (node (lf 3825541159) (lf 9372080996614564446262) (lf 3825541159) (lf 3825541159)) (node (lf 925769) (lf 124809335210040) (lf 925769) (lf 925769)) (lf 141303419363505)) (node (node (lf 1171595) (lf 100064618512438) (lf 1171595) (lf 1171595)) (node (lf 12148170899) (lf 1144037459110920268) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 990899679556829196) (lf 1777753) (lf 1777753)) (lf 16577798361)) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 8855473106447699329120) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1585320401457315872) (lf 990899680227917846) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304224686305)) (node (node (lf 14966841505) (lf 1008905279020564532) (lf 14966841505) (lf 14966841505)) (node (lf 46734412128323) (lf 1022405086678351898) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282160193960214593576) (lf 1153029268558086192) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 15637815465) (lf 8043744288718243676218) (lf 15637815465) (lf 15637815465)) (node (lf 14698602707) (lf 127558584074344) (lf 14698602707) (lf 14698602707)) (lf 811091)) (node (node (lf 11879587985) (lf 981886982408585274) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 1026940568519524436) (lf 103915996995749) (lf 103915996995749)) (node (lf 12765696389844703002698) (lf 1153022669206519822) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 1153056760108089528)) (node (node (lf 1270064576834265098) (lf 1144034160575987717) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1126004373065261234) (lf 15235252347) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214430691488) (lf 1153043560733065242) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3260681)) (node (node (lf 999903581216882830) (lf 9371954894725486215220) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 98531217821732469624815622) (lf 124807187529760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 1153043562746331192) (lf 893003) (lf 893003)) (lf 3473723))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 129754184581260) (lf 8855464078357723643962) (lf 129754184581260) (lf 129754184581260)) (node (lf 52232775721043) (lf 1022439174492110918) (lf 52232775721043) (lf 52232775721043)) (lf 8389566565)) (node (node (lf 46732801122323) (lf 123154362794060) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772796967) (lf 1144052852273938516) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 5903633724897170210836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 208915598835820)) (node (node (lf 14832378011) (lf 1080989263820882020) (lf 14832378011) (lf 14832378011)) (node (lf 4228341815) (lf 124807187382286) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076771388835266596) (lf 1153029267484344352) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277077)) (node (node (lf 12013838499) (lf 981884780365316150) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 1022435873675477028) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 1044957171957956702) (lf 1859787) (lf 1859787)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3359067) (lf 548883) (lf 548883)) (node (lf 88859811120682653817520134) (lf 9371927874227233570870) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 124809335144496) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909415) (lf 140753059414120) (lf 909415) (lf 909415))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 1974449) (lf 1080981565829988428) (lf 1974449) (lf 1974449)) (node (lf 122610110881943) (lf 1153003977374351372) (lf 122610110881943) (lf 122610110881943)) (lf 2023655)) (node (node (lf 14429905047) (lf 125351037140999) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 9298167939321234718810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 846761402407534614) (lf 15101321431) (lf 15101321431)) (lf 9445881521099734106302)) (node (node (lf 990895282853200012) (lf 1144052852877934716) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1441185969377509408) (lf 1022407285433204758) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394278) (lf 140750106181670) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178789))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1008908577555447866) (lf 7046766629) (lf 7046766629)) (node (lf 7583932489) (lf 124807321976894) (lf 7583932489) (lf 7583932489)) (lf 9445818464107210014896)) (node (node (lf 139279) (lf 1026920779524898870) (lf 139279) (lf 139279)) (node (lf 12550824099) (lf 1080990361923141708) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332377) (lf 1153049057351761932) (lf 53332287332377) (lf 53332287332377)) (lf 17248985273)) (node (node (lf 14563877015) (lf 1080981567373705302) (lf 14563877015) (lf 14563877015)) (node (lf 12416639129) (lf 9372026976508780085344) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490649) (lf 1153049058022850582) (lf 141302345490649) (lf 141302345490649)) (lf 3195139)) (node (node (lf 12819062927) (lf 981883680853753908) (lf 12819062927) (lf 12819062927)) (node (lf 55531042086981) (lf 124807187480602) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145191) (lf 140752253747248) (lf 16175145191) (lf 16175145191)) (lf 3424565))) (node (node (node (lf 204805) (lf 3424627) (lf 204805) (lf 204805)) (node (lf 3959775243) (lf 9298122885732774887482) (lf 3959775243) (lf 3959775243)) (node (lf 14698569875) (lf 17181925564) (lf 14698569875) (lf 14698569875)) (lf 2023669)) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1144034160575987796) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 7305793436785970806798) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1007707)) (node (node (lf 1794203) (lf 1026943867054456839) (lf 1794203) (lf 1794203)) (node (lf 1126004372998078618) (lf 1022407284762116108) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 811075) (lf 7305658338692754096160) (lf 811075) (lf 811075)) (lf 3195149)) (node (node (lf 1297089471455625232) (lf 9372026952319524274228) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 1022435873407041568) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 999903583498125374) (lf 909355) (lf 909355)) (lf 3375425))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 11879637135) (lf 9371981919621785370682) (lf 11879637135) (lf 11879637135)) (node (lf 48934106488855) (lf 1022439175700070488) (lf 48934106488855) (lf 48934106488855)) (lf 7852564533)) (node (node (lf 83418980840614172431630340) (lf 131950455947340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65425170178103) (lf 9298140915524447191126) (lf 65425170178103) (lf 65425170178103)) (node (lf 138553499295962) (lf 846761402273316884) (lf 138553499295962) (lf 138553499295962)) (lf 9445872513900345131228)) (node (node (lf 12684845197) (lf 1144039658134208519) (lf 12684845197) (lf 12684845197)) (node (lf 12819325111) (lf 140752723230734) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041039229124) (lf 1153049058693939232) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211543)) (node (node (lf 55528894275619) (lf 1135007169977614390) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047159881) (lf 1022413883576811558) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 8191327250706466537534) (lf 8389533805) (lf 8389533805)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 9298167919530025418806) (lf 12282290339) (lf 12282290339)) (node (lf 778255) (lf 140749300523056) (lf 778255) (lf 778255)) (lf 1974511)) (node (node (lf 9887797105876965343236) (lf 1135006071070359604) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1026940568519524428) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1153011673955860492) (lf 122609976533143) (lf 122609976533143)) (lf 17114783959)) (node (node (lf 2214797335) (lf 131950455947348) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651826838) (lf 9298194960918998990938) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 990882088041611286) (lf 17114587355) (lf 17114587355)) (lf 17249067261)) (node (node (lf 10805797007) (lf 9297978767246163886132) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 124807187447830) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 8191183127821809025072) (lf 62129454243941) (lf 62129454243941)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3309929) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 1135009369000869946) (lf 11342766245) (lf 11342766245)) (node (lf 7584096329) (lf 124807858847814) (lf 7584096329) (lf 7584096329)) (lf 1153054011597586608)) (node (node (lf 3288604689) (lf 1135007170581987382) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 1144046255204073548) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272279) (lf 7305586271203111387150) (lf 15101272279) (lf 15101272279)) (lf 17248887001)) (node (node (lf 14563942553) (lf 1144031962157006934) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 9298240002412830916708) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 1153018271965249562) (lf 123709890961569) (lf 123709890961569)) (lf 3326211)) (node (node (lf 14966513807) (lf 1144013269855010868) (lf 14966513807) (lf 14966513807)) (node (lf 125907571876035) (lf 124809334964250) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145189) (lf 140750106329144) (lf 16175145189) (lf 16175145189)) (lf 3424567))) (node (node (node (lf 335897) (lf 3449251) (lf 335897) (lf 335897)) (node (lf 12685025421) (lf 8855419042361449857082) (lf 12685025421) (lf 12685025421)) (node (lf 64327403610181) (lf 140752723623998) (lf 64327403610181) (lf 64327403610181)) (lf 2023651)) (node (node (lf 10403094675) (lf 1144016568994218042) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 1135030259721961556) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439131) (lf 1153030365788028942) (lf 121510733439131) (lf 121510733439131)) (lf 2056411)) (node (node (lf 14698373275) (lf 1080987064931844192) (lf 14698373275) (lf 14698373275)) (node (lf 1548475) (lf 124807187365900) (lf 1548475) (lf 1548475)) (node (lf 1859779) (lf 1153022670414479392) (lf 1859779) (lf 1859779)) (lf 3162383)) (node (node (lf 15100813465) (lf 8043618185729653817398) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575462789254) (lf 140752723378208) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 109412288176133264657432618) (lf 120959568150598) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359043))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 12819161231) (lf 117653516222540) (lf 12819161231) (lf 12819161231)) (node (lf 52232641372183) (lf 127558584336488) (lf 52232641372183) (lf 52232641372183)) (lf 2007221)) (node (node (lf 12147957909) (lf 138547525812300) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 9298167937122211463254) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 6789194534027151147028) (lf 69825498701915) (lf 69825498701915)) (lf 9335178535360133824700)) (node (node (lf 12684894357) (lf 1135033558861054054) (lf 12684894357) (lf 12684894357)) (node (lf 17114325179) (lf 1022408384810631188) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 7231952429390097743908) (lf 1892455) (lf 1892455)) (lf 3326231)) (node (node (lf 88255274414891845003001860) (lf 1008906378532257846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 1153043563148984382) (lf 8389501005) (lf 8389501005)) (lf 3375445))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 12148088997) (lf 8265105215404137693238) (lf 12148088997) (lf 12148088997)) (node (lf 630859) (lf 140752723427366) (lf 630859) (lf 630859)) (node (lf 1941733) (lf 1153049061109858372) (lf 1941733) (lf 1941733))) (node (node (lf 1812045835) (lf 819754097288069172) (lf 1812045835) (lf 1812045835)) (node (lf 130854635749518) (lf 131948912214092) (lf 130854635749518) (lf 130854635749518)) (node (lf 103367511432038939215151126) (lf 140753059471464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8523800679)) (node (node (lf 84023517546404981246148614) (lf 117656670355540) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 9371981935014948159574) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 972880883537870868) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544365527102)) (node (node (lf 12684796045) (lf 1135039056553410672) (lf 12684796045) (lf 12684796045)) (node (lf 4228325425) (lf 1022421578950361108) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 1044956070835716132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293467))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9371981917422762115126) (lf 1384489) (lf 1384489)) (node (lf 925773) (lf 1022424879901212728) (lf 925773) (lf 925773)) (lf 7584211049)) (node (node (lf 1171471) (lf 100064484229174) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1035951066443415628) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 855787292689154060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249001705)) (node (node (lf 5972893717) (lf 139646433132551) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 8855464099248444571744) (lf 3825655849) (lf 3825655849)) (node (lf 53332690018337) (lf 120958896750614) (lf 53332690018337) (lf 53332690018337)) (lf 141304358904033)) (node (node (lf 14966595735) (lf 98961684267060) (lf 14966595735) (lf 14966595735)) (node (lf 14161633475) (lf 1022439171270885398) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 140750106263600) (lf 62129454227497) (lf 62129454227497)) (lf 3260711))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1035930175722389562) (lf 12416524453) (lf 12416524453)) (node (lf 5839151171) (lf 122058407960670) (lf 5839151171) (lf 5839151171)) (lf 974947)) (node (node (lf 11879456911) (lf 102263507550266) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447603) (lf 1135024762163740756) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008925627905540248) (lf 8191102044336818536462) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153056760913526968)) (node (node (lf 1270046982567772170) (lf 1080983766262743130) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957843482) (lf 9372081023002843512934) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9445746397716005191840) (lf 1153029267081691162) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178761)) (node (node (lf 999903581619568790) (lf 8486511179185817124916) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 125357748953220) (lf 1022413883174158368) (lf 125357748953220) (lf 125357748953220)) (node (lf 8855486620552901755048) (lf 1044956072177893432) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359035))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 15906152589) (lf 9298167921729048674362) (lf 15906152589) (lf 15906152589)) (node (lf 12544308434414017740820) (lf 140752723673156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1859763)) (node (node (lf 14161207443) (lf 119855827861580) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1144040757645852756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 8560289127390813863950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 208915598884980)) (node (node (lf 14698373275) (lf 1144037459110920199) (lf 14698373275) (lf 14698373275)) (node (lf 16980091061) (lf 1022405085873045518) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 990896382364074016) (lf 57731139018789) (lf 57731139018789)) (lf 3178773)) (node (node (lf 2885984291) (lf 9297996782744185028662) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 124807187562532) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 122060556173406) (lf 1958115) (lf 1958115)) (lf 3293509)))) (node (node (node (node (lf 286731) (lf 3227993) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 8265123229802647207990) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504331) (lf 1022424879364341808) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 1153043563685855302) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 1008905281637974068) (lf 9597722763) (lf 9597722763)) (node (lf 1369155862660448272) (lf 1008923970718318668) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 119311441748119) (lf 7231790286609372577804) (lf 119311441748119) (lf 119311441748119)) (lf 7986798647)) (node (node (lf 12282159251) (lf 123154228576340) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 8412724223781565628506) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862875) (lf 990899680093700116) (lf 140202833862875) (lf 140202833862875)) (lf 141304358887615)) (node (node (lf 846764701211852940) (lf 1144046255808168048) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 175926021652528) (lf 1044959918052671508) (lf 175926021652528) (lf 175926021652528)) (node (lf 131407143297191) (lf 1153018272770555942) (lf 131407143297191) (lf 131407143297191)) (lf 3277089))) (node (node (node (lf 106501) (lf 3506533) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 102260219150394) (lf 7046766631) (lf 7046766631)) (node (lf 925793) (lf 1044959920468590648) (lf 925793) (lf 925793)) (lf 141303419347121)) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1080989262411497548) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348821) (lf 8560172032700990390284) (lf 53332287348821) (lf 53332287348821)) (lf 16577667257)) (node (node (lf 10268893333) (lf 1026938371845161046) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 9298194964217533874272) (lf 101717107974297) (lf 101717107974297)) (node (lf 123710025212121) (lf 990900779739562006) (lf 123710025212121) (lf 123710025212121)) (lf 17248952545)) (node (node (lf 10403111055) (lf 1080962874132234292) (lf 10403111055) (lf 10403111055)) (node (lf 55530505150531) (lf 1022413882771505178) (lf 55530505150531) (lf 55530505150531)) (node (lf 132506789404901) (lf 1153030368069730352) (lf 132506789404901) (lf 132506789404901)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 15637881001) (lf 8265105217603160948794) (lf 15637881001) (lf 15637881001)) (node (lf 14430134467) (lf 17181409379) (lf 14430134467) (lf 14430134467)) (lf 811059)) (node (node (lf 792721505079378060) (lf 1008908580172857402) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915996995733) (lf 1035947767908483156) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696389844703002650) (lf 120958896685070) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 1153055660596461752)) (node (node (lf 1269907) (lf 1144034161046044762) (lf 1269907) (lf 1269907)) (node (lf 9224227824150620029082) (lf 124809066274904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1153049058291286042) (lf 1859683) (lf 1859683)) (lf 3293449)) (node (node (lf 1318945) (lf 9371972909123995729972) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 1022421579755667488) (lf 118210990497987) (lf 118210990497987)) (node (lf 892971) (lf 882809993186279486) (lf 892971) (lf 892971)) (lf 3506491))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 129754989985932) (lf 9371972912422530613306) (lf 129754989985932) (lf 129754989985932)) (node (lf 52232775721031) (lf 1044959921408114758) (lf 52232775721031) (lf 52232775721031)) (lf 8389566549)) (node (node (lf 46732801155093) (lf 125353386082380) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 8265123247394833252438) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305051) (lf 6789077440436839301140) (lf 15101305051) (lf 15101305051)) (lf 141304224719037)) (node (node (lf 10403094669) (lf 1080989263955099748) (lf 10403094669) (lf 10403094669)) (node (lf 8523341883) (lf 1022424877082640398) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 1044956070567280672) (lf 134705812644005) (lf 134705812644005)) (lf 3293461)) (node (node (lf 12013854883) (lf 1008906378532192310) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 124809335046180) (lf 7047028805) (lf 7047028805)) (node (lf 1126030764565872842) (lf 140752388063326) (lf 1126030764565872842) (lf 1126030764565872842)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764806) (lf 8412724203990356328502) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 778311) (lf 1044959919931719728) (lf 778311) (lf 778311)) (node (lf 1040495) (lf 1153049062854688862) (lf 1040495) (lf 1040495))) (node (node (lf 909811796654784651) (lf 1035926879402246196) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686377) (lf 1135024762163740748) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 6493974566855176880140) (lf 119311441649815) (lf 119311441649815)) (lf 2023639)) (node (node (lf 7896026202252887867526) (lf 126452763508820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9371954915616207143002) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114603743) (lf 1153006177068728342) (lf 17114603743) (lf 17114603743)) (lf 9445881521099733975230)) (node (node (lf 990895282450497676) (lf 819754093328646196) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175925618933792) (lf 1022408384944848918) (lf 175925618933792) (lf 175925618933792)) (node (lf 9076843046387410583718) (lf 8191246172719034187814) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3178857) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 1026922976333365306) (lf 3825606697) (lf 3825606697)) (node (lf 7584096333) (lf 107764756799556) (lf 7584096333) (lf 7584096333)) (lf 1085498367919587504)) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1135033558256894028) (lf 12550824083) (lf 12550824083)) (node (lf 103971162662587912732344344) (lf 990873291411587086) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16443580633)) (node (node (lf 12416393365) (lf 1135024762902249558) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 9372081019704308629600) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179297) (lf 1153009475872096282) (lf 123710025179297) (lf 123710025179297)) (lf 3227907)) (node (node (lf 14966546575) (lf 1008905279020630068) (lf 14966546575) (lf 14966546575)) (node (lf 97926090784102505085681668) (lf 1022421579353014298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 1153043562209460272) (lf 132506789404873) (lf 132506789404873)) (lf 3522869))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 12685025445) (lf 9371909862027747311674) (lf 12685025445) (lf 12685025445)) (node (lf 981902380672499858) (lf 1022424880303865918) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007267)) (node (node (lf 5570207763) (lf 1144016568389681157) (lf 5570207763) (lf 5570207763)) (node (lf 101716973625493) (lf 1026943867054456916) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 8191237152325639897102) (lf 122610379350227) (lf 122610379350227)) (lf 1007675)) (node (node (lf 12550627475) (lf 1026943869403299936) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 1022408384273760268) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 990888685782564896) (lf 811043) (lf 811043)) (lf 3244301)) (node (node (lf 1319065) (lf 9372080995515052818484) (lf 1319065) (lf 1319065)) (node (lf 963880284776317062) (lf 124809335013408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811083) (lf 140750240579646) (lf 811083) (lf 811083)) (lf 3408193))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 16040468647) (lf 9298239979323086733370) (lf 16040468647) (lf 16040468647)) (node (lf 52232641470487) (lf 1044959922616074328) (lf 52232641470487) (lf 52232641470487)) (lf 7852433461)) (node (node (lf 10182981059645284720644) (lf 138546787221509) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 9371927891819419615318) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 6789122476433113088020) (lf 1826911) (lf 1826911)) (lf 9445872513900345131196)) (node (node (lf 14832328845) (lf 1144039658738401380) (lf 14832328845) (lf 14832328845)) (node (lf 12819325111) (lf 140754333843470) (lf 12819325111) (lf 12819325111)) (node (lf 9003074085041039229092) (lf 6789194542823244169252) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227927)) (node (node (lf 55528894308389) (lf 1144014369366573110) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 1022418281623388198) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 1153040264614051902) (lf 7584194637) (lf 7584194637)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 9371954895824997842998) (lf 15503515811) (lf 15503515811)) (node (lf 6375923727) (lf 140754334122032) (lf 6375923727) (lf 6375923727)) (lf 17114718439)) (node (node (lf 1207006482650996740) (lf 1144013269854748677) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3691421747) (lf 1080983764853276748) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 7231916387398939181068) (lf 135804116066455) (lf 135804116066455)) (lf 17114783927)) (node (node (lf 3825410071) (lf 138547391594580) (lf 3825410071) (lf 3825410071)) (node (lf 9076653868811560468630) (lf 9371981937213971415130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 846773497035620374) (lf 17114587351) (lf 17114587351)) (lf 141304359002353)) (node (node (lf 12819112091) (lf 9371765743541136310324) (lf 12819112091) (lf 12819112091)) (node (lf 13624713411) (lf 1022424877619511318) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 8560118009296671146032) (lf 57731273498697) (lf 57731273498697)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 1144016568389828666) (lf 11879653543) (lf 11879653543)) (node (lf 1728595) (lf 118759873077336) (lf 1728595) (lf 1728595)) (lf 974965)) (node (node (lf 270353) (lf 1135007170716205110) (lf 270353) (lf 270353)) (node (lf 31339638464533) (lf 1144052852273938508) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384969) (lf 1153003977508569102) (lf 14564384969) (lf 14564384969)) (lf 17248886969)) (node (node (lf 14564139161) (lf 1008926172224684122) (lf 14564139161) (lf 14564139161)) (node (lf 34638576050203) (lf 9372026978707803340900) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345474209) (lf 1153022670011826202) (lf 141302345474209) (lf 141302345474209)) (lf 3416479)) (node (node (lf 14966841495) (lf 9371909858729212428340) (lf 14966841495) (lf 14966841495)) (node (lf 109964384813188) (lf 1044959918455324698) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241481) (lf 990896383974686776) (lf 15638241481) (lf 15638241481)) (lf 3178809))) (node (node (node (lf 598041) (lf 3187075) (lf 598041) (lf 598041)) (node (lf 15906349233) (lf 9371927876426256826426) (lf 15906349233) (lf 15906349233)) (node (lf 48933972254741) (lf 1022425980218163268) (lf 48933972254741) (lf 48933972254741)) (lf 2023635)) (node (node (lf 12013707411) (lf 8926167116) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1144037459110920276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066955) (lf 8191327224318187470862) (lf 122610245066955) (lf 122610245066955)) (lf 2056379)) (node (node (lf 12550627475) (lf 1135030260326170720) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1022424876948422668) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 855787294031331360) (lf 1859747) (lf 1859747)) (lf 3211535)) (node (node (lf 15100813457) (lf 8264979114614571089974) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 1022408385884373028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958125) (lf 140750777450566) (lf 1958125) (lf 1958125)) (lf 3178821))) (node (node (node (lf 1646761) (lf 98965106622469) (lf 1646761) (lf 1646761)) (node (lf 104465417158798) (lf 119852807913548) (lf 104465417158798) (lf 104465417158798)) (node (lf 65427317907479) (lf 17181728988) (lf 65427317907479) (lf 65427317907479)) (lf 16980549861)) (node (node (lf 810731505810817156) (lf 139646433067013) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93694038668630720082395158) (lf 9371954913417183887446) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338135) (lf 1153018271562596372) (lf 6510338135) (lf 6510338135)) (lf 2089087)) (node (node (lf 14832378005) (lf 1135033558995271782) (lf 14832378005) (lf 14832378005)) (node (lf 1564855) (lf 1022413882368851988) (lf 1564855) (lf 1564855)) (node (lf 65428391796839) (lf 990893084097576996) (lf 65428391796839) (lf 65428391796839)) (lf 3162395)) (node (node (lf 10773348927599102173188) (lf 1026920777310175286) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 8191246189211708604484) (lf 16175177957) (lf 16175177957)) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 15369412773) (lf 8412679167994082541622) (lf 15369412773) (lf 15369412773)) (node (lf 6107537483) (lf 1022418282294476848) (lf 6107537483) (lf 6107537483)) (node (lf 2072813) (lf 8191327255104513048646) (lf 2072813) (lf 2072813))) (node (node (lf 2885787659) (lf 98965106819124) (lf 2885787659) (lf 2885787659)) (node (lf 1450033) (lf 138546787287116) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 5903597691702104670220) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523800663)) (node (node (lf 12282175639) (lf 117656804573268) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 9298239994716249522262) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604059) (lf 120958896734228) (lf 8523604059) (lf 8523604059)) (lf 115457101795695841518534718)) (node (node (lf 14832279693) (lf 1144046255204073477) (lf 14832279693) (lf 14832279693)) (node (lf 4228325409) (lf 1022424877485293588) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563297027211302) (lf 140752253648932) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 9298239977124063477814) (lf 2751782949) (lf 2751782949)) (node (lf 630801) (lf 1022425979412856888) (lf 630801) (lf 630801)) (lf 7584161841)) (node (node (lf 1215980696489771014) (lf 100064618446902) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12550840499) (lf 1080987063388209228) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061472918) (lf 999902480765272076) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249001689)) (node (node (lf 3825475609) (lf 139647037456468) (lf 3825475609) (lf 3825475609)) (node (lf 3825655833) (lf 9298185957018279116896) (lf 3825655833) (lf 3825655833)) (node (lf 6510338081) (lf 999902481436360726) (lf 6510338081) (lf 6510338081)) (lf 17249050865)) (node (node (lf 12819112079) (lf 963869282075770932) (lf 12819112079) (lf 12819112079)) (node (lf 8338874188302428700867) (lf 1044959918186889238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 990896383437815856) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3408241) (lf 1171591) (lf 1171591)) (node (lf 15637749925) (lf 1080966172667183162) (lf 15637749925) (lf 15637749925)) (node (lf 6107586627) (lf 124809469460574) (lf 6107586627) (lf 6107586627)) (lf 974931)) (node (node (lf 10805715085) (lf 102263641767994) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 1144031961552699476) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1153012773601722382) (lf 1794139) (lf 1794139)) (lf 1153056760913395896)) (node (node (lf 1270064574753816586) (lf 1080983766396960858) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11585104749883086422042) (lf 9372081028500401651824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153045214564941984) (lf 1153040262198132762) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211529)) (node (node (lf 999903581619568782) (lf 8855446060660679245876) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1630279) (lf 1022418281220735008) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 140752253812792) (lf 909421) (lf 909421)) (lf 3391803))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 103365905514636) (lf 9371954898024021098554) (lf 103365905514636) (lf 103365905514636)) (node (lf 12544308436063486509076) (lf 1022435875957178438) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 123151745384453) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1135039055815114836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029609626) (lf 1153043559927758862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 208915598884972)) (node (node (lf 10805797013) (lf 1144037459715145824) (lf 10805797013) (lf 10805797013)) (node (lf 2072765) (lf 1022408384407977998) (lf 2072765) (lf 2072765)) (node (lf 107598678076773038304280644) (lf 8191210140623480274976) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195157)) (node (node (lf 87650737709102135901454371) (lf 100061195894838) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047028807) (lf 1022424878559035428) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 127558114312296) (lf 2056431) (lf 2056431)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3277145) (lf 548875) (lf 548875)) (node (lf 10846928731713944436742) (lf 8412697182392592056374) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119860392116362) (lf 1022425978875985968) (lf 119860392116362) (lf 119860392116362)) (node (lf 925807) (lf 1153049061244076102) (lf 925807) (lf 925807))) (node (node (lf 10403029131) (lf 1026919680013271092) (lf 10403029131) (lf 10403029131)) (node (lf 1450153) (lf 1026938369496236108) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 1153002877862707212) (lf 122610110881991) (lf 122610110881991)) (lf 7986667575)) (node (node (lf 14429642899) (lf 123154362794068) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 8486511200076538052698) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321435) (lf 1153029266679037972) (lf 15101321435) (lf 15101321435)) (lf 141304358756543)) (node (node (lf 990879889287708812) (lf 1144052852743716988) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 175926021652512) (lf 140752723279892) (lf 175926021652512) (lf 175926021652512)) (node (lf 135805189808295) (lf 8560118003799113007142) (lf 135805189808295) (lf 135805189808295)) (lf 3359011))) (node (node (node (lf 172037) (lf 3359079) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 963872580610654266) (lf 3288670245) (lf 3288670245)) (node (lf 794641) (lf 140752723574840) (lf 794641) (lf 794641)) (lf 141303419314353)) (node (node (lf 1140973581) (lf 981884783385329718) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 1135032458745249868) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348809) (lf 1153029266142167052) (lf 53332287348809) (lf 53332287348809)) (lf 17248985321)) (node (node (lf 10805780631) (lf 1035945571099918422) (lf 10805780631) (lf 10805780631)) (node (lf 12416639157) (lf 9371981940512506298464) (lf 12416639157) (lf 12416639157)) (node (lf 141302345490653) (lf 1044956069896192022) (lf 141302345490653) (lf 141302345490653)) (lf 1157564759124345056)) (node (node (lf 12819062935) (lf 1135006070465986612) (lf 12819062935) (lf 12819062935)) (node (lf 55531042021443) (lf 1022418280818081818) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257893) (lf 1153040263674527792) (lf 15638257893) (lf 15638257893)) (lf 3309873))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 8560118009301034123428) (lf 8486466146488078221370) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 17181728956) (lf 14430134419) (lf 14430134419)) (lf 679987)) (node (node (lf 1204243) (lf 1080966174076698682) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1080983764853276756) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844702937114) (lf 140750105985038) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 1024123)) (node (node (lf 1269899) (lf 1144034160575987719) (lf 1269899) (lf 1269899)) (node (lf 1126004373065261210) (lf 1022395190134030348) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 827491) (lf 6493992592248802672672) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 6509830169) (lf 9371981916323250487348) (lf 6509830169) (lf 6509830169)) (node (lf 127007083520195) (lf 1022424878290599968) (lf 127007083520195) (lf 127007083520195)) (node (lf 909411) (lf 972881985733853246) (lf 909411) (lf 909411)) (lf 3522875))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 129754989887628) (lf 8855473085556978401338) (lf 129754989887628) (lf 129754989887628)) (node (lf 65427317923927) (lf 140752723689542) (lf 65427317923927) (lf 65427317923927)) (lf 8389566517)) (node (node (lf 10182836929063844724740) (lf 126452897726540) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930791) (lf 8486484176279750525014) (lf 34638441930791) (lf 34638441930791)) (node (lf 16980353243) (lf 846759203250028564) (lf 16980353243) (lf 16980353243)) (lf 141304224653501)) (node (node (lf 12684845205) (lf 1135032459349426276) (lf 12684845205) (lf 12684845205)) (node (lf 8523341879) (lf 1022425976594284558) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 140752253616160) (lf 128108474179749) (lf 128108474179749)) (lf 3326229)) (node (node (lf 1017911383462019235) (lf 1026920777310109750) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 729161) (lf 1044959919126413348) (lf 729161) (lf 729161)) (node (lf 1941613) (lf 140753059151976) (lf 1941613) (lf 1941613)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 8486511180285328752694) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581647) (lf 140749300326448) (lf 581647) (lf 581647)) (lf 16175194343)) (node (node (lf 1155085) (lf 1080962875541815348) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 1144031961552699468) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 1153009474932572172) (lf 135804250415255) (lf 135804250415255)) (lf 2023607)) (node (node (lf 1253401) (lf 126452897726548) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925142) (lf 9371972930014716657754) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 6789122477532624715798) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099197104318)) (node (node (lf 990895282853150860) (lf 8264961099116549947444) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4765294659) (lf 1022418280549646358) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1153030367398641702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3211625) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 1035930175722324026) (lf 7046832169) (lf 7046832169)) (node (lf 6510190609) (lf 124807724630084) (lf 6510190609) (lf 6510190609)) (lf 1153054011731837104)) (node (node (lf 3288473613) (lf 1080963975053443126) (lf 3288473613) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1144040757645852748) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 8191020979543525720078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 16443580601)) (node (node (lf 14563877013) (lf 1144031962022789206) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 9298194966416557129828) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490593) (lf 1153011674895384602) (lf 141302345490593) (lf 141302345490593)) (lf 3260675)) (node (node (lf 14966841499) (lf 1026919677798547508) (lf 14966841499) (lf 14966841499)) (node (lf 97926681079912863791333380) (lf 1022424877887946778) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 1153049059767681072) (lf 15638257865) (lf 15638257865)) (lf 3359031))) (node (node (node (lf 335889) (lf 3539315) (lf 335889) (lf 335889)) (node (lf 11879620749) (lf 8265123232001670463546) (lf 11879620749) (lf 11879620749)) (node (lf 48933972369477) (lf 1022435875420307518) (lf 48933972369477) (lf 48933972369477)) (lf 2007251)) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 1035951066443415636) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350171) (lf 1153029266276384782) (lf 122610379350171) (lf 122610379350171)) (lf 2072827)) (node (node (lf 12550627467) (lf 1035951068658057312) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 1022418279878557708) (lf 12685107381) (lf 12685107381)) (node (lf 1876195) (lf 1153018272367902752) (lf 1876195) (lf 1876195)) (lf 3260685)) (node (node (lf 1319057) (lf 837769591349788726) (lf 1319057) (lf 1319057)) (node (lf 1035937878814244998) (lf 1022439171941974048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811051) (lf 120959433932868) (lf 811051) (lf 811051)) (lf 3522881))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 12819243151) (lf 9372026955618059157562) (lf 12819243151) (lf 12819243151)) (node (lf 47834326425623) (lf 140752723837016) (lf 47834326425623) (lf 47834326425623)) (lf 2072821)) (node (node (lf 99516071190675) (lf 138547391594572) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 8486511197877514797142) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 990879888884105236) (lf 53332690034775) (lf 53332690034775)) (lf 9445872513900345000124)) (node (node (lf 14832607387) (lf 1080990363332509798) (lf 14832607387) (lf 14832607387)) (node (lf 1564859) (lf 1022405086275698708) (lf 1564859) (lf 1564859)) (node (lf 9003056068993060733092) (lf 8560081973902582349860) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277079)) (node (node (lf 10773132748219717271556) (lf 963870381587464246) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 103365233893414) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 999920076306759742) (lf 8389501029) (lf 8389501029)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 8855464076158700388406) (lf 127005875298467) (lf 127005875298467)) (node (lf 12322920488879004368910) (lf 103366441852984) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1958119)) (node (node (lf 9731940491) (lf 1144013270325116980) (lf 9731940491) (lf 9731940491)) (node (lf 3959857203) (lf 1135026961187029068) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1153018271025725452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 5972893719) (lf 138547525812308) (lf 5972893719) (lf 5972893719)) (node (lf 1515577) (lf 9298239996915272777818) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 1153018271696814102) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002337)) (node (node (lf 14966595739) (lf 837768491838160948) (lf 14966595739) (lf 14966595739)) (node (lf 14161584323) (lf 1022425977131155478) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 1153022671488221232) (lf 57731273498665) (lf 57731273498665)) (lf 3162407))) (node (node (node (lf 122887) (lf 3359083) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 963872580610719802) (lf 12416524455) (lf 12416524455)) (node (lf 5839167571) (lf 124809066807384) (lf 5839167571) (lf 5839167571)) (lf 958563)) (node (node (lf 401425) (lf 1144014369836744758) (lf 401425) (lf 401425)) (node (lf 11363716797751741530148) (lf 981902372551442516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384921) (lf 1153006176531857422) (lf 14564384921) (lf 14564384921)) (lf 17248755897)) (node (node (lf 1269787) (lf 1008926172358901850) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 9372081021903331885156) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345441441) (lf 120958896783386) (lf 141302345441441) (lf 141302345441441)) (lf 3514795)) (node (node (lf 14966841487) (lf 8265123228703135580212) (lf 14966841487) (lf 14966841487)) (node (lf 1026930679425286276) (lf 140752723329050) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 8560145035292481929272) (lf 15638241449) (lf 15638241449)) (lf 3211577))) (node (node (node (lf 598057) (lf 3219847) (lf 598057) (lf 598057)) (node (lf 15906250893) (lf 8412724206189379584058) (lf 15906250893) (lf 15906250893)) (node (lf 64327135043605) (lf 1022435875822960708) (lf 64327135043605) (lf 64327135043605)) (lf 2023603)) (node (node (lf 14161191059) (lf 9060384844) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1080989262411497556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 1153040261392826382) (lf 122610245066907) (lf 122610245066907)) (lf 2072701)) (node (node (lf 14698111123) (lf 1135030260460388448) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 1022435872064864268) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 120958896832544) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 15100813465) (lf 8412553067204515938358) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 120960776110168) (lf 1941731) (lf 1941731)) (lf 3195205))) (node (node (node (lf 7379454317793767374980) (lf 100064618266629) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130854635831462) (lf 123151745450060) (lf 130854635831462) (lf 130854635831462)) (node (lf 65426780905495) (lf 17181925596) (lf 65426780905495) (lf 65426780905495)) (lf 16980549813)) (node (node (lf 1237015) (lf 139646903238732) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9298185951520720978006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 990893083023835156) (lf 69825498701911) (lf 69825498701911)) (lf 14093884496544902529118)) (node (node (lf 12684894349) (lf 1144040758115811430) (lf 12684894349) (lf 12684894349)) (node (lf 17114325175) (lf 1022418280415428628) (lf 17114325175) (lf 17114325175)) (node (lf 61029942616103) (lf 8560118002699601379364) (lf 61029942616103) (lf 61029942616103)) (lf 3195163)) (node (node (lf 12148056227) (lf 1080963973643927606) (lf 12148056227) (lf 12148056227)) (node (lf 15638143177) (lf 1022435873809694758) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 8560181070686570725444) (lf 16980517101) (lf 16980517101)) (lf 3473749))))) (node (node (node (node (node (lf 548871) (lf 3178841) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 8855401025763917086774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745547) (lf 103365904982064) (lf 745547) (lf 745547)) (node (lf 1957999) (lf 999920076843630662) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 98964972666932) (lf 1812062219) (lf 1812062219)) (node (lf 7583703081) (lf 139646433132620) (lf 7583703081) (lf 7583703081)) (node (lf 122610110882003) (lf 1152999579327774732) (lf 122610110882003) (lf 122610110882003)) (lf 8523800631)) (node (node (lf 14429659287) (lf 119855693643860) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 9372026971011221946454) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 999902481302142996) (lf 8523604055) (lf 8523604055)) (lf 141304358953183)) (node (node (lf 14832607381) (lf 1144046255673950320) (lf 14832607381) (lf 14832607381)) (node (lf 4228259873) (lf 1022435872601735188) (lf 4228259873) (lf 4228259873)) (node (lf 131407277777095) (lf 6789194543922755797030) (lf 131407277777095) (lf 131407277777095)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 9372026953419035902006) (lf 3288670247) (lf 3288670247)) (node (lf 794697) (lf 1022435875017654328) (lf 794697) (lf 794697)) (lf 13577312605488510992432)) (node (node (lf 1187983) (lf 100064484294710) (lf 1187983) (lf 1187983)) (node (lf 12148170915) (lf 1135030259721961548) (lf 12148170915) (lf 12148170915)) (node (lf 9076798001593970114710) (lf 140750105968652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249001657)) (node (node (lf 5972959257) (lf 981902375571374166) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 9371972933313251541088) (lf 3825639449) (lf 3825639449)) (node (lf 6510288929) (lf 140750106050582) (lf 6510288929) (lf 6510288929)) (lf 17249050849)) (node (node (lf 14966595727) (lf 981883680853688372) (lf 14966595727) (lf 14966595727)) (node (lf 1613893) (lf 140752723296278) (lf 1613893) (lf 1613893)) (node (lf 13282160193960348811304) (lf 1153025970023153712) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3326247))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 1144016568389894202) (lf 12416589993) (lf 12416589993)) (node (lf 6107586579) (lf 127555966140515) (lf 6107586579) (lf 6107586579)) (lf 974899)) (node (node (lf 11879456909) (lf 963872583899070522) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 1008926169741606996) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909905947) (lf 1153018271159943182) (lf 52232909905947) (lf 52232909905947)) (lf 1108019664322756792)) (node (node (lf 1270064576834265106) (lf 1135026961925505114) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105016045559963) (lf 16845865059) (lf 105016045559963) (lf 105016045559963)) (node (lf 1153045214564909216) (lf 140752253567002) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227913)) (node (node (lf 999903581619536014) (lf 9298167918430513791028) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6912925767) (lf 103364831240224) (lf 6912925767) (lf 6912925767)) (node (lf 893027) (lf 8560289150480558047288) (lf 893027) (lf 893027)) (lf 3440955))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 129754989985956) (lf 8486529196882861523002) (lf 129754989985956) (lf 129754989985956)) (node (lf 1761367) (lf 124809335324742) (lf 1761367) (lf 1761367)) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 123151745384455) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1144046255204073556) (lf 1499191) (lf 1499191)) (node (lf 9224362949183415074970) (lf 1153049057485979662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1711436586065756268)) (node (node (lf 12684894363) (lf 1035953267547095140) (lf 12684894363) (lf 12684894363)) (node (lf 1564735) (lf 103363623280654) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 1153025968949411872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227925)) (node (node (lf 11208532131) (lf 963870381587398710) (lf 11208532131) (lf 11208532131)) (node (lf 598085) (lf 1022425978070679588) (lf 598085) (lf 598085)) (node (lf 1958091) (lf 17181671612) (lf 1958091) (lf 1958091)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 8855419040162426601526) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167947789) (lf 1022435874480783408) (lf 5167947789) (lf 5167947789)) (node (lf 8523735143) (lf 140752388325470) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 1026919677798285319) (lf 10403045515) (lf 10403045515)) (node (lf 1450129) (lf 1035945568885194828) (lf 1450129) (lf 1450129)) (node (lf 135804653084887) (lf 846759202713157644) (lf 135804653084887) (lf 135804653084887)) (lf 2089207)) (node (node (lf 118209782145171) (lf 125353251864660) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 8855446081551400173658) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 8191246162823429537812) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106334)) (node (node (lf 990895282853200020) (lf 1144052852273938439) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175926021586976) (lf 1022405086409916438) (lf 175926021586976) (lf 175926021586976)) (node (lf 9076870068535266394310) (lf 1044938478783889446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457315))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 981886979388571706) (lf 3825541157) (lf 3825541157)) (node (lf 925713) (lf 104466221916222) (lf 925713) (lf 925713)) (lf 1153054011731837160)) (node (node (lf 2214731791) (lf 1008906381149601846) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 1144039658134208588) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348761) (lf 140752253452300) (lf 53332287348761) (lf 53332287348761)) (lf 17248985305)) (node (node (lf 12416393367) (lf 1080981567239487574) (lf 12416393367) (lf 12416393367)) (node (lf 12416639145) (lf 9298240000213807661152) (lf 12416639145) (lf 12416639145)) (node (lf 123710025212065) (lf 140752253534230) (lf 123710025212065) (lf 123710025212065)) (lf 3162371)) (node (node (lf 14966546583) (lf 1144013269854945332) (lf 14966546583) (lf 14966546583)) (node (lf 55531042054213) (lf 103364428587034) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608659625) (lf 999920075367235632) (lf 128108608659625) (lf 128108608659625)) (lf 3375413))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 3959775267) (lf 8855401027962940342330) (lf 3959775267) (lf 3959775267)) (node (lf 14698569923) (lf 17181409403) (lf 14698569923) (lf 14698569923)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 1080966174210916410) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 1135026961187029076) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388194831515674) (lf 1153025967741452302) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1040507)) (node (node (lf 1532059) (lf 1144034161180262490) (lf 1532059) (lf 1532059)) (node (lf 1126003273486450842) (lf 1022405085738827788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 843875) (lf 1153011675298037792) (lf 843875) (lf 843875)) (lf 3178765)) (node (node (lf 6509830161) (lf 9298239976024551850036) (lf 6509830161) (lf 6509830161)) (node (lf 127008023060679) (lf 1022425977802244128) (lf 127008023060679) (lf 127008023060679)) (node (lf 909387) (lf 120959031279678) (lf 909387) (lf 909387)) (lf 3350935))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 12819243175) (lf 9298194943326812946490) (lf 12819243175) (lf 12819243175)) (node (lf 52232775720983) (lf 124809335472216) (lf 52232775720983) (lf 52232775720983)) (lf 7852564565)) (node (node (lf 10182981044251920580612) (lf 131950321729612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930775) (lf 8855419057754612645974) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980386013) (lf 1153003977911222292) (lf 16980386013) (lf 16980386013)) (lf 141304224522429)) (node (node (lf 14832328853) (lf 1144039658604183652) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 124809334865934) (lf 69823216705591) (lf 69823216705591)) (node (lf 134705543946405) (lf 1153043561135718432) (lf 134705543946405) (lf 134705543946405)) (lf 3162391)) (node (node (lf 1351717) (lf 1080963973643862070) (lf 1351717) (lf 1351717)) (node (lf 860233) (lf 140752723410980) (lf 860233) (lf 860233)) (node (lf 7584194661) (lf 1153030369009254462) (lf 7584194661) (lf 7584194661)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 12282306727) (lf 8855446061760190873654) (lf 12282306727) (lf 12282306727)) (node (lf 909407) (lf 140752723509296) (lf 909407) (lf 909407)) (lf 17114734831)) (node (node (lf 1206973497100812292) (lf 1080962875676033076) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16174686353) (lf 1008926169741606988) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 7231862344203410636812) (lf 118211661586583) (lf 118211661586583)) (lf 17114783975)) (node (node (lf 1677910037) (lf 131950321729620) (lf 1677910037) (lf 1677910037)) (node (lf 9076626847213796245654) (lf 8855473103149164445786) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070935) (lf 1153009475603660822) (lf 14967070935) (lf 14967070935)) (lf 9408965512754617893054)) (node (node (lf 10805797015) (lf 8855256909476329340980) (lf 10805797015) (lf 10805797015)) (node (lf 97322144410151951708749891) (lf 103364160151574) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1908841) (lf 990893084902883376) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3228009) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1080966172667117626) (lf 7046897705) (lf 7046897705)) (node (lf 7583932433) (lf 108864268427334) (lf 7583932433) (lf 7583932433)) (lf 1153054011731804336)) (node (node (lf 139277) (lf 1080963975187660854) (lf 139277) (lf 139277)) (node (lf 1482805) (lf 1135039055815114828) (lf 1482805) (lf 1482805)) (node (lf 12691792317210304249880) (lf 1153002877996924942) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 16443449529)) (node (node (lf 12416458905) (lf 1144031961552699399) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 9371981942711529554020) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 141302345474265) (lf 846773497304055834) (lf 141302345474265) (lf 141302345474265)) (lf 3293443)) (node (node (lf 12819030159) (lf 1080962874132299828) (lf 12819030159) (lf 12819030159)) (node (lf 97926681115941660810297348) (lf 1022435873004388378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257833) (lf 120958897029176) (lf 15638257833) (lf 15638257833)) (lf 3408183))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 15906250917) (lf 8486484160886587736122) (lf 15906250917) (lf 15906250917)) (node (lf 46734814781461) (lf 1044959920871243838) (lf 46734814781461) (lf 46734814781461)) (lf 2007219)) (node (node (lf 10134659219) (lf 1144016568389681159) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 1080987063388209236) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 990900779202691086) (lf 121510733439179) (lf 121510733439179)) (lf 2089211)) (node (node (lf 14698111115) (lf 1080987064797626464) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 103363489062924) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892579) (lf 990893083829141536) (lf 1892579) (lf 1892579)) (lf 3326221)) (node (node (lf 1843361) (lf 837769591886659638) (lf 1843361) (lf 1843361)) (node (lf 8486466154191170060422) (lf 1044959918857977888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 140750643232836) (lf 614443) (lf 614443)) (lf 3547567))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 16040468623) (lf 9372080998813587701818) (lf 16040468623) (lf 16040468623)) (node (lf 65427317907527) (lf 124809469722718) (lf 65427317907527) (lf 65427317907527)) (lf 2007269)) (node (node (lf 12147925139) (lf 138546787221511) (lf 12147925139) (lf 12147925139)) (node (lf 34638307581975) (lf 8855446079352376918102) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 1153009475469443092) (lf 6510338139) (lf 6510338139)) (lf 9445872513899808129212)) (node (node (lf 10805747853) (lf 1080990363466727526) (lf 10805747853) (lf 10805747853)) (node (lf 17114325179) (lf 1022407285298987028) (lf 17114325179) (lf 17114325179)) (node (lf 9003074083391570215076) (lf 1153018272636338212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293463)) (node (node (lf 10773348921001831055364) (lf 981884780365381686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 124807187578918) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 140752253861950) (lf 7315693645) (lf 7315693645)) (lf 3457359)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 9298185933928534933558) (lf 15503646887) (lf 15503646887)) (node (lf 630857) (lf 124807187726392) (lf 630857) (lf 630857)) (lf 2089199)) (node (node (lf 1155211) (lf 1144013269854748679) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 1144034160575987788) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 7231952416195958210572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781943)) (node (node (lf 2214797333) (lf 139646433132549) (lf 2214797333) (lf 2214797333)) (node (lf 3825655861) (lf 9372026973210245202010) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 990893083158052886) (lf 1843297) (lf 1843297)) (lf 17249067249)) (node (node (lf 10805764239) (lf 8264979113515059462196) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 1022435872735952918) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 972880885416919088) (lf 62129454243913) (lf 62129454243913)) (lf 3211559))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 15637749927) (lf 981886979388637242) (lf 15637749927) (lf 15637749927)) (node (lf 6107603027) (lf 14765490275) (lf 6107603027) (lf 6107603027)) (lf 958547)) (node (node (lf 9731956877) (lf 1144014369970962486) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 1008923970718318676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272265) (lf 1153009475066789902) (lf 15101272265) (lf 15101272265)) (lf 15638143161)) (node (node (lf 50031738707987) (lf 1026940570868416602) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909034) (lf 9298240003512342544486) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1153045214564942040) (lf 140750106083354) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 855771900466610318) (lf 9371927873127721943092) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026930679425286276) (lf 1022407286104293408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 1153025970560024632) (lf 16175145161) (lf 16175145161)) (lf 3277113))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12684927117) (lf 8486511182484352008250) (lf 12684927117) (lf 12684927117)) (node (lf 12544308436063486623812) (lf 124809335308356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2056419)) (node (node (lf 10403111059) (lf 117656670355532) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1144039658134208596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 999920073085534222) (lf 122610245001371) (lf 122610245001371)) (lf 1711436586065756268)) (node (node (lf 12550627467) (lf 1144037459110920197) (lf 12550627467) (lf 12550627467)) (node (lf 1548469) (lf 124809334849548) (lf 1548469) (lf 1548469)) (node (lf 59930430971973) (lf 140750106132512) (lf 59930430971973) (lf 59930430971973)) (lf 3260687)) (node (node (lf 15100813457) (lf 8486340043499488362550) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 1044953873423073368) (lf 2056429) (lf 2056429)) (lf 3227973))) (node (node (node (lf 1138699) (lf 131950455947269) (lf 1138699) (lf 1138699)) (node (lf 130853696225422) (lf 125351037141068) (lf 130853696225422) (lf 130853696225422)) (node (lf 103367511432038939215151174) (lf 1044959923018727518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443547829)) (node (node (lf 10256632912558071889926) (lf 139646433067015) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 93696104730989123407855638) (lf 9371972927815693402198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 1153022669609173012) (lf 8523620447) (lf 8523620447)) (lf 14093884496544902529086)) (node (node (lf 14832377997) (lf 1144040758250029158) (lf 14832377997) (lf 14832377997)) (node (lf 17114325175) (lf 103364025933844) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 120958896865316) (lf 57731273252903) (lf 57731273252903)) (lf 3244315)) (node (node (lf 15369281699) (lf 1144014369366638646) (lf 15369281699) (lf 15369281699)) (node (lf 1044953874296258756) (lf 124809335062566) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1974509) (lf 140752253911108) (lf 1974509) (lf 1974509)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p29805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3da633485f50dc31b343704f678aae3d227b2c68f1e9522861b6836b11413b0e3478ec29ec7360468482bb1b713d862038e229ebf2e045f182bb183d3d761e38c689eb700d401b86791c791b8e36686e29e9316c43488f489d171b84436ce8b10d91fde42587f69cbb140c37e47c39cba1f0a7acc86b0e7e0e2a797c45b1e5d3d4633c8f509eaf00cc01b8f55852209a27a9c29b063e0bf27a8c035006e0a8c19682e09e9f08946004f2b9e56017a7a6c05f1e56026a7a5c6170e213d2630a85909e8f146c7684f458d2612e43604f438aaa19dc2dc85709e830d641364f3f86d61b7a414c84b10511d1e42b874700bd3cf62f282910c693c1e02f8f0703e93cee33485f50a9a0b840f785670dc23ce6413885910c93cde097807c9e373c6c25a4f359e26218c3624f33900e1dbe42d876e9e63130403e4f119062205a431c1371e21213e431884f0c9d1d263a4805e9e33074478c87729e5f3cbc07788090ecb21743b24f2f87d212da796c05f012e3cae78b87449e53033c0804f2789ee14142808afa9e4b141c5754e7f89f62bca3a8ce7f0ea13c8e022804904fd266614e829f13313c8617f88730f7321643dc4f1f8ce2214642c88510c9d202e42b880a9e3b1e143acc85b0eb13c6e4058f1990ae1e224f1c36b06da278a402c68908fe20142c04f1790ba1d4278ac5050a0e2bc2789c1391e23032403e4f0f8b7e18ba786c0a104d53c2e3a8885d0ee13c2602f81f71e0f1e4c3a243c380720f0a3a4c74901de21043b44f05896e3a1602f8e8510193c0e14886309e030114141479590ae1e5277fc96f12e601f277ec18904d1387e70f838a9df704ec03e4ef985223bde30c82809cb3388c3358e589deb11241d083d29de708b40fa4ee38db2139427185e71dc53bc60a78eef86b20d32761c6d70c3e3b0a3e6c7cd0fae206a776c24f03e9200e42c88029dd71f5c3e64831909620c2774c151038521b643687c30dff1b3c37f8647067d3b9e723885e9dcb189c142827c9dc7196c38b4e958da60da474a4ee1888213d426445858a9e161276fc6830c1e1bf276ec5e90cc2139a76dc3c70b013b661fd807c9daf1b6c1a78e1b05620acc75b477b90b61dea76ac78b1da73a1402f483f8c161bf22ecc83f0bb13b4630b870e9d9f1a643874eb58db6199415882b31d6a13a2430c6db10c13b3636d84eb02b22186271866506a11cee39d88609d471b4420285f91d450d2e0a7834a902321bc40847038d9e1c0a765c6130e051c5630b87149cb7218443187d290271a1c38047418d9a21b443887410e76217c4098e5a890712ac241434b8db60aac1b9834a9d931b6c1ba8350894b1a84088831a893f129432d849e8dbf1b3c36f8e991d8f1b3c341860f0dfd3b162fc86e98cd61ba2761c3770e213b061be8710907b1d0441e85d8903314442a3473d8e7a2062752c6db1d493afe2fc8ebd8a0a1b3c75d86df10be1d04408886d0fa93aee28284070c261b3c31d863f0dfa39142644eb990c6204a75bc40b1d6b10240134eb38dfa391672288129d6320bc4394eaf8ab2156c0134ead8892145c2744eab8d0a141c37e47f190961fc2754c62710c2218c4224ea79c3a210a752c35d0df13a8e438873b102621b43a0885f0dbe18fc2644ea18c163a7e36786fe9d1f1b6c7474e9d8aaa180c7374e9b8d42044418a4e999d1621b274bc665094d20be42c882e8b0b0f1c2c248059062212c4024e95853e0cfa749c43d08fd3a4622486a10a2e044425346fd8d9e1bf2747c14f06a13a364088e8b90de217a744c61d04413a1e06b80fa9d0b21043a44e8387320f5211cc0370472079c10342e5860a0cda16dc2db0cae0b92740c7651cff21743c341498892138a0a3c1490012051a06ec0dd01b6199a73ec2a5069139ee15183149c331a7c70c4e798cba199424e4e6b8b120fdc7354e778aae162c2f54e758cf20b7a1dec5550ab20ef2739c23b0472099a738c39f07a539be36d85ea80030034000845b076539ae0248e6a9a9b08d41188d4c9cdb012411e807c9cd7088401283d69cd3012c1fb807c9ae318946b84e67866e399633c82e29cc70b3c19b4e6182ee05f4171479390ba1e4a72fc2390092079c11047e790b61f9a72ec7410dcf217c37347cb8d9a1f0c3e587410e7a217c40c8e5b8996133431f8e598b921b9a72bc26d02e60d3a72ac6d50c0219ec3794e539ca61b9c42f87410f86213419f85d50c9d394e2e385cb0c9e0cfc42888590f8d394603884c29c9f10f4255847e9c9b1a4c25d849c9c9705740b080269c93112436c84e908120f52723c86f0f85391639d88709c8704440e44dcb9b96103c6514e41863e0e3271fc111094138f615282e288cb15342fb83b108ca0aec2b44ab188422ac271dc1c31c7309d40e04e378daa18141b286750de538d62aa85709c671a8433347d58d9e184c20386fd0c8a132239fc73f0fa938c61fc86c09c5f1b942e5833e9c53080c03e4e278d9e38ba3e2c6cf1c521d0442f8e270f8a1cec4388e2f8e021c0c31d85c50dc1389e1a086411c4d38b64388e2b90c61f12714c6cf0f8621b41a086470e01389e1a185cb0dc13896367881110261d0439d885f10e21b7c2e286fc9c471b4421f84c89c430e641f98677077d387e3e88e1d90de21b270dc4e70cca0d3a70cc5570c3a087c2ca4e17873e0f6a70ac69b0e2d) (ReplayFast.packedGroup 6 0x1c02803c69d0ccd40162fc8aa486930d440ba8348a007022c0135001853619b47fd4fff8bf23bca7fec2050ae53fee2a7868b10a13fe633686e29fef1d3442f4ff58e8e1d727f9c0f900f9120e21e84829fe30a7c1a04fef8f66193a7f6c2a505bd3fae34c871684c309842f54fe9840a3f9e30185769fcb19ac7a38e8d1c7d3b5e0ac8ed69fc718141b286f89fc310f422f4fdf854a199a7eec6690dc13f6e0fe82669f9f10fc410481f8d223f3a294c66b0d0a12ac40f85289fb319b47124fd78b5a1b027eac39d0775389671284c90b92173c7e9c6e11d321bf27e8c67310a12086335885b1c4a13244388fd0903f208440f873b1c3a1b842e286fc9fa3173c37e4fcf8b5a3f2a7e6ce990dc13f2e30e858e9f930e641e94fc78dc23b9c1a04fc58c361a5c1fa83fd0b1d3f0e27786f09f8304cc19b4fbf9d7213227dec3b30f9e017a7ddc6010cf61bc27dcc3f507ee1b027dbc84f10e13e763008f9c9f6b0ec47d34fb38496170a7d8c247066d3ebe3a287a504193eb623f880310293eae77984cc9f530a741a04d6f9ade36ca72cc5f71cb13e9e7318e3e9f4b081416e4fa390e23ae471f485b9d721cec42d4fa182063e7e3b787389f3b19ec71a4f9b89de1bd27ccc5e10de13e5e30f868f0e1d3e5620288369f27187c7674f918aca3dee22f8f4d8ffe20aa7a3c5f90dc13cee74686e29e5317e47768ef39d1a1b82776c4411dc310142644edb8492170a760c4070991398e22f87fb102939661d885649caf0e641eb4e498e5e1ce271fc4051c4538be0158f4c9c371b3479d4dc98db6395a437c6cd1ca5218e3668e2e88cb19c4232485d8aaa3722402c54f1009216e3668e588ae315542b848598d123b6a42bc04b1c91215636d8e1a8fab14143ea48538a9e3dea426c6a11c7d212e36b8ec0909300fc79448418dae3d1a41dc24710c520e60178eec906f1b44770482d805e3bca172c12f05c9204e367881280030fa400048278486398a1a1c6d3068515962a6856481db00b407645818a9e16020fbc02f03ed07e601781f883eb00bc0fa43b580620ed21d9c03107650ede01883b6812f00ac04b40998056026204dc02b0135040e01f8102820300fc08040ff807e03fa078c02d01e1029601e80a4841f0104107421180820842106c04104190856020821481e700b407941fb805e07ea109c041042503be01680ee8793010c1e447018d9e1c022c1c54f0b051d36437874c872f21bc1cb474b90de1d2a411c86f10591ed643787b48e6b210439a47e190821f823d1c8410f451e5e42087968eab21043aa475f90821d7a399c8570e651fa642b88368fbf215c3ef47a190ae1e823b9c8570ee51d9e42b87668faf215c3f447b38fae1eca3ffc8230ffd1fce41187f28bb3212c2ec41e59096079240ec84b10911ec642c87b08ff721643fd47e590b2209a3e7c7cf0fc9203e3e7883a8fdb1f3c40747dd8f9e1fb23ecc81d10711eb640e87ac8f4b20743d24799903a1e62398c85d0e611e7642e87dc8efb21743be472f90b61cba3c7c85b0f39193e42a864e8f1b214c327474d909a193a1cbc7d9072d07963c781e48e971e340f2405f8e9a017a3a2c74b00bd1d0e3a2805e8e731d0c02f40138e72004a39ac73500251cde39b80128e671ccc00947318e62004a7c7c3b10bee19bc208809504da3e360f785689d971b3c765433f8da60cfa1a0c6d306810d1636983448dcb1b3437247058d9e1c12266c6d10999134636884d089931b4426444cb8da2132a267c6d1099d159e2a685668ad315342b44f738ab23dca7b2c6d71ec93d2e36b8f4a9deb012c77a4eef8db63bba778c6db1de11c5636b87149da31b5c7684ecf8dae3b3a744c0491d113a1e01a8e869d07012c7414eab8c263aaa756c6d91d59052636c81489cfb1b6c73e4e71809639c2735c23f1cd50886024822087af012c1eb43db80960f6a1eac04b07a90f4e02583d287b3012c1ec4e178096385a389c6d70e251c4636b87108e1f1b5c38747178dae1c5a70ac6d71c29139636c84e489c71b6427143518db60d42274c6d909d1138636c84e089cf1b6427346f58daa1bd20f6c55b03d90e962ac83a48b2b155c2ca4113808e044a07dc03501f515ce2aa85728aeb15542ba45938aae164a2c8c5570b21163e2ab858e840f00dc10343bb80720eea1e0c03907810efe01c83be86931b6c1a4434d8db60d321a7c6db069d15de2aa85768df31b5437c46f78daa1bda379c6d50de51bc636a86f09eeb1b347ba4d0f806e343a7a1c5fb1e853d5e2ff8f569dbb1b6476e43bd80720ef2710c0391c411cbe39780129f1714cc2614f8980be03b43b287449f0f0f5c2ac83a10ccd3e1633380e51f011136225844d004d3e0e6af85271bc13cbe09180311e5d3e062f480931d5d3dfe18981bb062d3df66af8db90712368a00ec3a3081a00742294f7b8c1e160a7bcc6530cb21b027a4c557043e3d227b7c6770aaa15cc36182431edd3dde33b85b90d813dd636886cf16413db6025849e9b93156c10382689adf37241c48d6e9c7f144471f46cb86623db22b8c6771c6215c2364c6c90ca21b2a7b9c3f507f20e92798c4bf1e613dc6098812f0d893dbe36086c302760cda7b6c32f00f93dae34a85c1065e1b0a687c0650032081a65accb5082a343a3e1c6cd0f853a2e3668e8a8dcf19a42fa86cd0dcd)) (q (ReplayFast.packedGroup 6 0x12c4aa84a716e624a288bc243040d4336338856305793c9637d8f271e493ff65e28bbf05762dd2634cbd9185a0e2460b4ba398d231c42388ba29ebb092c19b4e858aaa155c03c80770b85333e03980c9018a21725b9c5071eb9223e33f8ffc9113140c27c8a4a8d6b292427e8a54809f00fc0278cba89673a14259458d8472162e3018e3481c304c42498112809f038433c8041198a013c1838cc901c2010c66c8e87196e162c66e8e210cee1acc66a82390b1a339a2c5ce87196e0104662804f060e332407086b508b6162c66a46b58082331444482bb198219dc11c458b81c2010c7108cd8809f03840218cd9009e388466a404f96e632dc0218cd90b16124c66e849919ca119c0708041198a116c02788890a42223c2ae82391982158c15d8ce70d6a3322027c45b19ca119c002804d009e0adc078876d0fda14842594b7381c219e4743491187320efa447c007009a013c25983b70fc220322c5c0e1008233140218cd91cd6339c4478cdd122201e403d81130042035c2c582209223223c66e804319b201046628e6b19ce24448908112922303840218cd90046008406b83d70b1732dc0218cd9008233142c586510cf2388433b911719aa330422d85631221223e0218cd9008233147358ce701c204c408980d70cf2388435b8677196e335466482390b1b330415d8563111d03860208cc5008633645b98b7101c204c424983f5199e044c01190cd0b1a0f5a667c047061e0c2c18386c30b123e1a070d11d197e0104662804319b2449488c8041198a010c66c8b7316e2333c011802101c20884893807b07ad333e0968041198a010c66c8b7316e2044c89381a103d6333c110823b047a331c1c18cc8a24b0104662804319b22dcc5b8830f0616199c89383a107b6010410f8cc4a23b010c66c8b7316e24494893911d0086336402091191989449e24b849b0ccd44960208cc5224a010c66c830b03d644641105125847608f4891ccc70712332288fc7870eca03b288ec041198a010c66c911f1cd64474890c12f0d91447e18783070d8944760898e6b00421b2488dc23d044144662c4858d0d813a1e0958e86a22f081c11c82450b21445635386b10ccd444e0238045039144460b1910fa1ea3ad63328eb4a21b04f4885c44109a1208621f8505104144263438e9ea20f008410350338cea40ca882c6150b6218ba881c6850882389231cc44121f918de31c85db0c6d44062a7885889bb199426e8350a1ff3a3426750fd8dc243ee7468ec0a1f30a6c346874c9d6b13a42058eb4a1ef112424e4e5d8d0a397287ac16306a1409636d9024a1e714240a450f186da3a7a877ce9f0ba20cfa876c5ab0c2a18ba7f7d06305363fba875c829102d1fce3f9882a9c630f0c1fd8e30a1d3142c38750e787f60f0a835c60b06d641aa872cec121c71cf443486e4a1c30a8c33350df8b2e0a1431350dd8cba0b7286dc2050c06099a86cc2a901ee0b7a86bc695065a39ea86ac13509853ff63018ffca1a72ac459440e381c2038c868c6b30d52199a867c113219b038c0708666a197187413e50c1a1821ce2864c2a7055a0cda863c2b1069d43163c481d0a18702cc015811f01e61da43aa8ed300060262860c76f01fd42fe01580b70e7142f616980faa17719fc2bb50b98fba1de285bc45b072a0eca85ac61b0e2d429e3a287ad051507de1158041005e0784853820f0f1e1e4439c85a103ed42ce8488790a1630ecc3abc7cf0ead42be03d807709850f661fb83d8a15b1f3c3b650ab81a241ba854c7d10719384e3128e12a14f00bc2cf85991e1142962f88ea8a1470f943a34e5b9c82396c850c5f1213f19b4370509d8546418274bc6a102223a5c252509b8d3e187410f8590a133178413350978c0a425633e86f8863308bc017803f02363b4a188c3190cba0c42849c48d098542463c7820ea11f03bc3b3875ca11b033c077508b8ece1eaa844c1e9040d421e0768009012d0c2633b857286030c241808666a10b1e54841c753012d42062b683bea0ff0344077507d8ee21d94077507b819e03bc3b1876f109141e60fc907784221e3c3c8476b8f321daa72bc3991cae16b41df50759e2e1d6a839c6030bd5410e0769043020141c606a814502021dcc3bf506f8106025c0a2877b0e9d1bfe70e8e470dfd41b63318659062d41ae36990690bb21f2443a86fea0d3190c32590679d3e38b6716833ea0cb09041034ea99d521b82831c29b063e0af2830c69506253b6601c8ed8a0bf110421e8acea0bb171474f505b8c8e0cfa82cc0d501fd415e3cc8744a0ab1d143ec85a8a0a7110421e8ad0a0a31134250504f8cca1282826c0e5004d395e1f98e56a09707840fa50498cd21b7a1b8c2ab06e1411e21e8460a08b03b4821c7650ee141063d882bea07f0a6c7fd503d88422a4281dc2311da540e62fb900e86e30dc41a85037880a104281ac6750d8140ce302835b0de5405e34a901686930aac1b88348a063087c18d502f8bf21b92816c6450b9e1322815c32d204540a62108a36a04f181437950258556199a80bc679202d408e1518e74a0431cf480fc869203b19ac371501b8cee15da80cc67d0de5212e34d861f1095405e19686c4a02b172c370501385460cb416e5011887e132a807c3b10ad140361aa82a5069d39f61aa8e7ca01710844d54fa58cfe3e92804c6e11d32) (ReplayFast.packedGroup 6 0x74e0ea81d300f9482e723833ea0330d8480c520986d6419c3438683240f27e4902cf4915a9480e8dc858ea0671c9481952018f9a0d12833c5c50b96419a77dc2471df547fe24a8112a3fb213c3db82fc8b271a742c947578d22163a04dc05d00aa026c3ab83b4a3f712e424f51f98ada081a8fbc23702521d1a8fac5ff0c6547ce01887df0e8e001c1d951f18bb6099a8f7c693094d024604885eaa3db0a9c0134fdf8e3e3b4236dc6db1fbd39be30f83810e21054e7648e6f02aa054c75751eb8a9e182441e51e98b5a426a37ac6750de9479e4388e2b1fe1381643388290ad1336e66d84151c0947960a2877b0ec541f6067907ca11b045c84651e38eda1fb425b51e19e2e46d28efc7470eba02928eec75d231544e689c85a4a3b7078410651d980620f9c76951d787ea01f28eac52703a1474e01580bb023200fc8e8c743239f3c5c8b951cd8d561adc06e47518ea202628e5ced3101a12d28e4c7dd00bd471e76991c58f1607428e0c02323813e2e1fa8139091a3e2a8e1c3f907753cae04180b71e56468a8e0c49307a542e685c83c8a23f447c0e851bf87f60eea1dfc3fb077d46f61fb83d68b17162c103456b8cf215aa8ddc081014946e61cc83f3077546de1fc84c2a34702dc8d151b5810602628c2c1191e32040283ec11720fa46128d9c307236308f419b51af8b7217ec3184f658e3e3d928d6c3f507a546ae34d8712a147010c85142d583d20ad2162c2d5058a199a843cf17210d46a61cd83bea34f0b1410342d781f60b1c16b8666a0ff047c83f508187f642023a4c02d0e91469604091a3881e02628d0c5ff2279467e343836d063e387c74f509786c2425a8cec39d078109de13b85eaa33711c4080519981a20aec076456b8ad608e28cbc02f023a00fc1f8903aa32b046406a8f1901fd394603a8e50a32708940f081f8a0f7045c83d4e8183a23a040774fc987e63f228c8c03107d23b4a8c5c087014945f61c28c30a2f339cc137831504413ee66048389183d2dce2938b5c969b023c75748978a4e2eda2a5c32d222d01fe03f86050ca60d9437987190e4a1c9c8ba86f90aaa156427683c1169a152c1369065112e05bc16980f716e53c26023804920d931c613a827120c12dce2f48b730d7231147578c711f723122638c42b084223c2622c0a901252dce32c86530d8e44a47c0899781523aba44bc1cb0cc6194c0c582df0d7a225c4cb879782961e5a4cbc6590cc2012c251851d18e22dca44bc04701be1e5e0a68eae8a9715542ac83c1169a45d433086630ca605cc04f818504aa3b241718c451e121e5c757854b01c91e5e44b888b086622122a5cb81023e011c75780cd01da1da43cb91790a963d3c5fb904b17c5152e329866305c6152c2aa85570d72265c8b6899f138227244e189b3137a1b4c1b7829f1d8e1a1c337843f1f6d265e4cb8993086626528bcc04702163aba784c66322ea19842ab855b009239cc1108eaf1a1f042c0724c4584aa45d433086630aae156c7af82470d7631140248221060e45f2622c2551e112d368ba86590cc2198c2aa855b0ca609ac1338173013e06145a691172286081c68786c700f601dc75784c3021a03925a6c6630ca60b7c18e86bb22f101fe8c5860506ca194c37c86f30e4a464415b871922ea198c2aa85570ab205a40bf817b078209b48b082df20561aec35e8e5f18922ec45c08c3516b22fdc61e83eb00fe0344020822b0246116c79780ed22561d8c3b4877b1da6051405684f916d2069c622407f8cc2198c03f808701062d34022819f22f946460bf918f84da4194135518d96ea048c5e8518b86ca2f228c4c40f016e026a8c3c117230b033c07f51838cb2198c0d2819f0635460613a8b6aa2ff158c5f1517d81ca3aba8b5c3ef07ce31827a7d16b1e9e2fb2784d16118922f8c5c08c3517ee45ac1f7811f0ac601040f080bb1e1145ee093811f170d45e68b085570ab631246048c1f17622e0461a82350172090c88b811f01a20fac15b80ed0ed23b4c020803f17ee2e641838220a2ef1da40774b7396e625928bac037006609b28b9c0b322e3020c04b50658aaa156c832516f834e0a0a8b6c527187945ae118822b17b545a6018802f17c9459e0f08f06a2cb103c7175163a2c61d0a843c765210d458e3b280f2a2c300b40188b84a2bf0b4c88b4b65808200f45b2515d8c4a429a8add15b1826089c600515b846a08ac5f8513787ea44da5eacc7117a214845ea4c718a4e149463851598a4e2e1a8abc0d11e5d30463128c10999f01a46675155815a3b4a8a9c0b30106025c3a8c75103a1445e2aa855b222d4546611840f16a9453e2b18bcca29b0464080514b808600fc5ce51498cb219842ab855907aa128a8a3c6590cc6155c2ad822106fa0c528a2cbd30a4e31ba8a1c5550ab609141034f918bee0ec47c8514198c6116c63a513f979a116c5e844cb89ea1104265513d852e18d289dc5550aae3ecc76d8c68a2731f643a251378aae156424683d6a26b3c5c04b513398ea149c5ec51318b32320a897c6590cc60dec18a512d97da2e2c15d8c2aa25715542ab8adf15ce166457151298aaa155c03380650b8544960cf8314a24330ac1c48c12a23b2f7c2b18c22a2332f4c614838918213ee62aa855712aa254c2cc895882c319643298fb882bb05840ae8eae96e719643308557008e))) (q (q (ReplayFast.packedGroup 6 0x204443287b1202204f491a900d1d92063c4f989af0532039c72442a5a46a3a7427992830cd617c4370885f102238fc29a852d25061c841ac82a502b24034764818f056600d407d806324190a961ac866b0be21b84435873f10ce20a415292af071618946db525d82a2139274ec7211d3a492e2118a3a90b3166442c4e9da4ba3a749258721153d4abe508831f137d3a7691a8e9ca55b058c1b851f1865a404c7d281ef201e2c5274ed24b250619ac2f886e110d61cfc43287b110ce20a4390835924ba284415289bf063e418c1c581ef050a47c484c8e9d162a189472c42a59296253c1ac8679054a39f42dd900d162a39642cc900f0b2e2c6c0f786910c3a164416e8e3d04de497a925c721255a28ec39092ad250619ac2f886e110be204492592af027a38fc2808a5303ae49b61bd926ca55f495c51d52ada46a492a955c3e92395492e39084231476492c21192830cd617c4370886b0e7e1c841c592ab063e27ca925c423250619ac2f886e10e420a1451d885f10ca19ac36692ab087e20443d88359237e27cc831829b03de3fec1338265156a180c04f8aaf0a9a1d343468a9509724ab476490c70566492c73c52ad827a4992955c359255536de6f286bb1b6d4aae0a7834f054a26ba945c3b125154aa632b865d0d8d4a9e70a8a0e8807100c2ec479987021e62952c68d10dd392618f82be8f47488c0e8820f0f461e2a1d4c3a91c914a8e024804b0b294a8609e926ea4cb10fc932527d8172429a92ec35924b9369693e8da4a53f04f4267529d8846275294dc61f0e2d4976275815924b93c7678e81d0a5331e140e84751810602cc3a84d6387060e246b15297a08a03fa94ac0d101d9447e068811f223d4a4e016803108c54a3e2798e14a5071cac3909283251d208e87688230c4d4a463068626a4c7153c931528f8e4e2d12946c2ad24553d367a68568a517118c81b80e7012a062a944c219213917ce337854d080a17cc41485d90c4639622ddc35f0b754a1e20584090e36009c0fe82dca02719e48094ff38d4e0b5a2ddc88f040a436c35d85bb0b7a0a3c7f982daa50b13bc94052838e4e1c84940c423157549fe10c9226a0630dec818527d870a354a93dc0a7019549e61b48ff08fe71fcc81b527782a2143427152758892199a939c611107949c68c2838ca4df1444936c11103850abe15780268687133c2eb8342a403480492b52638d1221423ccc15124c51cde3cc8736a43b0a9c90e526b8c361a5c2c8526981d60afa933c1232395499620384cea4c7142c2758ee2a4a715543018f3d24a649828dfc0370066099270ac61f06fb0df470a50bb8fa60e2a2b9d0bb237e15ca930cf3d237e223a92fc16b05a6099292ec4e324b719941a75259829e496292ac66f0762495492bc43f24ad49661ac834d86ea0d327c7c8290fe23e3a92bc405099d49568758568a4a70e6c2f552518d221642100c201004d493e1cd83ba8aeb19dc2d6881f237215d289cc3ef2271493609a80faa497012c1e88026a493179c274524787622aea411c8231085432e10f90caa0631a7c8185245887e133a229c047008a071a1d1c3a308a5490e58f92418a022c1a91fcb1b0a022c0a91ec0491e0148ee0a7834ca4731b4421f884ea46f058c286910ea46b053c1b8523386da44227dfce5d0882140c7df8870a1bb17fc31a46518ca24372918c2a303fa48aa4ebc9d706d60da44ff49d7948e0db44eb4f938c3a09f486f85908a1f143c7c9522f8c320a442ff863104ce165c0f79228a45b1a1c70e8e471d3e174474a522b843207b277ad09b1c320fdc77a8e7109cd48a62fa86690acd3ade33282a91d6e13a2913c50d244b13ac9105223871a0bec17e868d2309488690f8e4b09c61394228840b004d487e227840909c1486627581d70a1a054427284e32432199410d921d83fa07b290dc14f20194866204840b1c96009c07b818ea42f17fc1334ee58c3a426c10f85971dc94856370885f1c8e0dac3438e950ba23f32909c619052217fc13e823904cd482e42f85d1241548462ff85eaa41f386484d83d387ee0f4a906c4eb1dad3eae2028faaa41305442744fcd9f9a3a7a33ec5f10cf90b5e09982d69d03047c74050e589ee4392839c55520e53e1e0258f86a3ef0fc48fb4fe18cd63f828c2c0d52309222608c81d08d6b222435a50698b9a41a27d3c43f1f4d3ed63378fb490bb177442e51098c1644228ccc1212331466e08e919aa34b02c48d251ff8232454a8fcc11f01dd42de1f190b69caf0fec72b43978aa20e5a0f2c55303c91d2e2a9874a90b3184442c51ed826247fa8d3c24523f1463e12191a6a09708948254ccf8bba333a880c5dd231d42f609990bca13b0cb484e50ed8c22440285ac5fb21d9214e34188529093045c42448418d322102027c03d009d24461f98910a0670fe41de4fe98d2e42d279ec67f1fd13a0e2ef8f3c9cab0fcc741471b855247b233ecfcd221115c62b88ad70be629f22b8c571148240cc72a45718bda2434485867d13660a7438d836515b217d456992090e3e15c28d7c29104d515c630b868f0b7219dc8d785710d863dbc14b86ca8e371c6c72ad20d15b11c6e33e89b3053a29f42fb8ad31caa1c6c904467d8bda0d7c9068ad90cfa29f437985f715a6223c102862d04cd48362fc8a7ca413482456d46f786ca1bda7efc68f1fbd) (ReplayFast.packedGroup 6 0x3ed2082c72b0209356e1d88afe9a0313ac28684e30cb619940eb8db706f6444c93f83129377086413e4859826603ea416c1592019188e1bd90ca8b471b8c229c7b310d5107e0e880411da90a961428632820b0a9420f810506ce114a082c1050e424a0c20f862314ea0a944e8866b0dc6219442f8e470b46289c14e8fa9027a13ac8798b071dea4ae45a045a386d249e439b813d09d643cc58342a5a50604143908623054a107a284c6cd06d20a7c3468e52854b29d43358ab90dc6219c42f8e47054a289c41485f90cd6168a152c6790db2261c4c5927906d204f439b8b070d26142422484e9054a1e8e2f486668e6f0a7c3358dcc8c47107c39081050c450dce1b992368c47261c4c583592419107e082872115724a0c3908105163e19ac28f85f90dc2217c4088e3f24ae04f420f89d10f4629d40eb8623144e0da439b47a3a50604143908b1f0cd617e4370885f1022495c09e87a306ce3bba3d1d283020a1c8420f89d1163e19ac2fc86e110be204492b813d0a3e0dc439bc66b0bf21b8442f881124ae21ac39f88650f62219c3f88405087e1b345138e4105360c7c8318ffb07160afc0f78b41017203ac2ba81d116761e1c1d88f1722e6104220fc1050e424a0c58f866b0bf21b8442f881124ae04f471f84f3201a29d40eb841f06ce0da40e18a270222490a20fc1050e424a0c58f866b0bf21b8442f881124ae04f40eb8e3f083e188e1bd926f2485168e151832d06be3e948098d011675107e0828721250619ac58f85f90dc2219c42f881124ae04f48068a751c8e4acc43287fb105210fc4c289890d9a147c513829f10a21a348418b3b201e39641d8823108be118c212841f24cd0cf61bd8ee4854b0a9c75b4105a50619ac2f882a50dc2217c723886510ce1c8436681050a1a13ac0a884e509c60524200843b0c46114c1b392b30e6e0dec8f8833d10a2168c54a868d13e5168e33585f10dc2219427581510a1a0524366886710be391c27284010e6e47c419e92b309c610ec428882d049e075c6db886b0e7e1fc4414851f1376168c3d18a23117e288491381ff0ae920b634592b91411114e0a884eb0a1a138c33281d71b6e114c0e192271d0e06340c7825f24564ac239bd2b30e6d188e27581510a1a075c6db862306ce114c91392892561188e36685f11c8e13ac0a8850d09ca10042f381d71b6e052436c883125661cdc3118901152a0d7c9299219155e216455a4623856e13ac0a8850d09ca100427186650876179c0eb8db702921b64311882d065a0dec830845324fd20b6335835f24a634f45108aff067a4a92082c105080e1c842ddc423153d0416152882d08464a0c33585f10dc2217c4088721020a0cec9228a9e820b0a9441683670b76075c941866b0be21b8442f8e471022219c39086cd23d6356c911813d24de04147118b1b23d2183458a854d0bb10416279923f0386071484d8e19241e041405385b7002a39a2911c3450c9a0a749114d5b85460cb484e8e9b1946388c10f923e9947087c58d482d88464a0c33585f1054a1b8442f8e470e4220b42eb833f053a26bc94185f10cd61b84433882d0e4216ec41484071ab520b62dd842303ae4a0c33585f1054a1b844328867103a1c8441685d119464afc09e833d06f649bc77292b6a57f19ac370885f1c8e20447e38fa90c9a488e26789be994719ac2f886e110be204443388291ab610fc65184ce905b17c4370885f1c8e4acc43386cd0e6f18342ec45bb88460a9439085bb06d227ca2ddc423250619ac2f882a50dc2217c72387210b76175c95f45bb854a4a0c33585f10dc2217c72384230e424afc12785bb23e20cf454f843f0e6e4a0c152866b10de1c842f886e110be391c8f8851f105a27cc3d1c66b0be21b84435873f10ca1ee43d8831f1c820e2c15f8287051203ac3d1482d8d1627ca39bc721135d16ee15292830e4219ac2f886e110be391c21192bf153e1c8494182a513e619e415b866b0be21b8442f881110ca1fec366843f099e4a4c19e813f10de1a047fd868d11fa240439b85bb155d1cde152833d04a2093c2e892830cd617c4370886b0e7e21943dc8867103a20a4390851f11fe2ad454a861d0972488c36385970aca48a431383ad0e6e20b2911c31d0d760e2c2c882890412488a95fce9513e5168e72c83b10b4610447d4862507160e3c19391528c4715343114ca386f6328a311c7f1105217c433586cd1cb2168c31185d8a107498400a801b0b75168e128900f1cb20ec42d1883908221e5421b9082a57b1c6c33352bb824e454a95cc66b0d9a4ad295bc66b0d9a2a5455a92b5887a498a959c5d50c960cfa4ddc66b133626ec14f8dcca3e349e47d4899a9b9b10f4952474f8e5e1d3a6adc2a306be47c454f4d0183de403a651c51f056e0d7c6e785370a7637346ad80bb024e447c8a98d01030a328a958c50d244e13ac0a881d70042070c42a8540a55f11b4428524b8a023d82152c2a50e42492a152c5350549431e34a8679065a1b1a6cbcda51b2d3a762b183b49b6f00cc01a818c90ab130425c81128a6b0d9c77842a58e420a9474e928309e617c429a850d14b514d633586e110be204471f8a3a854b0a9474e85350a5a1c846db835902b2215486381911d92102c2048033056624040134db7854a3a7429a852d09e61c8454f8359250619ac2f886e110be)) (q (ReplayFast.packedGroup 6 0x206c775934c873f16542c8839f07a54d8615883508b0b18442c2408d811a009a824c5f5209149d636c92748c7f1934322863f24170dac7e6d0671f9a482c370535f8cf200dc01a82e09cff3c9c73f4201881608029aec04122cd492692487168ef703443bd535b87ee0f528d7c5ff235d4d662fa90fca6ab4d5472c5357855e3a441fa8856a6ab3ce476253539daa29c67228a70a6a3108c542534f86da204a9a6c36b20b54d2e74c8702a08f12ac823534986da3b1c271505b8e061c042e8905aa68f146472953459ed221943fd843f07623f94290845e8c2f1c8c30b4ed18e46144c7685343887e0ec42315045819e045c822532f8a0a3b2a3f9c3b10fe640e28d5d1ab08bd4a0e3429282a517182c38150fd887e43f2944d3051cb146ae0eb932ea1d3144c7294fc3887e13dc87e4fbb887e4a2a746ce8d0e2d3d2e34392889e1b0df428c8e8d82a24922374c5f10dd138c692b8e8d1d891dee0e780ed0ec61da43bd8ed30006051230bc61721d138061b58e9f1d324072538c6130a0a1bf2537c40714dd299e28991aa94bf16e431b4a578c2e19f2526c6751f85290e71f90eb207128d61fa83d68cfb17ec2dc862e8a7f17fc78644e3948628d49a18a5f0cfa14fc526872709c6295c2028f4b1f76299c1d88a710cfa4d0c52f87270cea14fc526868f1c6214047004fbb8cfa4d0c52f87271f753d2e9a18a5f0a7e29342898a7194e229be3098fbe89c74d0c52f84e30cf929b628c8fde93bf1a1441f467d94de290c335867d10be3d1c51a467d93be19f453849df94de1a3c9a28a6d0e3e3d2c7ef89df0bda17d453385b9111e3dba9a2c5f113be4cfe1c0929b8d1e4a6a4efc53f149a13cc28c8a570882277c87e51ab86fe46aa33ece1d0a7e3aac526453fa67e299c9a18a5f0d2612e429f867d0e563dda99fc53f2686297c53785f51d6e29c475e933e8a7f19d49a2934314be3f0c2f685fd0a7d4d169a1872714bd4d0e2108a34a6830a6c339884ea67b1c0c42d88708cfb29b453785f10cf94cee34390f08a7f19f428884ef0e4e12e429f467d94de12e433e89df8cd6290a33eceb714e229b499e89df26760db433e533fa5e2295a99ec2af1d7a295a99dceb70c2629c299cc68f0e2d459e1129166a66f473407d533580823b4a999cdad19f6116c6d44dbf870e36fa078c76901e14cc672c83b10fe54cbe2548546869b053c1a6532d90ca1b82995c60d21494ca622085011d814c9e9148f391ed14c962808f28a647033c3a4532185224c7e1af90da8bb310142ec531d8882142280ace2b0e76405474a50b3844a42ca90cc6d12431403e337900ea6370fac74e510389f2440a93bc4eb24ed4bce34292f2a00f1b6480350398cde40e2906c69924193fae36a8fea9cb319bc72c518f83d2463a98cc11f0e91138e27781510a1a138a98bc6050ded404e34b90129f7713bc7dd5315887e10f457946018c0215ca821c11720854c4e0a881c0a087033c82153118a263e5a987c29104fd4c3656684f915ad4c2e27692cca6132cbc27c8b1ca60f1ee483453059e721b82981c29123e94c060de827ea2df06a48b74f038bfe186478152ff88562ada86fc88f21be436a201c5f908054bf627f8ecaa1df3e6428290eea5f70fc43a352f98c320a4413e52f78c3209fa859c1e1216607e297ac40f0ea13e6630985050e09138e27184e50caa3e62979c6130a0e1c12944c29f06de4a2234ec5e10bce18c22d9c69d0c3a16422c7c2570bd50f3e2d9869d0c2a0f3c2c752f189d64b32977c14d01520712150c55305421d3233fc12b0225080633f82009f9b419c7e652e9887e1732803c557200d005e00b92e8a0bb1f0c19f45cda0ba171c2e68fcca5db061413252eb8be21b82974c06301f53fde2a68ff71ed14b9e0238045037d410682088649f9738d48dc8fcaa00f112480352e59e8e3a6475552e39c561cec80a833ea477182c33e435d86ba48ea887c1630a2e443a82ec6cd109e2144438886520b939767228e5ca5c30a74160509586c6425296fc0a305054b762ff8268a5b71994156840909d14b6643287fb08c1417682e86e082af055c20584e8a5af17fc13552d5853a4ae2969c29d1fee427a968c3c107fd4b3e5538423165d4b1696289a8855f1a8422481110a2e1282156c2ad055d4b360a88148a59702bc0e852c986d61f12963c4ed212d4b1621189c4a5871a6433341498a2e0522100c57304010b261648666a58313840ba84e89f473e8c380434b86ae0d2a901c61524053ace7598e3e9c870dec72152038b56480c71a52bf8e7a38fa95bce45252d4ac621f864ea54b058c76452978a0a3d82327c6cf0c9d4a268339214a3e31b4c71591f0a507140c7e7527f86f639ea877ce451d8141a63e390ee8c9f41a432788511dd643be43990eea0d317548345239a47221c2939cde11bae116c68452118c324842921c3f7093d48de250849f08960f52915cd6d1b8a0e246d85223815e465290cc54f080e49ca1bec51906f9483628d87129e971a6c1bf8f4aa1eb0de487a51f1a566213a879c43d0a11432e2fc8aa0a107033c08b92969f3f3e7c080432b854603e419582dea027186c2c74feb8c0a01fc2f54fb587f20f0a2bbc61f07023faa2b9c039006e15da100c2010ae53e961bc8e7c9dab13dc7b04eb78d32146c729c61f1b9b0e0438b4db7887e) (ReplayFast.packedGroup 6 0x12ce9828564866315542ab882306623ecc35f86bb0a960fec63a8c6309662a1c626840f18f606245b044b38bba116c63d8b8d030a061c136433190460cc42a5832d065e167c28f831d0b3a19643298ccf11021b0439381050bde178c2ee855722562ba449089251372248c571891f17da31cc33490a10c1207cc4338865105220c440e87b10aca189c1d383e9050a0a2413484b30b06160410483c504fe0ffc05f807c8967191c34482bf024612ca440c6bd1102320a667c6590cc6197c2aa85570ca62cdc56f81051ef212fc25c8f8715fe0f1c6364c7f853a0af2604c29d0e99167e2cf8ba780fe1cb25aacb7b08b6302a2cfc8230cb21984331865f0aaa155c329859f22523ecc35f806f16aa44cc63a8521190231ec0b481a3034e05fc0bd8f8496ab208c2ab85550b3e152c7d983fb22d20fdc1ee832d0d7e165c2ce85dd164e258c59689c90bde182463a8bef18da07cc03f8b3321423134433881d0c4e0a14144826916aa05f45ec4b55824e0e1c8e58c5908e20c145d3459f8b3a15542ab859f164e44c4596459f9046320c7bc859d0aae15544408b370b3e0cb44e5897312de152c5f78231095201fc59e90a10cda21943fd8b550d9612ec57f912b087a4ae415c846096ab15544b880ab199e2f640e684331c5e02845b048818a962fbc2b1903318c5208e32c86630ca631fc89d8c7f26f64cac2ab85551d0a167435c93771812147c29d8881181e30145e18129020a02ec1f684b7101a208c2e18223048a08fc5ee8bf1005e4cd2411c7270b2e0fdc41148818a76147c78482e726fe4e0405c8105050e0e247dc8c2711020fb48a1824505b2097c76c8b7d16aa454486153818a3e2f145e883ed046604a419487c10fda041425b537f8a76147c15b9143020a0a24143888107123ff40c38bc891032f7c6138bc5005e049c1f684b7101a3b4c0218041110230945f9823f1cd1302639693770dde30229bec6590cc2198c32f86530342066c7c24c09a656302460f838306f630c29bbc07f26ed4dee2aa855700ea01cc2e153778e5a4dcc396855518fe4cac0828adf0b2e17749bb87e5245207bc133826926f305f488c537790ca3da29b9c10515d14d6e2ab855926b54cae2ab855518fe167432c86531db60ff4362807f0e5a3936082882f88462a1a411c6610aaa155c2968e4d105e2cdc59e860d15fe17c4411482f905e2d0c334932a905f17bc3048627108e2114417873b1ed243b45844edd9c963b72892c6590cc606948925121a2422f5a9b8c1831f014cb63128c1689c319642f486610ca6138263fc6590bd21984329807f09c31b0c363932d0e5a14dc29884e126e2410463f5371820a4dae562850115a14cb632c86530d861b1c25c872c86271964331827504e20c4a944c0d71f0144be7dc8bc89823178c1bd912f033e0a025a0cc1118f116764c3859d14ea262c0a9c5e30bd2198c2ee81528b3b196433186530b3a2d04687913ba6d61b14189831707fa068489d4b4180fe2d02687c6590ca61b0a5a0c72d130b0414573459d8b3a0cb44e8459d863a01fc5a282b70b3a44044c589870ab6156404f8027188205cc2aa8b3b053a19c43308663130a0afc0738d0e930b155459d85f50f624cb22ced371065a152c03f85551676155c5a092890b3616744e8829d04b20c744c28989168a4dcc1e0937597d6158c62f43c18aaa15641e053738bea165c338818102ea1b8446788650f6243348e8903326ce3de28e8cbcd16b62ed4059811f23a14a264e88555167619c403f8b450bea2ae49448ae6a6e34dc42a5898b130e198433185dd0ab615641348171013e060c6878026a6e30cb42ee911704cd4dbe86c809f1d5d4db636283fd1db52d3606f8b4ca6d719642aa85570ca608fc362936987fa170a9b3c72d208304148955035820a1cb27f5c4b9206938ce2f88ebc9c1f1a0c8774e079ada14947074cdf8cde396437088f4919f410437048c785a20cda460c2ad1c651c8e2df85c100f91c5666f84151c0d1a5e34b88cf0846230234bc69711963fac46388d90e461c52463cfeb0d2e232c9b385070972231a9b3c04500961cac705ce0b082a339238ac3810e2947be0258047089247ba34cc69908923b327f5cfeb11961a5e21088c08c37186c34b92a29fd7144c288850d11b2231c53788c8873f187410f839f1fd549262d88756a3830fd48e080e09ea71a1c1b68f529d9b011c02584a68e27492438984f31d9a0dd49b34ecda492058c27993692226444427f8ecd12ad4da61ba92498e2629d492484ff14c149263898a750a0e4bc4527471387021c4a746c1511d591c4e27987130d1e3a32389c4f321ea1bec32d84490e26293c52284fb020a298287ac16321ea19743329248a6cf29d44c5898722214b7e1c38dd2a3af012c8eb52db84124b7a788c407106e3c442c24d059baa341422d8ddca3fb0a6c339831f23f90d761ba835ca00f4d5c8038ead08164b6a429cec71d62214a834c7b120d1417614e866d20b916163448584a57b19e436c85e908164af23d1c6d90f4613a29b2c43d0d0a193a100c44f08a217841004fd1887e3f42933c11120611f0e05b92668c971f0c1a246438c9218f4321864b10dd4d8e7628f3920713a2e33492149c5b3a2c9b186411c594d8e74f863b1d1544261b791089fbb17dc7ee45958bfa40621e9c73d10ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2cf480e85a910ca20d47fd879305361162258c45b09622e2482a81cf03022dd22d3c59f170a31740918c5f20aa073c0c08bcc8b3f0fac1f88c5c88b311645bb919317fa116c5bc445997ca464c5fc44559716082c04e859b1c520a842cf88c708b211542bf83e501e618842d348c78266231a2d3c557013a166c714819b1e9e2b8c35e85a717da20cc5f2878f03c2083a2cfcba7041602742cd8e290b3e11542bf85570336177407985e3048e18c457183e500823d3c8b482a10d7a2fb45c29375031205d40c091d0974f082c150877b830e4dd22cfc5e30bba066c07982470c6201ec105809d0b3638a415085570ab21af422c83d705a23a1c8a4459b8aae156c88d445981e60a845c586bd22c2082c3108557008208ac22c8ae317da04145c28c5d165a0fc409193750b4e203c0c0805f039e3de222cc0f317161cac5c5809d033603cc15086bd0416167c2cd822b063a178c2ee8459098a4dd40ba81811ef22d2403c807b066e18cc15b8355050a1dec5328a1b16660da47ac477ba2f6458444b877b22b12d262ab855907a91166278937488ab316c2b18be68543066c32c8653174e1b041058bbb22be2f5c0798725174e082c310809d0aaa155c61a83eb16922f8c61e82310ac6115422c8b3714422cf42d486e30d1620d4432885f0f263fec150829b03f12fb62b18b7797d2116c5bb4bd78aaa2b7c8bf8c3497772eec8b68ba718b12eee079872b17152e9e35e8b8b81e6066c2f185dd0c5d082e0cd8c830d7a02745c5820b00f20cdc1af8f709717066c5c58c48974b061c63c4b8b833603cc6398c610bba091c121826903362e940c18b8a974b066c11e8c010082091c609822307d200c431085e30246429c97c827f017206945eb420b8336318463983e9006203cc310809d0aae156c1108c0100822e9c5dd8f7104160cdc46382b7059e2e2c5f6812308b6459c49080ab00f9082e02083e90062066c18e809d0aaa155c08a8137026604bc5eb8b8b174a116c56f8ae313fe2ba410582f724fa3d625ddc5e3008a4c3a5d3c19b1906167e39280f38b3e01fc88b82b705a6066c5d38c611716320c39686bd0a3e31cc1f4812308b6478c0794ba78b3e01fc88b82cf26ce31322cfc59f177641045d34bbb97763dc60cd8c489777167c0cd8f710dde05d40c3872d0d7a147c8208c6118e62eec8ab8b8a9ee3167c0cd807f0e5a410463c4ccfa27e2dd2636cc8318c6158c5f7459f8b3e155c04e855b048e08840cd85550ab2320c6318bef1806158c59b857f18da05841ea4bab9ef22f5a2cfc19b0aaa320c6318bef182e158c3128b3a8337027412586bf0d76066c2cf8e85066e2eac66782d31e6a198c32981851cc2152279ac5dd04d9333e32986bb0bba2eac379824b013a167c742855522524dec76c86bf0b2e198c73381ef1eaa2b7c9938ae898b330f461a845b17012eae125809d0b3e3a1419b912926f63b6435d86bf05a22eac12c8cce9757167c894937b04963a1476c809d066e0b4416782b70d7615542ab8fb307ba1afc2ad822117de305c8b080bd18ea300c5c6812326b92d565aa8c0e92bf2e348ab8bbc91ab455c5d5482786d223522cfc2910d7644ea0cdc6bb0cb21774329819b12c225942cf88270e460cd47b891430522304413348278bc6177489e459f849602747428337056e066c2ab8b2d166218242aa8fb307ba167c593896312be1aec35f855b0442165c2f1807f166631d46018c59050a02f413f81a517b2049c8b38c4d104e2fba62cc6692149167e04e819b14361aec1258c5900f20cdc73e859f14c931662ab809d0ab6092c110855525f23eca0cdc6bb0d7e155c04e855b049608840cd85e30506196433086630ca64d6c899916f03321e8c24e8f3483371aec35f8557013a156c12582210cb2178c33086630ca644cc8b78c5903361e8c79ace7f1901316635d86bf2266196433081a9034212822cfc36918b10cc635d824b0cb215542ab86531f663cd4982409d8b3e43dc04e9141030a31e204ed1a10b3e027419885550ab24c1412c83bf229d4c162f185dd0c661aec31a51a18b3e027487b83310bc617748a08b8b18c2453c12c86310d7a1cac639845b22db2b6c2108a86a29f43dc6245141813a0cc435d8291066244ee2f185dd0c6944c65ac840f1869333e5b08c63199e3d568a08b8c8b3f0cc404e854b0b3d333e2078a86981b2eac5d68389175102766068ccf225e02740c49118813b02746678c258bba09a2608c6610cc617742ad855904d2060c04f817120993036198829118212f76117823317b9027632c8653181a1b1c8a1809d06be194c195409d866219643298c0d0d8a1b1c31685bf228600dc784866306be0b7c07b809c981b00dc78483310bc61774606863320ca094c7aa4c0d806e3c2432c85e30bba194c2df85c10d72468431a807d1ee20c525f8cc25071230342bf8bf0984b2fcc2bf8c24a2572f742b18c0aa24b155c2ac849307ad38a65ed856317f1027675785dd04d6027471450f78b2e177419885e3199e18ca861c51721ed3d667ac8f68a0db061c88c43158cb2198c18a826f20d93de68a78bbe9eab0cb414886630ca60b7c897912521b23b760bb81651f01333e1488330939b45b45e448818bc61774319482383124de22cfc5dd1ea9160e2aa85570b0516762ad85591db9160e4e585991399) (ReplayFast.packedGroup 6 0x24c5e68b6b176a095409287bb231645a47fa47e98aaa155c1ee8c6309c245aa3ddc0af230118c618e877b0c620bcc5cd8b8517ca0aec09091610082160c63191670b3f15542ab83dd0b3e1384630459f87ba167c1f287aba24a316a3bdc6630ca6094c16f90648c632e14090822917ca078415d820d0f1e1eec19445c3819e3e222c1c2290b062f940f085c3181618c43bd8bcd0f1e1e6c106477b8c622f343bd8b6b015a168a3cdc2f305da2e6c0d08c528ef718c45e687bb0b062f94029822904ea314c1768329186a0aec0bc8b848c630e14057918118a5160e2c18c0b0b8702e405a85a9979a168e5ad817d1869160e1298c3489c3092431685c288b3047c07643259f0e316a152c22905e6083207ad17d183d03ce01a8edc813b03d41b385e3247a03d415284e1104e0d9c19280f3013a178c2ab836913420c7c60f845904fa0a046028e5f070e30440cf8bc489c303d41b386631d1d0c9607a8367013a178c2ab83251cbe09f473e82a501ea0da422cc55514d601fc53b86690bea155c2718285052229d42cc86091d510c9607986630ca60b849af80f506ce02742f1845900920a84192828088b303cc331865305c24d7c07a83670bc60a0c022832581ee265a152c45900fe0a94148832488b3027403f82a508b218b4396810513fd116604e8458854b178c2ee82a5013a155c5118555144203cc07a84e10b3218cc51344e198560e0c60942a581ea0d9c04e85e3096209f207ac09d01ea0a9422cc6530aaa288407986590d8a40cc63189f3076227fa152c09d0aae03d4511855514420a942cb807f145217d47b48867103a1384142862d08b2289a270c5dd013a155407a8a2100fe28a4152859709c23da44338829245207bc13480f310451386152809d01ea160c2cb809d0aae288c2aa8a210cd24c9c0f781fb050a18b451384658c124292152c09d0aae03d45118555144213842cc8a270e4a119404e80f51452155451085f50cd21b84435873f01e6155c5118599144e0a941488fb888cb027407a85571446155451084e10b32289c3928a290cb203cc32986c70ab23da4435873f054a119472f825317e20fd41ea4465813a03d42d1899b0aae288c2aa8a2109c2166451387251452027407a8557144615545108599144e196407986530d8e12a47b488650ff6219c41485e30bba18cc1428f5913e611944ff42a58bc61774152838e8b4703d4270865901e6194c363903301e6198c32982e1013a15543bd8a2089c3027407a84e10b0701fc51444e1813a03d42aa8a2118923da44338829245207bc5d2809d0aaa288407986630ca644b470d899a83f7177413340f581ea07ec14880f30cb215542ab865326da1b0a150c5570ab608ec110415382a601242f183751e02054a0fdc4e1020a03d4142807f0aaa0a844dc8ae903f62b7a150c35f0541138607a807f08a70a4439641fb863e3d6207ac07f054203cc04e85e30cc2198c2ad85591e46114c5a581fb0c62138413f80a70362069405481b7037a31a4890802701ca160c082872d0d721c8c5ea80f51391160e07b89b889c3027407985571cbe12c489081a118210c9607984e083f70a8403f8453013a198c0798b4b0b06168c5b485a903f6178c791832518421eac0bc8bc48b53165c07986590ca62cdc8b441fb8cc603cc5a5858316d202742d185970fd219642aa865303f6231c60282370d8e40cc8958c0b07d64d9c4b886210e5641540e78b2683f7165c07986590ca61b1c81981790b2e15546a68bab17862efc5e6897107d607ec3cd8793101e1d0c14485a88b07165c2f185dd0b0618cc4e84b4ba6be2272463c389017208d40e580f3118e2d2c61183eb16d2227c2c190a696d303cc04e86630ca6168c1704b4b8cb2165c3298b37a0661b1a463c0f320d91eae0798119023e2e545be80d7035a06dc01a93708b47178c79186610cc6155c2ad85591cbe0b6413f827d015206dc0d8904c88a701fc15084530b460d6453b45a3918e19643d580f30ca6114c363829b063e30842d18f6910ca1ec486690331845168e2aa85a28fd303cc68747ab8b2e231a047c0350ab6156404780d9004d18c62f1827d0962315a229c2b7054218c4079831f185a03cc18f8c050b2e01fc59b86590ca61cb43638621063e01fc14d80f30aaa40cc6118b4b0ce6114c9238b3c88a70fac11a831f053640543e9838d01720a2c3d587e908a616a25a5cae915be114e7b4845321992cde07988c703ae31a43959040918f0adc1508631863e178c79180f3013a17746108c2b228612c4134827f006606dc60845a7836e03922d1c37514d512c62ab855b047e0882150cc310962168c5cc80f3183e0a840d681a1036e2ec48978bc916d2021c13780af17ee02943ae87950b4e41948258be28b4f198c329935f05ba0b7c12a92888b4703cc60f809d0bba155c2ad82f317ee39cc11044b181e60c7c60f42a1808e012415044598c12189a22ac66326be194c9b742a197320bcc5fb420b80f201ec19b40f3878203ca0cdce051ed103ce15080f3059e445a079c2a101e6066c18e809d0bc615542ee84551442082c07382d1118e272c123829b0c621c9459e866d0b460afa105cb8b0d7a2e2c04e855508aa28842ab8b3712e2166c0cd8f4f22d20a8410580f30c422b7c0828b270b3e169c2588b4b170e117422b8c6f0dde)) (q (ReplayFast.packedGroup 6 0x241c48b891b113b11042f890e4904f2f34490894b113a26340358069006e00e4036806f104e3bfc45ec6771fcd209e7ab8827125e22f2413cf57130e0c7c4138f5911fa18949aa4827a4b2209a497c92f26aa23f2497c597213624ba4a5c921129604144b08f570e5925861b18baa929724840e3896f00720d7c6eb83b111f9237e1e38e928b53426c489435b86b62eaa1a9c3531eb50f5604080ad0b5246ea0e3c6770c0615ca00ac37b038e01f400a84f31c2a237c088893517ce25f41ea8e9117da258427b894a97db141427f893a97cf13cc25c893497cb19bc7c84bd783ae070a37bc7250ded25f684d821f0d7e0c4249ac6a10222128491b8665206124be4c3859912f9237e49781c700fa24d446f492f838e01f449a8f57084624ba49ac4f31c2a071c03e8507006a00cc49a8501129613ec4b081d709d605440c6467b8d4219e415192748c0319ec3004bcd86ca2eae3029174838f012c2798e1517560124022804706f6071c74b893909f6075c4b24bbb8092011c332865b06352ed602480450bce0a0a5d5c045008e13cc5d5837b038e13fc28381d712512eae0258049008e13cc35084a70cca0dec18d415b82b60acc7644ba7805600f48aa476b8ed646625d2c419082a37ea5cfcb9f01762e945d3818917912e9e05d8bd2974b2e7c0bf817d18810b7e019855b0ab20b7a5cfc0b7173d2e8e00283a70ac638a488e82f317212e7e5af80bb169e06045ac4b9da17221225cdc46f0201015602b80550fb216925c5c0d11d012e1e1f08ed2970b0f947694b77a2b609547a74b6ba3c21d0a5b4cb370782452a5adc0d10e912d361258ed881e7011c0794b4b8712309a5a4c12702322e7a59bc04300822fea535c125184d28a678e918a944709d407a44e18aaa155c27049a1856e3a1a4cdc2d92285231e32c86530d8d1d8608b93228b371e943b043c1860e166a002c3c10009208e9968c828f7713fc79244b38cd217d425947ab97461eac235846f17391eae6328479173d18c602380df001d16a683a80968b4704043bc87ed0969160e0599184864b196433080470096128a16fc045200503ce06b8eae800b001462f408f808a023a002c005170a061c61a408d9e2e45c2002c005064a308c0738233045e302c3bd8be4800b0c946118121000a2e6c06780f316b60b7c07685a901190b7e1928c23057618c45f240f3800a2e6c067803f064a308c09080e7005a02dc04680ed056e0aec5f2877b2286302c630916b22b90236067803f064a308c090802d0aae15643b187690ede3b4c1ee916b07c2316c1eb846702060b9c17984b117f100161928c2310461da40028be52332168c5da400f8ab61564019808c800b03cc3d58325184604840028b6b10461da407386630ca6003c15b82df01da03443dd8bb4801f0c94073877b181600f46118121005a450c8ae8c60800b03cc41187690f56011c1928c23024200b42aa88c7181600145f28037169a2ed406880ed056e08e48a18c3517f2318412f879b16b63c5c2c1400590461da407987ab064a308c090802d057603b4002800f1e0d231e1928c2301ce1dec5f2919903562ed2079c325184602f40588c0b16d603cc46348238b52208a463c27117f1208e3d583251846048401686590ca63b4c0218c5b10460fd41fb86c6904700b43d583251846048476980431692316a3d5c3dd07da0f843d58c5c8fd31d8c3ac875f815e462a318c25f1869168e3dd8c348b0702d48b84325805a160c5fc80410b5218c46058227064a2f3408f85a3118e429a2d1c82318c50c9619285a91e2e168c8b88bb502d2317a318c63116d61d7c5ad8081064a16a489a475f8c622dac2c18bf90b520104463802d04aa2f941128c3502e22ed4043817d179a047c8ef445981a21162318c63104b230d2318c02d0b062fe42d4875f17ca089446380410c6230d48e887bb82ea317a3afc045064a3c5c01b911704aa0adc5ad908722e2045c5da8b4d173518c661a818118bd16a605b80bb0b51160e4638583017a02c4605827116d5160e2c1859b060e2e6c08b863105ce00b47698775230d160e2c187750ebe1eec605827116d646ec5ad841504aa316c5f2935b046231823ddc555045a2f9411c82cf1869167e1739186864b1dc419285838f76166a192c77101ce00b45fc80410fd2167c5cd81170b060c943a180b716b6198c05e80bb18162f34123825502fa04dc73343259736155c2ac83dd064a1afc63083e518b60f5c4b8c46710910c961ee86590cc6197c2ab865318ba0f8c8a483248b3f167c6298971181626845ad899b230126864b88c0b048e04bc3f480e70cc6095412c8e6693371d6c4cbc0ad237525c62cf8c530bc60a140db827e918f0fb48b586bf18b9167e1b385e30b3e09f2411c6250d7631822cfcc63048e04bc3f48bf9008200b435d859f18c20cdc35e822b18ba048c3a186630ca602ec05b8bcd16b6095473047e997f21fa42c1c22b0b0631823f4c2e70f3e152c8ed8be48f770c1c173918717351e6e020822b0e8518c6020803f17f20c1c5cd45838d76318a079c6310b06049408d8bcd1736011c06b819f01e5160e2c1879b0fd208a402087bb04aa2d6c01587430e723c5c3c7820d0016025a3ddc04117ca45a40f08fae8f371fa43188035045201042f482f305da2e6c629804701ae3abc3cd81b7035a) (ReplayFast.packedGroup 6 0x141c4024e8b81ba493217ac803087a4ae417a84849cff00bc01692e09a17181437c4ca9805600c40168ca90306342a739c43f252539b62fa8f691e7200bc01886690ad11e5e06a8142802b00543cb40f3802a03ca0a9c01502a539a600a937c982300546084331802a0cc22cec0150b391c8e00a87229ccf005495e41d3802a074a730c01523ad230600a88c09c9700548034e3d802a3b5a714c01522210ab600a82ac9c3700548874e05802a48921b9c01506e5380e00a92869bfb00549104dfb802a489a38dc0150e3536fe00a8efa9b4b0054725415d802a05726bcc0151d69358e00a9050889b0054226485d802a21726a6c0151f09343e00a8f808d9700543654d01802a3cc266fc0151e2520ee00a883a99a700547574cd1802a39b264fc0151cd1009e00a802680fb005403e4c838dae4b0a639c5851d624bca632c54d0ce20a6c4274c638b9617449a586e098c34d2c9754c5f823603fa31cc4f50c71317633793449303010c4c045a987da16a262dc6d11fa111561af845498b300bc9ae4c578a3e39fa629c66f26b1311633590fc986b19ac7e14bed8cd22fb248dc0431235234681988d0986317d47454c238cda31fa610c51726ad057e0af8c44983f19bc9a14c138bee4cc23f9c5f70fe5302e2fb92548a5313f4294400d822e00321abc67906ad0f5e1fa83d697f308948ed4bf786f243d2195c67906552fc633c8fec8db719e436d46998cf2436216ec67905b9145628a869897db1b347fb4bcd8cd64ba2201c6cd08052eae2fd9202974b05446804b8b86be497a2f9c6d10be52e1e6b18da496d70db491643918e5618da076c01507fa0924789400d819e03b2001c40f23e61d4c04c8003001a0e421cec39d077d28a62b5898d8b123e1a4c0c0bb170d230e20788c28b5314842d449799abe0e146dc49758e7638ac4b6c29d213e172c19f49678d0a482a4b0c6751d491be633a86f892af3d0c4c549439c7e43ac72c42e18cf20b8249dc44121dd24be23c918492370f94171491780562daa489c0af1715243e0578a2891eb00ac05b874491df090c16991072179236e1f38031017604943a148d1826a0fe426186ab239a0b5c22583ba919b1a8408884a2918702cc8da48b987ce0fbc6fe48b5805a00ac64448b18d2a12e47f581110a22490c49a48a79146359c1c18d5891470e246df42e3805e40ea154c67905520b8a450c11d02010d5e1ab8e3c912b1724372488d802a01f477d82490d85221e0bc816d037d209e2fd85b9061116a6091846f096a3ccc42445a1802a011c79b43d78926038401183d68b2b0bbc8c345738cd63bcc92243918062103c1f38fbc86b7176c136435382ea36c20e3cba519a6104c668406f8cea1c9c7cd406d9e360742035c5fd0cea1c9437940698c2a492201cc66b0a0a43f201bc29b127500d641f80299d324baa00ac35b104e00d401480370072005415b8f511eae3cf41a98bcd114201a445c898112da234434392330bde0a7c43a887310f220a43dc873f06be46fc16d88f5050a0c748078e5907220bf417f85a1086e04649ae4069802a0d4c7ab8f510cf20d6c413866b0ae601a44669215116901a600a88271ea20d4c45080391e7a0d6c374885f1c3a48cc458835f006a00dc8df82db050a0c747ac40338e4a165200ac895038e3d5c0198957179a209c036806b00d201bc00a85a9111a4a2a2d4c87510e220a439d85ef06b616a466f4033912a071c035806d066e2584453887510e621c441487b10f72228c44388270d0e17bc305835b0cde15343678033006e00e414d831f1ea64d0415f845701d635e42b28c9f03ee02d48cf48a7904e48cc451cbcd117122561ad81c70cde209c2fa8f6910be38747ab88a7112a48cc21188a2912b0d6c4138895116a1a1c1b6829b245a4ba480487131285229e42f8e1d10ce20742fa835b104e01ac034806d00de005476f88a712ea426c2cb935511dd229e413806d00d601a403780151dbe182c945836706d63b9491a84e29133182c313488d86d648d44684887979a226237bc5fd0ded180637785370e59071e30081c7111918060e3892f0c022f344b64601904e182c035806900da01bc85085f110ce217c40e8e1d246622c400a8edf0e0626344b345a98b2e166484d897886b7229c1ad891b1ea2221c336806d00d601a40378015104e3d5c48b860b0be21b847e9886710be1a0c40e8e1d12262634381435b80da01ac034806f114e00544138033006e180446d85f71eae18141ad8269122e230c142860b06d61c0c43a881d0c4e165c2cc85a88c03180448748bd84123d9a3b0c03f0ec1229e4538037007222f448748a7914e2fb45f88bab11852fc61ad8f6912352eae4138033006e3d5c48b860b0bde3a2c48d8bab0c0a0d841348887050a467a5f6c85f1c3a209c453868721e2184c4134be786da48ea4c6c3671dc9261e15c846292fb140c794496f880a3efa4b4c03f1f4125867ab895692b732c42078e0292af2f344c0494b89fe184c7e9493b8a9a3c7a497cf5712d115ce2f685f50be215cc4b4492188824392485c5f10dc923f62fc8faa8e1f14ac29b870e904f23f441349038cd643ca47ec68f1d6e0e047378e530a264d1c7b2871909e623f4481893b12ae256c483c66b0be243f2481c037007210ac4a189810cd64d647e189690bda406a47ec9031216))) (q (q (ReplayFast.packedGroup 6 0x17a433085550ca61b5c857835f258233cc2788c7926ea360a072c0092066196433085550ca61b5c29890af0d7a03941af8179030e3a1c6798b9f228e2e845ff8beb18f243dc5e940e58a62002403f80e5035e068c2c5818c81cb14c435e90af0e1a002481986590bc619842aa86530dae451c1af8cf3247a2e7c35e80e502ce05d46748bff17d607dc63c40e58bc60a0c330866301ca02a4669440d807e32e21cdc3f9249d00263908008803b00c40158c9a801300740b8800884b70fe47ea40098d4a002472940918262037a004c01d02da1c6435e86b90e1a1c2436b839b16b6059c0d78ce9215e06cc140828304a6096c04885eb19d6137c2068e1709e20094694822105ce22e46c18009007e346200ec61f0d4a00743868e52992f0e2464b8d98803b00740be86b90e321af499c851904b232ca696cd97170e0e1c6dd4cb389e232ae6968d6a803b187c00e4c978a4a401a00ec01d0d4a373200ec719003a162e28c84f08747096c2f54261995635f46b982311b35007638686b91ce22d6c35786a50d7a1b5c130835f1dba063482683dd1f8a14640d181a71a520a0412d85eb22de00743338d8705ce360c68c803f0012045c08d8cfc8013325c2178d831da61d1c68c87750eba461c07f8009196509865ad90af04c239dc26d83a300420d7c2c54e77859233ca738c6b90dae0e6e1fc8fb507763c7c1cd82609b7b09248074d87847640ea12ec25d0bd5360e2158423154133ae7e28d8299d333ac6744b6396c610545e74d838dae49ac8098e711ced098e13185ea9af717841344d2d9b2e18946964d15831a09640c74c8b805a00c40158c8a99e7162c8448d869973010c65c4ce99a2a33a408d8cf29aeb188421592c49a5b0e1c1c48dbc995735f46ba4c9b9956326a649c0bd192522e61f088b89a5335ec11782371b0534666948d2d0ac63462883c0bb007e04648ec91c49ad7354c3128d6aa00f02ec0e887890f161d1c4c088b899d7047c6754d7d846a08b4119858d1af932ae3128caa9aeb16346ba4d878ab6199a2c6c58d1b0d35d611782371ae9370e8038aa09af735ec1188dc2a1ff1e4c0fc44a3809208ec03e449d893a128a87ec02d22c53456090811f022e345287bc11903ed403e022900e9ad302ac642804500f9356669c8c9d118636a26a8cd591ad2354469981211e5543d61798328992702ec05b8c92990b02ec05b80b119093e6e34a8f9a996702946594ceb824a04646754daf8a4a36ba879c045017e01f2878cd9d1aaa0e146d350eb998e355467d89131a71438e30e92a2a1b3012c1f9807c997300f465c4103819e040a5c2c0431709037e06f81129c6b1d9446d4b5b8c060ece33b8e34800f047c83f8b5b0ed2001c3f083b2a17300fc016873912e31dbc4b884c2a063188439645e58afe0bcc45945df8dae17942ef86d50e5a1ae43194f3794b60da45084f2b87ce3caa6c6c3f50985362605b87470ea6108404c42cd8cf20b343334d51808601046a84d879b12361c11a82271b19361e6c48d870456366a6c4c229046e08cc6c44dc78262398224ec1af093936666cc86251b8d35268188d4880233cbc22d800900223cda858ca83154a3b5454d50a5995e103c6ff5087998e10546d54e0b9c1641d620c841319b141b611782331aed000e1f380029f5b11047d69328a0cf12e440c4a578e3e295a164c6790591163e06a83ed0b450fee29392ba84e709cc1fd856d2352163a828c0cf2299413609c84c2a0831b349694967853a19b44b3503b83d60882818c5251a6540b62ee86f0a037264c14f899ca0070a74801500f818601f2644c0b701763222804c04700920c42803c5991545400e14d89da9fef012411f807c939719bc33989ca8acf19bc2b34ff584e236427f6c46f0b453fae7f3902914c13f9e2118fd1885628c26a5cd390c4a352a7e1c5db2479325e018802f0056325a793c68705f91eee79387ba98af008c01282b48f771eec62b8b129f7b158c1f590549f73275414d899c9f6719b47a54faf843e42727d5c43f23f93e8622084849f3719e419686c29f2b0a7419f4e678812399a7c8d1e722113e26347934680e301c419b4f85887e290c2908f7b87623dec81c4f8186da1a1c14f8b6b20ce217c3724f798ce60a749b24f71881e3242646c40f19193d6e64a840f1ad13d662fc90e31f293d5e5888ee1154d3d4e01580b51da53d4608e83e308e212d22d1c11d0b453d1e05b91b49e7313b47f14f37a346103c8584f3381aa0512798c5550cee199a794cf0109f24afa792c4f91e021c04381873d20593c7e30183089e3b0a8c16e4f1b805a047c05c87389e2704d48db4b9b81aa2e6a783c0ad1e3a265a2e7c6871e021cf427c86cf087e13242e785d30e0a4d044384f0189f221dc765464d8d2216b433b86c2868319341a04eff80d613c25ebc911233a3ed424e48b1a51e13dc27984c50a0a48fc5968bd716862b8c08288b097af0dec571811117ae40849324bd7827a2f5a77dc40521fe3d1a779c5fb0b7218ca2ecc6d10bb13b763528e8a9cff19b473f4ed784860cda75ac36b1d3e21c471588638e761906371864110c53ac6432901c8a17142c7cb4ca9806232a46ea4eaf8e4e29363028a4c9d530db48774ea589de1bda74cc2970c6d076e3478e6e83b307640ed807c9d2f1c845334e8f8e424c42402c60f078e) (ReplayFast.packedGroup 6 0x3b52253cebb0dc6217c1cdc8111c3a1f52164c69309761b642248517259a0544960818907363d0c6bd88cf1ece215c25382c924ea4344357869c92c3145c8f78e1a918304444b0446186b21184357872d0dde366a230c01d09520d9435284490db2131496681510a2e06240c08ead23de055c64984091af607bc5fb846115ae1084541446188c229845978aa51f024d8c50b8b230cee2302230cd4920520dac62b866b203a18fc432885f0ff63874723846120b6034483785251929315e2108ab697ef2cc45a0c42115711a9635286ed8dda2b9c9868a45159a101c31f88b587a61322376cb410dda22d41b58a588ddb2d0433588b514b21bb480e8b9b8c2621b6631886c968322d458f496186f6435a45ac709114710fc87d901c8e13141427b8b308ddb2c7c27f8b0e8d4b2d145728a73163a4c2433fc43f07a63b022decaa926aa2c9a00ec3650039072602286a4803b007431081c9008a09d475b872d0b7a37dc0f4836b06b23faa0f4c42b03d116f600e818102ea13c428b867e839300743108eb70e5a072467086210e5a0f5412c8cae839300740c0817509e2072422485171d9a16f471d467f838616f609884bb0519162e22492c0821b011c08681b71a1d052e32c86610cc6194c3d184f0803b00740c0814a8593043408882c884c30f845ce414b803a062400e81750cfe162c35f86b9029609840db8dba84c3007433f8187029622d424980470b161afc35c84bd07fa032c7fb807d044616f48738d3119ed052e33f858b0d7e1ae413081b7114609842c586bf0d7219fc0db814a84c319fc00e8187008e162c35f86b9097a0ff40658ff700fa16f487382610dda1c2216ac39507be0f22164c2c905a919fe00e81750cfd245e3ac8996917314940e8467f803a162c35f86b90cfe145c1b284f08cff119c0c48187084633a464988b91ade14940e887850f0e1dbc78b89170cfe33ea48bc8491a263d1c64848b999ee325469988b91a2d233e1af82388b1700740c0858a8ddb047c0928cf88b171bb42c584911b0e124c46786251b2d233e2098e0c8b1700740ba86ed003a162c0c48cb08b17162c2338d4b1a32046406a8101239e1dc2376ceb70dd922e64248f0b2369229e06a914c8ddb00743779030800702dc00146eb8c1631822efc1a51cd1163628b8e4a8aef17f48824531824e2e6a081c1170205125628c8bf6891f17dc7dd439f8d3e0e7a244c079266d121e0598916868f19b446742cb8cf2380a0f4c4231551007600e86bd0d7e22e20e4c48f092a070200ec01d02fa48ac29883650c42146c396401d839205e40f48c7b003a05242c681e91ada324c65981c90d260ff42bb8d1f0596103470381d10f0e3c5c6578d47214a46d2165c693090e31f41a341e9839205e40e486b90b1a35ac5a086210bbe1cb435784bb0d26146c76e8c9b05b20b2c6548d291906122c24481e90327010c0c941e99a3e07a22c6c6930dd60724376858c8dd71bac0e486b90d262d0436a8c8a8ddb194c816458d8daa325a1a3c6b3068d15de743848b0cf20b2c63e8666868f43441658e8a856b1b9433592d8849b146c76741c9849a072400e818d034a363a126c1c919c20f5465741c9868e07240d3853083d7045c85c41c9868e18842ef86b90d5e00740e480470346044424a848b021a343c3338e530e5a3664376896109760b5415a81d303d609320e4c5770c421abc00e81c90a36366a2bbc347035214c62bb86210d5e366a206cfd52372129a1a3c18d003b059c00e922a84c3448c1c483d51941053645390f0829735446d3401d803a06640d8814c803b059c0b686930d5e05c435c80cb097a12ec0a685df035a33a40da8621029612247ea8d6b070218846cc801d0b1a098200ec01d081a07a6298900682970d1c0da8ecd002a01f4333814b03d20dfc6cd41e998ae0e046cc414d8d7232aa0a5c0650296053400a80270cce07ac0f4824c9b77229c6aa4daf810e3cca6cdcfe30e5936661b1872c9b2f104c6d54d8f9b8a36c41c18df69b0f384c6d94d7f9d423a9c44c428d851e0a3403e4d1f824a046468f4cfd823e33f26bec173038133be08f811919dd35ce09d84c29ae302bc0598c868e23187c3884cff99fe36d26a8c3851b391c263848d8a9a63354464a4d2b8ca6198c3308d4c9a3334c43128d1c99ff362c2bf8daa99d708a46c74cd38cea409a65cc6c301ba0b5a659c4f111712236063888c996332743128cb0993704d48e183c31faa008c79882cb01f5325e33a8c8b86c63a2a45ccdb10c4a3842004c68f001239ba384c041191632746d48d9d1a7208a479546a58186223233fccf7071233fa2dbc5b700f9162e6b88d548a63325c6d744df89aa13c20c9c03f1a55039606b867e80131a9472987210e321af435c80e500121c3438486d703262d6c298851909e2137c65545318dae064c5ad817f034e0a0426fc2551b0637546f285631afd064e7da839b20e5039699f80090a621c3438387090d721af438c80e50aae440489b819281cb14c407281350d7242bc7288e6120261abc36b8edd0e1a1c1c38c86bd0e1200240c9c4df0a3213c40c881af036639ec65981930505137e80987090e0e1c340d18e7b034e0a048b781939cbe361c16e40e58a621c64004858b032a06740c9400980121ae4072825903122d02072c72100121964072807f2066)) (q (ReplayFast.packedGroup 6 0x496c2504d63893e012c6b14e0d800a2e245dc915718dd381e7f5836b0699041e0888107066d335e209841919ad378e3508de293af275c082836b06da4a744f045b78b6e4942376c2550dd912f625e84bb00f9380e1b686871e424cea2dbc5b50b6d379608289b89bc704448278e9a9bbb1a1c9a94c6d93f20db456d458f8a4e163a1a6cc6d069937661f684b49b9b4b1428f8d75201536ee408932880e301cc0384d9b824633b26ccc421153511a623492ae91bf1a2446f4d8f9c563e526c3c42b207915de39285769adf166458a4d6b88424bfa6aec82716292dbe2208b6e9aa314142838aee9a9b041456840378d1a00da6a5c611078e1fdc418841d25b616126a4c61d0ead2e1e0828a868e531a142818b868de317f439486f088c3153c2304d4786d63de269ec729130934c609790ce9a5b0db44ec43438e763da21a0c34106850ece1d383b29a47197436248fd8cda23f268fc40b08122ed40134d1989e60d9c0b191131c51345e6f08d2708de37aa689c43d121933e614f93071e4d33de3369040912b19ac44a490d8ce62432674c68d053e2142665c61905224372659c1c505ca0702658c9791ba5057633086590cc605743d14caf96d60c7c85440ad9ae202b465f4917a11a245c3b144e789ba139a655c5271a651b2e5dd86ca8117022c10c802699531a545fb4ca18df21cb264dc5f12009325e06891e52529325696f8da281b73fcc06d911498bf0bbc62f4c9188d60f8c25a4c8b8bea432a325c66d053a192a5adc0d52335081e5ad82068d471ab4351866698db07a45a04c6b8cda19ac4dc4c57843e0c425fbc67921c126d633586690cda26d2328c2dd0ca2199473384e6819702840654b878c163aca5b7c60b1cba1342095cd0b02552bae8419046921b0a748f8412b82561cb46f3434d83d22cc2095c34d1c7a04aa0ffc1ff104d04ae486812b149629945318a311d5621c439d8ec5148104ae1a68151032202840c7890d1bba357469e812b1a462bac5b78afb15522b6c2388dd91f922fdc6ea4b6f9f0202ec8ca4aeb95f22a9c56c84711bb23f246ea8f4318ad04ae072812b1d0e1c8c8634857866a215a505d2a905b9254e32a865b0d8124366ee85271ab922c61188fbc8b7b08d4769434d869a16f2420cebb22051f1634a83168e1312ac66d45bd8b7a37746ae85230a3a378a2dec5bd15f2210453146b586d643ba2dec5bd1496299452a86b50d0a3f3c52045bd8e1235746f3872d0f8a2bec589844115b619ac2848a1b218e165c2dc85bc8f8b0dac7c087bb0f8922069908ad28e131c245258a6514c6267c52a86b50d0a11047ec47099aba3dd46f3872d0e122be4420cb111666110428183d31ead1c26384884115f62724220829d0cda14243718a1b10ca498c7a48b2c90831c241b58f811b9e1f14281837b14051f166e78de30f8a06ec0de8d232446332a384c9bd15d6259c58946b58d6a2992352cb871a5a355a2f2c50514150ef6530836b16610b261fe8632852700141f583df18d50936350927e82970d9412682c9000a15540a58153921a254c1d888e882970b24149859d049a052c25d84bd02a61ae438f83590779162e0028031173e2e8401f8c6c877b155c44087091161054e16482930b3a054c24683bc8527052c16485e30bd21984331865f0bba194c25e86930976061c0ba818909e2162c2488d4d05261ae46de8634849b0b242f4824d0bc90a4e14986328bcb052c42082c90aae119c3528491091a2dbc35c86bd09e2322c0248f0917fe2e846338c790bca30a2645d14b173e001401880151742319c63c8c2917720f7c11b8c6d823603547cf4b6f859213c463d41538592194c25e86930976054c0e48b6f082a319a352c2c9013a13c427f8c76877b1a4c1648653097a12ec278815303922dbc20c8c7682a70b2489d814b8296054c164414b8592052c2f4824d8a2e162a0a5c4bb05920ef42aa8557003a052c76d8eb704a615542ab809d0e5a434c63686830c1e29a456e8e011671052e16485e30cc21a4c00e86a5049a146c35e8ecd2672052c88c817d02f2177a0a5c0150295320e343836d05362f32458c90d05291c263848c8306d6322c3358f4b203a217c70e8e471d8e416c58688b11429322e588843f1c1e2caa641c69705291c264b282948ddb09bc0f642938526403a33fc37512c10b261ac8eb705920a4433f4295852a0a5c03e467f86ca0b2425e84bb003a19fc48c828c8cff0b2433f84bb0a2e47bc25e828c8cff007433f86ed163919fe00e86ed0e122d1433f8a7298fb1cf494b48418e3e2102631c37924190b2675b82c898af0ec459248958cda26ca436c6871d510b261ac82c88c8f16e47b744618d9e1a0c7db8ede85031864053828085930d94230886d059245b43238ad9158e15c475e463f8c7e0dac27c8f2507a621c4264873b1129191e27f861318ae129c51f836b1d6a3b2c31d864725c621c262bc421150921b623082c918ae1184309886d18c62c4452a866b1e96282c75a86831e922c32631c505252e129c1e98a6290db315c30984ff18c6108454e8a2f0cd640741b5886c98c713fc76a8421094e0f4c51c4c5788c212a462b8c611daa108439e901f157531862108a9e98af2ccc589866b087e2aa42fc86e110ca1fec22f83a717ef0ec47a18b2690af0ccc03e47d5887e398c76a469da042) (q (ReplayFast.packedGroup 6 0x2d7a197c303001e457c0c38f3486070c0c1978bd286072d74007915f00160014018855501760c0c35d832f228a31bc5f58c79024e08c42b18951238d0cbe0c2800e8627149c5f44303801e061463d41fb800a0e9c32c86610cbe15543298243059e33ca07dc32f000900462d38004801f002c5ae8011228a03ec73180050aaa054c00780cd16ea31ba07dce0d002303ec005801122662f5426a8ba11399004607d81fb02e600420fdc17501f707ec4e681fb22661aec07d824704a606246448f4f04fe0c4c097827f17aa2edc2ab8559060612641ed430396ba001401883a707fe2da46b483028627094c35d8c891e9e2d745db800500622e7c70d83038e863c5c8c4800484ff2dcc5a741fb8b1607ec35d80fb16ba2edc002803104a606245bc8b5119122d4c7a7841e83f7319c2c540fb81f6062c13f81fa85bf1c3413e40fb81f6002c98285e90cc21bbc278872d0a324b02086c0bb017a2f0a07dd1330b1644cc63340f3800a15544708905076224aa047c2d1002d002e00586530cb2023c362872b118e44a400a400b8ca6196404786c50e42231c39591290016198c2ee834f01e6115413586991a1e09d418980f513ae2f2a079c95f0016147c181808f118e450c4af800b0cc6194c32c86c50e563a140858b5d0a3e17742ab855b030a3a1c07d8b9f019a44bc270917907ee2cdc535899b16ee30e40e887850ede2e448cd822517d103665be8c2722ae2eb2047cb5d0a3e155c2ad854b0266457c16f80f301b2023c0b78c850a82152407d86bb065a446c5d48f4f16ca2dea079c00b0a96457c16f851f0aae156c0c888d50d7614b4181832d223603cc5a483c081e703cc072810d25dd0f067a786590cc2155c2ac8b9f0942386c1e083db0f55235600582df0a96457c28f85570ab6151c181832d22362ea45a48e1b11aa2e7c32c86530d822d7400280310aae156476983c1101a119c8de91c717a22e3c7a88bce86073a1c5a4830297232fec8cd8bfc96ef2e441128b92860700141d38bc922622d643a88bb085bf002c2a58b5d0a3e155c2ad818502d615042a486bb06060cb407b911b05be2ddc5b28b99175314440724b99973e2dee5a48a6a8607457c09985dd1d0e0c0c7d88266860717745bd8303037e09c41334b7b96922e7c5bb8c1093372efc1128bc091ab2fbc1128c028a97002c28f854b00232d740028c3d16b200445c0454b976e2d7428f85570ab623544af8631173e266c2a5911b16ee386c0b98a6a9337257c31888d500162d740b9899a96eb3cbc5c4499b973e00141d38c4917022f8c5cc8d0504621d824afc00b0a3e162a2d3cbd116ea455c5d4427f8bc6198433185570ab6152c12a911b04fe09f42d382de91ab1aec2a481730a3e1aec002895f18e9162e0028c3d1702455c5d8432f981e23545bd400b801605b4005832f118e266c0c3835f1d0e162a443cbc104522f12258cc0517ba08b45ef43c196ba001401883c0865f0cbc0058ccf16ba147c35d915f05a2061c74384b118e209c4137888698e32d245cf8f4f1823386c5354b49969238a2535c0050062471c5e944b1a2be3092197c1830015042e71e8a6b17a1002e667872b0016231c89480150a3e0cbc5a8800b118e21745ae8b79199e1cac5db810b09622d4c0208c9316ba001401891c696a32d740028bd116a22dd2085c8c72252198c608831518e2042c6874b6d808600f45b64c93845208945ef4c11918e309442ec35f22850f06955885d17a10cbe667872b0016231c89482590312150419784b107812d761f380048783178c6f9827c865f15542ad8559065e233c04f8c110216009a197c6590cc63dfa005cbb7000a0e9c6678721013a147c2ab855b063a1aec8b5832f0a8213cc1e0818d16f22d7488d8c93050a094c005934f06da387a649c5e31e4600525aec2e70a96002c024801487830cbc2a085e30aae156c12c83c122364c0413e43c184be09645ae8049078230425aec25f04b2178c791827d060a3042197c005074e333c35d916b176e147c018817503120cbc1298b7919123d3c5a9804119262d745e88bdb1e09324e6448005074e1aec8b58b7904a62edc173800a9913196432f804904e20f04695400b800a0e9c8b58f4f00162d4a5dbd17b23192de600280bb19122f445a8c011169d002e020800500621d0c3a28f170f4a08345fc800b23462d42197c189000a0e9c8b580310aae156c649832f2236456c5a9804116ba2f445ba8bdb1cb92d762ab855b22362d4c02080050062392a5a9c00516a62ff40088b7890bb0014018874325563c5c5db88c316b90cbe0c4832f065a2172731c00518de2e240088b5e9cbb048c7824e4ba2f6471a667c549030e152428f8c67831231560028c7507d2001463a8b8d00222d8260bc6590cbe0b9413a8d2a97b700141d38cce976700141d38c751eaa305c5c68123017a2f6c87e4b83800a31545c1915717652e8637784f08b172e7c00285570ab231bc5dc8beb18522e841f4822f063203543ba858b2336119c8de8c669c7b04a40938bc4980b2f746024e2997a204745c74e1b808200fc5c94bdb845a089c5ed4df38bc64c025cacb95178a046c5c74b95823204945ca4d458a4e37ca655ccab1a89007600e80089c271a8418b4d5784562e1267ec1bb029933ae11b8cea99eb33d40928cfc99eb355c0908cf49c1f) (ReplayFast.packedGroup 6 0x1a2449d400f893a1472003c083192d001622d89128007000c0088c408007003c005800500ce001c00140118006003c00285390092019c32c85e30cc241348b78ecc801f0014025804700060c9407987ab0092178c8b74005801e0014620400f800a000c007866302d205ec0bf8015000614e400285dd0ca61af43798010802b39d4880400f800a31040018653001e14ec0b4817b02fe00540ae807f09e1003e00180050bba194c379800f02d205ec0bf8011802a0574278400f8006147c0bd817f18a90016002800b000619642f18653001e0044361853d02fa06040b381790b3a177c00a87170f7631da00ac6590cbe026a008c0050d7a007463d400f800a002c00183fd000f075c8264005800605e4003800f0006060400283a704a615540be8c6f18f22d7c5c49375081e116c53f400f800605e400386530cb2003c36280030c5a096403f865f00221cb472980150137069c0d18d2a801f000c0bc8007000604dc12c82490bc6059c1af8c1719123d748c18282800f001c32c86530d8e17740fd800f04d100460eb8002800f000c0bc8011000e198c42e82e0803b06040014011a2863094007c17d0005001e5ae80030aae156c19886bb02c22da400382b705a2405c167911b1765001e00185dd222e05f4134400380220074331800701ea0b7412a8003001e1ae404d804901ee012c149803b008e03640228b63013a05bc620409d800a00c45cf8b95013903d60038011003a000c00786b90136005c06ccf090092011c33185550ef60b847af888311222e8c624409b800e310404d801d000e05bc0c280f50d32036468740f781ee08dc1158bf281ef30ac1148c0081b30044003801d04ea036207ac09b1d0e06140b78011003a0c541508e1b20ca000c00786b91e9e2e545cf80071792001401883a722d602763a38753000a2d644618bb081370074008877b000e3d7c3318003001e1ae400283a70cb217742ab855b22d6026c0c781950c6245e45f58cf517fe2e7c62c409b803a00443bd80071ebe198c170809b013a01ac6e6409d813613c400880030cc6194c33086590ab615646d287a3226e0434003800f0d7200141d3916b003a02740dd80d981ea2f2204ec77b1ebe00140188b9f172a0c541508f4f1da62f245c08bb10ed2116204dc0030022130425f828c803b000c00386bd18990046001800f000e1af4897400f989a001e00e85570ab2000c0058a350022043412980070306003c35e86b9052605b40028bd3185234a45af8bb9024a103c243401d800e155c2ac8003001628d4008810d04a60014018800f0d7a1ae404d807f17a62fac67a8c79017622c4310801d0e59026e008800f00061ae435e80070aae15640058a35021a094c28f800500620e9c5e98cf51a52401a008c0070006003c35e9118801f31ec003c187000d002e25c814a800f001c00186590bd21984329800b0d8614dc3778175013a002c00186590ca6001c3618537001e14645d0400f800e003c32c865300161b0c00185370dde114a007c0030cb2194c003800b0d8614dc37785e90cc215540ba800f0022233c04d809d89d213c204dc5e305bd00462ee8efc801f17742f1800b0c66000c32c8653000e1804361400b800e000c35c800f02ea002a007c5e30aaa17742ab877b048a18d49b4400b800e000c35c800b0aae1564007814b146a04340028bd917de2e345de8c2d045e38d48cc400f8016000c35c83fd0cb2194c260852b0392320420c8b708017001c00186b918d1001e0ba80030d7e07ec35e85570ab2001c0a58a3516d206246128c891e9e00140188bd9171a2ef45b0811f1e55001e00186bf0d7a178c2ee862f027619642f486610aae156432984b9097e14ac3878a3509d202746408d5110460724705400380163104003816f0005001e0039145001e002c46386631cea450c00181731e69002e003800302ea4512003c003001600142aa81530029000e0018c41000e000c8a2800f02160d3a003c003228a060c7064003800e000c00788c70b2e194c32c86c501b218b4270912907ee03ec008810d04fe00145ae810b00fe3cd40f780f7179e02dc20783951c5e026c9938d6a81ef440407b8a231a1d04365b68271166d03ee0078003000e03640c288c70ca61964362862d2252440407b8d0f04e203ec511888681f7003c46386530cb21b1406c84e107ee18b48948003000e061488080f71a1e09c459b8b5d0216001407d8b4f016e459207dc00f118e194c32c86c501b213841fb862d2252000c0038185220203dc6878271166e00145ae810b006202ec8e340d9800e003c8974011830a000a003c1870007000c007912f0ca6196400786c5118e18b414286631cea450c7af8597001601fc4e685550aae27044e189b3138a271c33784648007194c32c800f0d8a1bbc463800b0cc2198c27884c50f46062442e82e1000618b4197870d000e09fc0088ffd1b99004605d91592156225a003c00f000a00445c1838501b1000e007810b000a0434258800704fe03ec5ed800281f700141d3830322b2225c189915123321da43aa9172800f003c00880fb021a2d7400283a7181a0e245be8c2722a2116c003432f8c5a1cb2181c4b116ba00141d39159112e001c22d8b4b16a9003e007830302da0cbc6204303801e0c0c197914503220b447438b49069f00145e98bb925ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16648638a8d1e263e722c5c58b243628b22c5c36b14f219ac80e84ff1735156e3358a78873f0e7c2748a94873f26941cf8a930cda2a2c92c8a2d053a0d841b58fcd0d062a3c7a4842b15210e7e4d28a8b073e2a2427686f71b0d14f638c81da873f0d74516829d0cea0d948138a790e3219cc21f8a9506c213e41cf8461151d0d2e1b6836b13ce0d2c51644e98d1e13a48748a8a89d31a3c737871f1b0d0d864f38a7906de3e04549867506c226942e784e886c33e04549867506c213a679c8a8886c33e04549836100d62a4491988711d723b521a4c8e10a1a05446fd81d709d6070c27285e709d20d2474344e99a2a26ea1a4c8e1246237ea197c1fd065d09fe79d84c8848b17c431c41fb86d62a7a0e4c42b1b3105e608c80d8821704f40bc40a7814e01c429b852b021613ac1a484b914ce0dec0e481fb0b7620bc33592eb10be20449948423152907ee71984e88393072458f8ae7160e07ec55c41c99aa237e41b584a714b1042e05380710a56042c2ee815b10a9042e74784eb014e01c426084bf0972091413f810b039214f45238ac5263a19b433489b915be0a3498f453d8972042c0e484a90cd64c5429e8a3b264a294a29ec369053e19ac2f88903152a1b9443788650d021a2c3fd8b0308be162c6ad410b8c16156c29e810b12de3e0451e427f897209fc4ff89f3141207ec508427f8972182c13f866b25d6217c70e85e31c6628022f1c6852506139c750427f93ca27dc4b789f4848b12e42f1824514ea2b9c4818b06848b178c13f82448bc7289c4fe8a0713de283c335897c8bbf17e42fa8aaa819719ac3348adc814f155c25f80a709820a52053c72b0aae130405386370b821c8c35f8a5f0d2a17fc05080cb25ae09a41af88cf21120c5c0db90608bbb053c1ba81c28b5b0f1c03f40a78aae130425f82950aae14ac26084b90e563a0c31b86b30d521c8c22a927b014e35f22d3c60f0d0617e47e945598d1e3b422abc0710e56332a273c36b1a5901c674784eb09de01c42738b1d09d613bc2118a9c89cf496403884ef09ce2d145728a730aae0dac2ac831b1609156621f868521dd155e277807109ce156457244e7a4b201c427584ef09ce16b4305831b0aae169c18d872914a20dac78a84d48b5b01c494244e789de01c494085ad087e139c2d684ef00e2496494089e30a0a13522d6c4ef00e24d422d3ca6f1525156621f8b4510da28922abca8512de2b0a273c86d13e101c6275807109ce2c7c54d8acd0bf219ac2ab8a591f020dac3728a0f0dbe217c58b8e1d1c8e426c70c905b07ee13cc49a8d508aaf13ac5668a9b1d8a217c70e82930692283a273c07109d6155c2ac84e709d20c6e288884d0cca1a84088837b25de0c6a274c60b09d24bac42f8e1d10ce20742f885a706f616b41b58ec71dca2bb22d6c60b0d0a3ad22d3c60b09d24bac42f8e1d1d5629222cec36b06f63b1c7728aca89cf296c54f8ad11a9a139c40c8af289cf19ac9758865202e139c4df92d5163515661a4855780e213ac92c81c90c1613a4975885f1c3a155c884842313d1155e91989d88a7b27dc7c08a3e8393296c5688a111a9a0da439b906715e501c603884a715ce2ae44c281c883f719ac99240719c6601c45438b871216217c40885570a8d01c603884eb0ab214f41bd8e31027a49bc762885f10224ca40fd85468ab310141bd890b10be20442ac8ac5109a49bc21d929e8ab3119c9b58eec8637113410c831a8aaf13cc7b0407180e249642ac85571309156671985588b1719dc2d686031f95156e3358be68ab3393403844379d7e2a0a038c07124b210dc2abc27f0a133afc4f7427f84fe3e0451b427f8bf23e0413f443795ce072455c40719c6601c2085c9e51f0228aa038c4eb00e2147c085843f0cd6072451d89f30a12419c54a41c99fca13cc2a3410b8be2291c54389ff06d21b9414f885f1022391c1a0813f02160d7c4dc831f068e396c21b8e808217357c6f08127086e3a048a98d09030a329a038c14f06ea3b2480686570cba0724360824b00e2082c2d081c320ce13cc08585f1188a20ba2aac35517e1152e2808c448a7b13cc7f244e98c7619ac75a8a3e89cf47a484d8b150b2e4d52270d3551629135671f873d10ee4a2a197c693089a0cba258c6930cf21b1416183c08007000c69842cd80060b3224ec0031951123e00186a284bb000c12e448980062fda243c0032229036e00180da8747000c1d14465800632e222ac003219d098e001826284e7000c139445380063a2a180c0030601107e001867a8783000c93a434f80061222198c00324210cbe00186da84ef000c13b42c580060b1216bc00305ad0c9600191cc862b000c893431380064092071c00301c5037600180dc8607000c2f542f58006199a170ce45265d0b7e2828a711ec10b761ca83c88543186498142938c264cea140cf81269109fe75e8a74849b182c9a5890a848b3e0452c410b9216217c70e883f13be1a1c4f3810b140107ee0828ac48393195c69141798a062dba045c04501150586273886082bb1c7469e40ad812a02b20a5c29105010436088824c803b046c00e410b9d4620fc31d84050c8a3ffc26440fb807a362207bc66f091d03d634682f480db049c03640f3805a3caa06cc02f116102763378f8481370fdc514407f8a023eb200ec22921e900563378f7a8023) (ReplayFast.packedGroup 6 0x20c23dc16f1a7111ce0eb8d55017636c408c851f1832305467d80cf08e632740e88e810f0a1e1c3ac876f1e2e1d948a69187001a10f4346829b0ce61d343fc8997198e01142ab84a92312117a239ccfb019e075c6aa80bb1b62147c60c8c150c9e36b42958db30ca6447c8c2892f232a3a04239847b1b560a6c33983f50e9a1fe422f910704460c846ce813b21e6191a329c6531b61193e0eb8d551b62147c327865382e634e2327c4a919f6033c05d91851d02119c23886332665191e20c8cc68c7746e46d446398306325231ad1b91b5518ce7e48daa8c2b25c43c245fb8c0235da250c3ed07c20f9c18ccdad1b5636a42468fc881e3033c18c82bb01e107661258c9e806f00dc0ec85b90e563c0a12dc5fb0b723d0c33b872b1eee191c8e18f6b00363a6468041d98ab2041c0ec8349155e3da46dd885e83b3156433581070e563f94762886503b24c9457f41d98ff613cc21f83b1235500de2ac866b0d9a041c3958e8315e64c5454f89bf0bf21b84433886510521fec0ec8a5b006e2c6c81f926314220a6412d8b150762261c81c40378cd62a7c2fc86e110ca1fec4df86cd0c2a01a47b3867d122208e458a83b1006e3f842318a110952039c2ff83590556372468241d9853a240c95c8a111e922c6a083c72b03b218dc25c872b03b23d1433c86c9048e041c39581d91e8a195425c86930a2212822e0c26f1ef916fe2fc89b50dc1076628886330b7e170425c872b03b2151a319c4b90a22173a318c1c7196a116c66d405780ae0742300ce5f03ce3a243ab45eb81aa0bdc07f40fb810200f4059802b01f6471a2b3c8470fca159a2f4ccc505e632ea2f1c5570a851776347871f1cdd173e0238f6c8b9310147c74571a372103620684bb093d085e43287fb10ce1fc4414843f0bf219ac1d890391cb2307c81b845f04620fbc3e1410d99424c5a019c03324b22902019c033042e2b5a004ceb7001100ce0198adb0e3e04322adcf9b2056405c2df90d4821b00cc0ed8ada80670a44019836b0ae2156c4d9835f021915c62d885b915aa4124569410d8c32156c4d9810d0ae227e486385ff059115c67c08032821b15c408680328ae30dac2ad89b3063a0cb42b889f915aa1a1c45e8cf8821b156c4d9810d1f0227e2086c32b218e043426145718df600cc2ad89b3065a31b482488808067156c4d9803315b1156e2ee855b15b615c471b8ad88ae315c456b85cf214115c62c58ad9056e2254310829d0ae2427c432885f10d61ec4723873f0bc627e41b4831f1c823fc483182bf0b920e2a2f1c2b7112a17742b8884b15b60dac36f92048bbb0adc2b8855b15b6178c2ee836b15b222547d986df240d178e2ad872d0bbb1c942ad8adb06d615c456b85dd1f2a41ac77588791d421a1455f930b080e2b1a2eec55b0cea2b6c56b860b06d60a742eb83651e722b1c7df8abf043217741bd89f9233e0c7c88482891c0621e47c8873f24e117762ad8adb06d614146e845cf8c160dac2b8886710be207470e8b6b1d8e27e419e8ad48ab714f42b88ad9213e3e242ad8ac68b9308b405c828b211641fa2bbc6930781156e42f834315b6204475b9329157d0d0e7238e1d0a0a4d3210cc51100d613cc10c834286c73ae494b43438a22145c5878423152d08661b5861304322b5c95b87028433184c38188711d723d8410bc42314f901ae288851b00d6052e2c5834c80d7146c28884f30a2e2ccc0358a1b1626052c59885f1188a2b6a0a5cb13080e25941bd8f4902964be477c8b2d0432085c05180a90c2212f422688cd078a395420e8f430fea0d0c593406b9626156c599857706c601ac1a6457795b610fc14f86d3139219cc7b088151ff62cb42bb834c8ab72b6c281cf61188a206c2e58eeb1d290c6e25c81d7063513a62248e671d59120e1b7829f0a9a19bc42888731d410e7e1ae84e90ab6120c963855b06c601ac2ad9097073e0d843428a9b0a061c044388eb909de42c22ddc36300d62a0a241c361073e13a42ad86851d420d8c84b92c709de120c5378a7a8907120c5378a96890721c475c8875103a182c31082b70906072441b85c921be360a241c873100613f43428483087a1fec43886cf0a9a19bc427829f15d5156e2ad83610cea1a141b28f39134601bc4d393531351162e1b2806a8ab70e7c1b086751ef21a1414e855b0c9e110479c8a7a8ab73de433a8f391d7629ea274ceaf073e0d843428a3109fa1c04439887109d2156c1b1806b085628da2adc9d5100613f434286cf133a3ee4515843d095619cc7498c651ff60f14519881f09c513a61cf8361146228ac34284fd0e0221cc40184ab1d260f1470c83c709c50e7e1b2836b06ba0d841cf806f146213a437a439f80de0dac1ae836114620e7c274c68509da28ac9a98a2e873f0dac1ae839f0e4a28da1cfc6fb0c421814650436186922a4c1a5872706922a4c526834a84b71a543958f431e62096c7bb434986963a3c54a9259145a0d244f3855b1e950d261a489a524b228b41a58e8f152a0dec1b0839f1522182c7008a78873f0d244d29259145a0d2c7478a9506d63d24547904926422a321b0c68306c10d2692c8a2d06963a3c54a836b1f6625d44f3887106f60d249978a8886c33ebc547434b873e2a2c2748a950b162a4c1b1921b069628b41b0837b00d640ac84e8a910412087c54788530b2e)) (q (ReplayFast.packedGroup 6 0x369c06a80770ee203fc07d8c9d010632541b481870f2e05343bf40779b6207ac0c281eb1e2e04cc663807308f635542928db3037a369c0d98175183635641c2807683d71df43b28f17041e34740998cc700e611ec6aa85251b6606cc69c80d5095233ec83f84590ce603ec64e80831e8e230c7d3814481f711ec6aa8133198e01cc2928db3037a36c40c48c9480e711ec6aa820f1a3a046405d81eb19f603ec1078d1d03d633ec23d8d55017604cc663827b0362369c1c28d9d027601cc6d9811902ea11e46d581d107ea185213dc0731b66083c68e81eb19f611ec6aa80bb02ea34e488f9195125e46146d5846707ea35cc18f8d9c80e7083c68e847b1aaa02ec08c803f0266331c0398175036606f42508d391b4e22241c29195230a1e2c6ce82e705ee119c35f8e510276362c6da8e6105c617ea0f5c47b1aaa02ec1078d1d023204cc6638175183607ac6d981b3037a369c1c28d9d11a207443c38f170c7235620f5c133198e11ec6aa827b1a7206c40f5427b826a11ec6aa820f1a3a04640ba827b193a160c3a88467081e3c4c6d4427b8266331c03980bf1cc2365a107c133198e11ec0db820f19f636c41fd8d54849711ac036420f88f6355405d820f0266331c23d8d55023e06e445c8db2841f11ec6aa811f01ce04cc66381b91b6606ac69c87870f121d94405907f041e36b49998523192218d2107c133198e06ac23d8d551e2e05d4098820f0016130c1fc8d59031236c2107c47b1aaa04cc3238cc6826704cc69c820d86a6368a0f5c16d1929053623d8d5519f6047c0ba87670ee641fc94a88a702ce12ac15b831f08ce0b9c6d68d9d0276082c2614133827a11ec6aa80a3183230543af875d0eb61d9c3b9877d03d608240a68d1d037e0464453816706ce1a340998cfb20fe4a547d58dae826704cc6ce847b1aaa1d7c3ad8f171b46083c8368d77029a34743ae877302ce0bac453868d027a028c0df8367038213cc06a81190efa021c057803d121e36bc0a1831f08820832107c25f0ca50836233879502ea00bc41c8747067e12b43e38dad10063c4c23f83df1b5104ce23d8d550ebe1d743b9814d1a3a059c1738132829b08340f5847b1aaa1d7c3ae876719f6047c94a82b7041e0534121c12f2365083e23d8d550ebe33ec08f875d0ece4a5415b81eb00e60c341728d9d233235dc11c864d1cbd07ae23d8d550ebe1d6c3be875d0ece021c05180731b1609ec1c0837b041a33ec08f80d1252a243c0a282b71b4607ac68e81bb05ca36cc6ce84f50a4613e418f8dad001628220f5c47b1aaa33ec08f875d0ece4a543ad877d01a241fc3398145087e1dcc60c8c15230e0be40f58fee826704cc1688da2841b15e46d14133826601cc19b41eb8eb61df43ae876708f6355460c8c1519f6047c068907f252a46640a18145087e4d041b490ba82cf046482c407791a23672039c07700e503ee78c905080ef01dc69c81671b4501ce03b8d3900e60c741a98f7c80ef03ec039847b1aaa04940f58c9d00ee36cc2928751081e18ea03bc20d00ee36c2106c1eb193a11ec6aa82230372347425091d280ef11ec6aa81eb193a01cc09280fb063a083403b8cfd1a3908360278f7d030e33ec11180f307de36a46da89110b5e39520f5c07308f635541218db081f7083c1068d391b5601cc18e82230396092c64e80fb198e0f848e981eb1a3903ee09283e101f5090e0e58242849736c40e5807304870c740c48f7c841b36ac106820f88f63552106c20f1b6606d4106420f841a06c420d8cc6841b072c039831d029907ae0db814c80e701cc070cdb10312368a039cd9d08f635541258db5193a08340398db3037606d468e8d3900ee0fc41f583e5063101de11191d280e736741258db500e60fac1f28da91b560e6403d83ba80e7088c6ce824b1b6a01cc03d807719a2362c02082431aee00bc23d8d55193a02cc1078dad041a03840ba87431e2e36c43298d39035a05bc68e81eb19f503866aa8119024e047c68e8dad19f606ec18281b701ae36cc0708cc7083636aa107c12707e2148c8e3420d9b4e11ec6aa8c9d0166090c6bb802f00e601ec03b8cd11b160784020824b1b6a088c0ba8c1b041e347408c82f7041a1e3c3d287390eee0fc41f591871b5a36a44688cfa841f088c039807b00ee334412582431aee362c0f0802f08f6355464e8da70c9e331c0d58d3907ae049c08f8dad19f6035c32987530f42083410782e701c233fa329d173193915e60c38db087af088c039807b00ee334412582431aee362c0f0802f08f635546d3864f198e06e46d980b31b6a0f5c3c488b887af01043d087472146083410783f11b560b9c2bc83d71b59193e0598d8b008236d404080a50eba1e84106820f05ce0bdc2bc8cff1a3a0f5c6d6812725f511ee6d181811b6111ce24582d682eb36c40ba81d71aa905d62398d1d0a3e05d40d58d3908f633ec08f864f0312454c64e464f88e634740ba8647836e325223dc4731a3a05d40db83fb830e32520baccc702ea34e423d818507f614ac20c8db287f732741fd8dac88f7331c0ba81cb0a3e43ac20c90871b6646e4295933282eb11cc68e8175035a3252239c4731b62061464e847303ae355405d81191b62147c0e887850f0e1dbc78b8647234636a48dc8dab0c9e36cc497847a8c9f36c40b7852b1a722d6c6d646479b62) (ReplayFast.packedGroup 6 0xee0f5854f00c2011c0338689088200ec4ac88af0be2435c3658313111633dc465403b878e1a2401d8f11265201fc40b873d095e12b4418886921da3da4215842d045621fc82a4153a012054c45b88ab115e227445641538c36042e0a981c7021607ae498842b1251071e49e842b1289054e4bb842b12a9042e08583c70d1a10ac107807e80c7018c0a9804902eb23c4210895882a70124215842311d1018e024872512ba108447c40498022012403184f30e4e1cac0a9898302ea14344a241759dbe21c442d891882a7054c279850d128e183c34188f91d6624720a9c4f31dbe21c439d801b0846054c9308f6911d5054e850888480c71c840f5404980220834393872b12f625dc2f884f3122a311428689408023004439080110096011c0a9817500c613ec0e3849f0092249a0e3c17509f63f7c00481c680c700440a9817504b210ac031804b008a019c4a285150986083c66d42598e3e00420bac93d0093054402441538022054c27b85011d6e24a20a9c01102a6012c022817504b2336c2158fdf13061ae448c866b188a314c3ea85ed076625aa12cc153002209640ba804b008e12a424f842b0e3e24c212cc175085605d422084670c364ca440a88030e3e25dc1e38689041e11fa0bac95d1fbe042e019890712b101261c091128023054c0ba80110216012412c8841250600ca12cc50112ca119c031804b008a019c261870912490126085815302ea00440248965127213dc2e784a9124a19ac62987d5085625cc1d389568093054c0ba80110092012c7198931120a01a44108683125901260ba8153002214140258049008e173c75d86b90d261af42c98ecd0876199471283170d0e1a0c459410b82a605d4008804b008e042c8fd89391d7e0d22085c17503d614042038045008e3aac4388eb903ae44340e04011880e0114023899100220b94499872b1306075c08581c0802324744c8895d00223b549a989330d261cf43438ecd1e02096445d401193221414203804b1d5611044388eb909a204f488983670e5a0044034897a82eb054c13d89470096011448e82eb12ba0c440ba427b84f60a9401982eb12110a9621088dc84f7018c025804500ce19ac17c851f02ea0c444a784ff04f6249c261870884f7012c02480470b9e1a4c35c86bd1d9a164c13d843b0cca25047098461054a22b46c982e91b810c4600d8067077647bc18884ff09f624e2188c06700c6147c261804b008a011c318817b02de070217cc2f912ca24f48f789291d5621c439d8ec511d10be60258045008e0bac4a781d7038204f40a788c905f247ec49342f98a0e4b22175c045008e075c98942e58096011c8fd425986ce2eea0a9c72702a61c9412c42a5809201142bf8415198509ee02580451c12105467142598e322594215898a841b1a4487141c7926214544a241538e4e1c9402580490036011402380670cea083412c91ef0d26173c76686b90d7a10ec33283170776071c7ce815304f622a4436890884f709ec47183b1127d09ee210886d11490966022804b00c6019c2618cdb04b210ac1074259806624a479c868505be24f2107c93109562462106c4ff0a0e141449491ef127907ae082892483c30cb43e2418389ee3b020baccd70e2905b63158302829b19e438d82f4826719cc95a41038ad60bd207dc0710a8102d611982370c4d02b66a28d66811f002c25840658c3e0ddc99c404f87ea14ac849401d8ada0e74166401981ae044c8f68472802f333400b818119c1005e6668017199232fc00e8019011e32da00ecd71017209640394019808e32ec067802d02320074173907d210603fc15b80190ee9007601680171992012c66c8049198a011c65d806300ca0cdc15b800d20861da42388d5719ba1afc6734019808e32ec08b80171992012c66c8049198a00646ab8ce7003a1afc1128cdd1982116c0f5401d809233140258cd9008e32ec08b8d5719ce005c664804f1da60f8c07d40178092011c65d85e9003a005c056814d196d02b605a8c87005600740258cd90036040c056813307ca0f7c6738cd521020efc660855d02e904ce00e8049008e331465d811b0266035465e816d1999040e0bd8ce0816b060c666401783c2330400b825f1999005e15b801903c2330400e8049008e17a466282291976046c0258cd9009e321c0158017196e040c3ba8ccd04a601cc05a8f53170a0f7c67381eba34e335200bc2b7002d078615d8cb7199a061c670401d803a0adc0238cbb0096336423c8ce508e23374233831d00c6019c26180170a6632dc65f82bb224633041298ccc803b07840238cbb009233140f587bf003907ae0258cd907c2012402385e910fa32ec23c8ce508e2337466282290236013c4c08ed3197e14cc4578435114907860258cd9008e012418e8311197611e46728cc50452046c34a801d062e1efc151887b130206a465f4175809233140f08047197617a40ba8cb7002e0adc8c987910f1e0a920bac2bb029b4114081413384520bcc4b440fb8d7e3372070c3950062010c118805f0f9e4c6c21980d880ef161c1ec40578ef21dbc3f6878500ae12d2039c0e100ee3c5c0398dad041e347423d8d55041a34e46ac858f08ce11c43194077841e34743c380731b5a11ec6aa811901764752039c47b1aaa083c68e81190266331c03985251b6236cc0d981bd1a72))) (q (q (ReplayFast.packedGroup 6 0x48cc3438871121a35d21ebcd7506d610fc282928b116a21c42eb8d8e877f0d94669872700de18841ce81c9152d0e76211806e85c310cc019410d86ca334c3938fe700df0d94037839d0b1614f40869259161e2a945988ad7077a14141708e3e877706148d7439d8b160e721dcc17324d90ece3508488873b0d941bb839d08420c6a1cec3b3073a147c08683b91c7e42c21dcc3b907660d9439e83bb15720efc78043bb902e18142e443b996820ecc1dc839d0a3e04341dd83bf1e021cf485843bf86ce0dac7788a36877738fc794873d06ce0db41b588771de23b7c4f091e915610ee659d8aab1e520d9c1b58ef114d10ece28f810d03910e9e92c8a58873b13fc28f810d09ee2c7a086c4ed06ca1814086434b8cea3ce218dc319150a0c5c757834a86330c5c1ce8a870c160c64515831b1346428442f8e1d267648d44f2431b873a2a1c18c831a873b0e7429e8a84873b3a3c0198eb7062e17c453c89211f120c4a1ccc15105d10dce0a88c20862f0dcc18b8a8507320e7218bc31713460dcc53c92591456259c1d34317862e28ac2dd8a8506320e9e1cc8a86873b0e7c5434317905a0dcc1cc8a87062e0e7c54243998bba2a0a1b9c3731d6e2a1a1b9ca8324b228ac18c83728637486c515431986d60e644388ec715020e745418319063629fa1cec36b073221c47638a81108a182c2f89233067a27921ccc36b0e7625d47b489a314fe4c844858a8286e7162c542431b98620c6a1a5c42b00650c6e7a489e4863319dc18c8a810d222eaa18cc36b1d8e21c42c58a8512ea4c844d14317894e0c4e18c831306362b441a5831713610d2e18c831306362b445679259147e0dac1a4c033065f25d443892fc86370c6c2ee8acc86370d24189c3131d1e2b42189c319159e0c6c56685f124b228fc305831310ce217c40e8e1d16d616744fb431386322b3c18d8acd062642841af89b0863715645688107157a0c645679259063628fa18cc36506270d2c1898d0b159d0c4e18c9259147e0c4c4fb837315a230c47d98ac9264226c2189c31306e62b4419789b10632496451f836b0522436c56490490c462b2a18cc31306e62b441cc89f7065e0c644d84399959a17c492c8a3f06e62b443058c311f662dac56489b11086437a1b9ce8f06271b741898349159a219c42f882906e62b4438f8a57245e2b221b9c37310e2496451f836b1d8e2dac5658f4913ed0dce36e873b06250d261a4803286970dcc568834b073201bc5674399a4b228fc0538f810a7614e44fb9017065e26c21a5ceff069600ca1b9c37300660e6438f834a873300cc1bb8acf0696295c5648f6910ce20a491743778e32334a1b9c3730e42029c2978f9686e713bc567431b8dba259c18d89b086a70a741b5906918fd0d2e5668349886629ea197d235147e259c1758abc86372b3c18cd21b147e0dac18c8ac90bea3da48248c3110ce217c56589f7103a387434f821f06f6184c15187031f26129497c8d5086330d7c4478f3d24c2165c1dc8a7b0bf24c8486d8acd050a09646bf832b0d0e27da18bc31310be49641af8a3f16d627dc1bd84f106d6373a189cacf205e29ea188c48f07ee1ab42c484971f0d03ee296853b0a6e03ea0a6c0dd10b1003e007814c81f7003c07d42f9801e178a175c00f06350ba600784e880e3003c03842e5801e155a165c00f065d029e00780a6855b003c2db42a5801e12f214ac00f10ad04ae007812a851b003c328427b801e0a5212cc00f05190936007888c848b003c5a640ed801e03b2107c00f0e4508360078e6683a7003c0e94201801e08020f5c00f0b19071e00782ac82eb003c7024153801e0dca085c00f059501fe0078dfc80fb003c38d4067801e36fa031c00f1b4901860078d788097003c76c4049801e1132023c00f19bd0116007883a804f003c013403b801e01f200dc5250a4e37c200bcd9105e636e2008c267031235ea007c00f0022005c00d8045007610ac4744045801e004400b8423003500ee0078011002e00ec0238049009601142868e0a808f003c0088017003600ec02381d724b215242a2869709e60dac126404789d6011c024c04b008a2404492894f20ea3f92023c4eb0092083402340498c1613ac3418eb51c664964464404791da3afc4a0403b8036011c277803a808f006c98b803b884623e200dc01b130629340ba401b82ea012c0228e0b0a22262c498868500960114705850d128a208448c4017801e00ec0258045002e0e0400d403b86ce1b5c5da8fc30c3e0c0a00dc4151bdd0046665800f8092018c36e803b0e5a003c1b3804b00d2006c03383bb1e86004403f8047084223b2023d049084223aa008c96512aa00cc645866b0dbd003e008804900c600ec00786dd0e5a072c025806909e6011c28b806112ca01fe210890080c30184152803280c319ac03089550b4e23a2030c52908420d2a023c04b00d213cc0238061129e228c49240618d06183c75a8ef111923f3c462404792fe25044aa863f1de2138a007c04b0dba1cb403484f325ce04f40a8814f001e25fc96484e2801f04f4279804b008e253c46c87cb24f222fc34a900917761af40074047a5923b7c3a088c88077004428c871f0022186c031804909e6146c085801109e60124031870d0e3e146c0a986b10e0e071c30d8047007625dc49689551166091486b866d1125) (ReplayFast.packedGroup 6 0x101c14e86d1087e1d341f886e110ca1a043da88110b2e388c2b98469152a055c41e860d09ee2ae40838aa882af2a5409e84f309520a74368833b02ae27cc81f8ab50b66082417d84f70b45055e94681111c8602a46b1408d80de0a7401b85970ce215742a686d102ae172c2eb815d10220234543843f0e9a005455d8e230dc213cc43287b1057a0c7483189f321360dec55a85990d122ae454a92130016378a046c15d1022055c12782510bae172c037829d0ce215740468923123e078c2df886710ca20a43d8856905820af41d58121013a034e06980d1099d027639a9176811b1534368843f0762027460590390fe6290c3a68357105611b43ff810d016e02346ec41578aba055c21f831b03d2217c0f241e982ae10fc18d85f7080a247c4918447088a01bc14e80370ce215343688e47107a078c82e86e1068a21940a087b118460b0411b812101de1d8c3c7872f0e9615f4176821282af01bc14e86710a9a1b440ae81570e9905762ae882510be057481c81e58b7e078a0aec6e701f1055e037829d006e19c4723815d002a2aec2fa833f0dc2055c43282f10f62308a0aec681006e153436884050bee20f42bd815d03c6105c52141e3802a2ba20aec5f70da21534202883d0c0e01bc408829d006e165c338855d0b7e133c736886710ca04fc0a088290f6240e42b482c1057a248c57183ab024203bc2c8876304120794397415793e6005455d85f50b2e426c90c8ab482970eb439740f78bee1b84718886710ca04f43f887fb01ed027e1d885f7080a19c43708e3110ce219441487f10ff640e4208810d03e6020c1f780b71e5900de04f80370bde01bc338814b10be055600a86e11575052e04f806f006e101c0a592591475052e543881111f623fc2f78671053a005455d9245027e0504370886710522074914856503e207cc1d783ad0e62052c3a182892521052e19380eb068d027e211803780de19c401b831b0bee005457486e110ce20a4914856503de07c40f983ab0dc2217c723881110ca1ec457385ff123e248c148807d148e186496e826702fa06248fa8ccb013e0d9c35d86a4813f0a747ca834104a204fc39a87310ed21ea404f8d53017a0a2a04fd1f911b60afa03ec359242d00de04f807d157213140a580371575052e2c58ab8813f01f404f40f9802a2aea04fc09f002a314c55d409f89ee2aa203ec43f00de19c42a686d11826250c72c8be5104a20ac1f6852110221ffc92b8c1f021a020c074807d101a1e0425a846d1812050a03ec0b700f901be2ae89af1372272c0378c131cb202dc412882b10221ffc92b8c1f021a020c94a876900fb1d5404b406f935e01f44dc809f10ce3b1403789d2813f26e42fb83b110521fc481c9037046202dc07c8085210a027a07cc5f701f2153420b85d8821b10fc1d88c1f0246117a07cc5f713720ec444d889f0a9a38fc4a18db71486205c40a873d0b2e08c41f887f10ff621a481b8c1f016e048c3a18793013e17642f9860713a203e47b489d281f305742fe862e813f078c0fa407d935e10844e4406f937213bc6f281d70a8a13cc6db84a90a9101262248157001d0056302806f021a4254277853d03d20054086839d11820e7a00ac60506ca043484a8015030a03e429e84ef258e19e4037826b04da0a1412c81ef040a0b4c03e809f00920b8204fc10d0c0a425400a818506ca09b4102806f09de360a03ec31b00fa27b454c8aaf1bba2a8203ec31b050a01262f78621069a086425d86930d8e165c2b38898802b043403786210c0a4254277853d069a043400a831b06ca012473a829905b608140378605212a13bc81592c70c1601f42a6866f06ee27ac54b868724724cea03ec31b154227b46ee8a98802b01bc08692c70c0a425427783652056012416d8205002a01f4219803314262c2c34382de80fb01bc00a860b021a0d9402482db040a07bc2aa8605212a13bc81592c7086600cc03e903906d6209470e87032212179200ac06f021a0d9402482db040a07bc73a85550c0a4254277853d20560fac9638433053200cc5328b1314360f5c59386d3087e17243f9813d0a9a19bc00a878d012a062c254868b03a64aa42da8b2c80930e740244093813e09aa03ec60b14ba29544ed85c910ea4cea024c06f021a181480c909509de01f41548155040a463c0fe836520564b1c36a831b02961b3c243843b0092027c135809313d628c455086870905024e18d80930d0e27544f4836b0695024e367831b012627a451784831531024e04f84f9107e21c475c83d9099204f4200827701250556806815505950d5e3378f4d08bd0aa6302810d212a13bc29e806f043318841a68423073d01f629e8605021a42542779019258e01bc1b28e6505520d5c15186bd066a099c1368259013e05fc0b9807d1fce0fec31083cb1cf210ac10c43fb8226147471d43eb821a0d9410183eb06660b6a1f5c10d0c0a42541018365030a09b21ecd011099a101418d410da4b204321ebc033164e302c55443bf953e10cc5894377885601ba086c10d02970d941bb8cd30e4e052a1dcd09b0d76315a046c08d10110d2e63e8f00821b0d2c08683bf06ca181437c8cd30e4e01bc37d83d7086600cc1b584d509e60f643dd85e50d2604441bd85711b9605fc1dc43d986d610cc019843f07b10f5e1b28cd30e4e01bc1eb831a87b3)) (q (ReplayFast.packedGroup 6 0x4c41c18c07019208ec7308157833e30dc0aac41516cd04a61c18c06824f08ec0234125892630dc0218019022a0f948e44121861a30bc183811b870a3072081cb47045208dc1178bf5188e2f84185830f020504562a8854f08ce124c61b83e50791026e8d380252101016604d8059016a2f1a04dc04d183a04c45a38223046608a411b822f180e2fd46238be106160c3c74383fd059a403c2458b670136029620a8c3680b3013460e82e70aa6153c02c878f04222fd4186805b870a30ba02cc04d183a00643c28385185e06ec029cc4300a302ec45c404d860a0c1c84e8e868033154c2a78059009a2f1c08f812502322dfc60e8b9700320b9c1838e8717ea41dc0524019809a2f1c08c8b97023e2dfc0928c1d024e30ec08a8b47003101360268197172e045c0b28b7e809b014c0268c1d0252048408d8c3b16fe2e5c0d180e51886067c2498b67083630da026cbaf016a2dfc08b8b97024630ec0688051009a154c2a8805b10661cbc07bc08701d7067c5b3405b8d7e311c02d80590a9e15342d240a58aa61534052405380a630ec09180ea814b0adc16980a480a703dc5cb811b183a045c5bf82e700a201342a9855100a62fd411e81d302ca05dc1fc8baf16ae30cc06a80830e9e468a029c11716fe014402680590aa615442a782110f3e1e843ae805316ce06645d780d50e620506041813f82ee2d5a029c11716fe014c043810d82ca2eba052c1f917c1014e02980a481ef0b9c02980590aa6153c0cb819f175e2d9c04380f717ea08442cd80a481ef0c1c60e812101d72dfc05ac17b187d00261489259001202d42158421002a2adc55c8a3706d6184c27f870310e21cec80e8316816b002400a82911ad63e2475b842b0c3e1b5c2108a911536110427a840704fe439433685df24a626aa004c29101ee0024552810d138a03ac36b861f016a494c3348b2281d70024148810d138a0d7c00a872d01d504361488009154a496407b8c9b002a19b484f885f1c3a02d439680eb16620ef4309932f1d562c3c57b933b00160abc50b40b59d6e3e2457b9325161d0026142829101ee108c0868867103a10bc214860d24b228c447288e7193600244f58369016a1f4c39d810d8dd20c6a004cc9b2522165c21784290c1a496451888e511ce0cf46e1888f0c06373434a86770612427c0f7886510d61ec439f8c23016a0c7470380090d8d02d61c5838f024a02d48e340f7802a0a4496740eba4b2005414882851fd60d3470392cf0c26326c7168dd304a209bc13a8d91199a0f540588ca7014a09543ae8d810f2a1e845fc919f2095034e19381cd071901860b18060813f187410f8e1924ce0a0c1e880a9038d025e74f8d190df9025682b81f8811b03547f6408588a2009a037c29106f64b7411c92f8806f02140468a47246a023418d8085148e00dc03789ff05360d7457485f7080a248c338831f068e3f74433886510be21ac3f887b110221cfc15e90cd01a607bc0f9841107de02dc04a8ae70c4a4c641c94095812a17fc7a0408d813e01bc338808d087e0ec401b80eb08be12a42108405002a0d6404b8e3f09e6495c09e8ec9055603dc00a8b3303ae4dcc17c4097902e025c7c784230bfe2d1207bc09f011a01bc21f809724ae04f4764865d0532195c71f8671076200dc075845f095239cc1ac85970aba4aa43608c5d1ed22fb4105846d078603dc10b8dd50a76258a075c359002a0ec42fb8405087e165c338854d0da21ff43fc87fb10521fc47c7881110ca40e481b85db0bfe495c0f78095027a09947648eef05321974155874d04de164407585990d16289a075cec51685027e046806f002a021453b803711a6235c04f40978aba1cf443485be811b021401b806f147602342b1855f002a2aec33886e110ca1ec4831923513e502360428a3b00de19c404687fb10ca05542fa80f8811b19c400a8abb0bea066c00a8abb0bea10fc338846308be153415c86e110ca316c3408407002a2aec2fa86e110be20444328359095210fc2ae854d0da2131492284c9027a13cc2348eef152a2f5c7078dd50342029c2784085806e01bc338808d0ac203ac42f815501d6217c3fc87ef006e02342b1806f03e61584017829d0ce215742df81e3087e40dc086845f016e0fc409f87431e2e45c404b8085240104fe00a898e81d700dc046856300de07c42b0802f0aba20440ab840501d6248c0ae81e30b7e23f47708867027e050422281e482bb03ac491806f006e02340ab8e470ac607c42b0802f053a19c42ae854d0da205743a68445088e131c0f18405053a16fc1a2886704a207963f8873308221d4c05b809682bb248c20288110c8a078c2df84cf10ce04fc0a087f1082202dc0ae917081d701bc01b808d02ae1014408856303e21584017829d0ce215742a686d1087e38fc92b874d027e050400a80eb08ee11b41cb845f0ffa1fec3f88865206e16fc05b9171131e1d3a075c01500de00dc04681571022495c0a0813f0ce210fc71f84050ac607c42b0802f0aba03ac22f87fd0ff61fc443290370b7e02dc8b8898f02bb1d4c3998413072d03ae0378037011a055c4088e3f006e0fc4037808d03e600bc14e867102ba03ac086812910021ecc15f415d8a42109421191cb1312258c083893682af0054338854d150e10fc2b1856103de2aec37088650ff6118c22f80e90576) (q (ReplayFast.packedGroup 6 0x1f3c3b68005172e00f48468b7e807b1f6c018802f800a2e5c01f85530aa205dc0b28b57175e020c06a872e802700145cb803f0aa615440ce81a7175e2d9c06a804a800b004c5bf80b50009004e0028197175e00bc61980310aa61544068819f16ce00f4043872f0fb6066461d8c3f0a72004c826801d87ea0292009c02f186615440188005032e2ebc068819f16ce00f42a980870e5e1f6c0cc8c3b00261f742a7846709260b5461b4005805e30cc01885530aa22f1c00e8b7f000a310c0dc81af16ce2ebc01e80af010e0344398875b231500765e3802f186600742a780e508ce00146218491037206bc24c8c3b16ce2ebc61b83e9015e0b743eb91dc800b00142928bc6800b00145d781ad035e30bc621805b16fe02540668c3680b700145d781ab16ce00bc619805b18760fa45e3801902061e743c392ca800b00bc619805b18760fa45e3800516fe116c08190ad20fd00160178c3300b630ec1f4801d0032153c0728467000a2d9c0db8c2f0122025600e80e5178e2d1c7438679062a0b1c08d4005803a03940028c43005e30cc02d8c3b07d22f1c0188019168e154c2a6803d015e3a1c15b8679083630dc24d8497062a0b341638be1183a08bc04a4005805e30cc02d8c3b07d22f1c00e80190a9e06e45b3800516fe03942338499012312d461b88070fce0b7202dcbc7005e30cc018801d003204c402d80df175e038c62181b916ce00f405780870121038e00e8413238230da02dcbc7005e30cc2a784670922124c6218c3707be0b743f3878500b503360d5841b16cd016e00c8050805f00bc60380c31886068c0dd805b178d030e209808ba37230da02dc387185d012e043872e805f022c017804b08ce2f1c61d852707da02ec61d806d178d012e02d8b67007a00740728b7f005a022c5e3802f1876149c1f680bb0096307400c90c500322d1c8fb8747188e08bc1148be104e62fd202dc08b178e012c60e827500b502462a98551022603343979298805f022c5e3804b183a00745a3813107f200bc6238dbd16ce024407181128123124420c8c42805f04c405d801d0032154c2a8823707de00bc5f082410076403c0638b6716ae00f401590bf0102049439780cd022500be11b801d005e049404880e5175e2dfc3b581208117012c60e801d0a9e15340458c3b07f203b40238127188e33ac1208bf517c2030c0728b7f057642ca061c02f0a9e153408a812500aa1faa045c0c9025a012c60e85530a9e022c251803b17ea088c1248c4702124244419408b87e6055a025c12f048e012c2d090d907f230dc0458bc7082a03aa045c2470b420f740458154815709545f0408b9876149c05d81b90496310a025c0c316ce022c0258c3a811710646218491082a014e7e48c368097030c5b380c9178e02ac097801d0a4e012c5bf841918863ec415b81af223e2eba025c01d168e03947438679058e0c54052401d8032014c61d808b17ea0074097810f186604a4111822b044e311c603804b0192030c0638bc716ce2d5c2938f06825304a45bf802d01162fd4020805318760b9c00c85530a9e08443d283ed02ba1d12094c01d01162fd417385530a9e153406b8e87217a0adc5f0822520f1043e00e808b17ea04a45bf80d7021e089485e8be08253014c61d83e901162fd417385530a9e040c3f187a5042900760458bf500a630ec17385530a9e307411482110f3e1e7400e8b7f025230cc0ccc3e9020504a660e808b17ea08a417385530a9e08443cf8793003a2dfc0908be12046014c61d87a7101e042404d8c468243154c2a682bb03f100760298c3b183a0b9c2a9854f01162fd411482110f4e203c0848c47168e043c6198e871e3a1a5400e410f85ce154c2a7808b17ea08443c7804100a630ec00c803107d21ce461f817b030a2f1c0598b568213153c2a6823707e21692045c30d185e0c1c60e805318760b9c00c854f0a9a022c623823707e2169441a880f0fb21e743e08329070a0e0c15b8bc7180e3a1c09680c904762dfc01d82bb17c209545ab810318660fcc61b804311e9040e2a8854d08b60eda045c30d185e0c1c60e81290332043c0818497089630dc09080b1016e2d9c0458b568207014c61d819902120fb42338103047e0c346178307183a0c3c1858b470aa615442a7854d07660bd4743856b16fe2f8415d81f90f221f9c1e48c37070a327c0648bc68333040c1838c1d061e0c2c1738019168e154c2a6819905ea12242b58e8717c22dfc15d81f90f261ef41944199861e0c2c5a3865502ba048461b83f71319057605d80b101d62f1a090c05318760f8c0218103060e307400c8b470aa615340908c3304e63c745f08e87005e2dfc3a182bb21fd04860298c3b07c6010c17380190aa21534018919100be1efc3e783b708b60ca44d08b7e82070c1c60e8103168e08cc6038655061e0c2c02986c5062230dc138815480a704c4029812117ea0c1c60e82370466311c60383fd051e3fda090c053045208ac07bcc1d00b31afc623405380b22dfc016813105ce00642a9854f02422fd402082110f1e1e1407b8bc70222014c5b380af0e720f74261851f00324b2a029c0f7178e0b9c2a9854f02422fd4108878f0f0a00640dc805281ef0b9c2a9854f02422fd4108879f008201645bf802d0aa2065c5d780d101ee1cc2090c307061a30746178121178e) (ReplayFast.packedGroup 6 0x229c3b881851e2e45cc653402b9abe37ac2928d5f1bd6015c6f3804b1a4e046401f816f1a7e0614653802b0166160c0e8892f232a119c3c4878b1bb602043a3804b1a4e00fc62880171bda08dc1718db91b02020e19290bc8103005c1f78dec802f0b9c0258d270d7e39ac00b406d85e6374c2e08d9080af012c68b8de11abe012c693811900ae229c69f805f82de379a029c0bb1abd012e029806d00be012c6f580810a8d014e02f806d009637ac6288547082610646ed8ccd235a47040db83a11ba6014c4bc406d80da342402f8d5f009637ac0418087011634fc0c580d10176104c20c8e811bb633347e480bf24e642bc6e3408b809637ac0d5805a810f017c6af804b0a4a37aa041c05f1abe012c6f5852500da012c6f5803301060206249808081071a4c9398083122239547108fd6810702046f5406d81ae012c6f58c511d0e19e4036901701ca1a4c36282d7092e0202036ce87009637ac628806d0103104c6ed406d892646b48e083a10939017e0258deb033e016e20c8ccc80b305fc65340538d6e0c02025c1a3009501368dc92728097012c7c181b9199a013420a8dda809b04c4025851f00a63632025c0531abe012c0d78d3f03723334487811f1a12013407240559b2209c46d140538922378424c8ddb07c6357c23380531f0601b2029c0af03723332025c1bb1961011e06a803f0176430201ec0710a85002628f80b90012368a017c3ef0d7e37b2000cca7026e03243f080011bda076412280ed1bb6375c6f0840f216e342400ec17b1bcd00063f08ca7016e01140008d81003a00bc6f08d09232e349c0b28d3f010600f46eb83f31bb610540cf8ccc807b1d548d140018b2e329c0228247007a0fcc00082d3040e008485e403d8eaa329c05b8045008e0fe46eb840f0079011e6ed859718a2011412383ff008e34241698fc112a61a54232856f11dd011e6f08ca7016e00ac0918d571b2210541388ccc807b46d469f81691bcd00063f08755016e34241fa83f31bc2375c2078001013100be3f080b7008a0f74118801d1bc2048c5d382e3199a01047fa401d87ba0fd41fc8ddb1bae0e542078e9c803309040234013846a02e43b04005800a00b4015801d16fd00160098c33000a030c6214005800a06cc00c4005803200145cb8b67007a2dfc067805901022d5c0b98c3e80332ebc02d808316ae00643b2877d00a62f1c0028b97002630cc0178c3b07f2174c31e8649187e06148dc8b7f186e41fc1f0804b08be015423c87f918862044723852b099235cc0a38c1d070a4aca00cc053178e00145cb80d5017600bc61d8013186600fc00c8771229a059c2338fc9189630dc35e83e1183a0c8c3a1405b80a62f1c0028b9701aa00fc2a985510e621cd43c387710f02059c0298bc7000a2e5c06a80190ba619242ea80510286051474a87cd0991014e0098c33005e30ec1fc8005172e00fc00c85530aa204e40298baf01aa016c5ab802b016e020c398805f16ce030401d82230e860f84045405f800a2e5c06a805880b705fc61f4053802630cc0178c3b07f200145cb805308ce41342998c4308f2022a029c005172e004c619816516fe022c025c5510a9e0982017c02f178e012c5bf8005172e014c06a810c80a700bc5e3804b16fe014c02d816502822eba02dc005172e00fc2a9855111421dc4398802b027d01660098c33000a2e5c01f80190aa615443988771082a040461b84671f91012e0098c33000a2e5c0258059188600145cb80cf005a00fc2a9855110921dc43988c3f02fe2d5c040808316ce06cc5d74059800a16a45cb4053802630cc0028b970097119c2388052805f149c05d83ed002630cc0028b97003207443c287e7011615442a784710791004e2a8854d0026012c61d83e903320ed40178b7e8097004c0188005172e00fc00c85510a9e15341f383b5081e30fc5ab804b183a05fc5e380bb18961ae46238237227101560028b97017615442a78467173a461461b8525091a310a025c5510a9a004c1f383b5081e2d5c61f804b02fe2f1a025c059017615442a6801307ce0ed42078b57006200145cb803f0032153c89c8235046202ac603402f881e00765ab8185187d004e1f38013178e02ec01887cf005e30ec0028b97007e006402f801d00b6301a00ec005172e00fc00c87cf0062017c111802f187600745bf81350f3a012c5b3900f07fa311c3cd8086809700bc61d801d16fe04d43ef87530062105461b804b018e015200ec0310f9e00bc61d87db0ede00145cb803f0032154c2a880cf0e5e025402f809100b62d9c603808116ae031c0528c1d003a019a052c005172e08a42ca8bf504de30ba04ac01301762f1a048c005172e00fc00c805f00b6301c0488275185d02460028b97230e0bdc043c27117e9016e119823501ed00be0098bc70f9e1db40028b97005e2dfc067845b23f100be01887db0f9e004c5e3802f175e00f60b78c3e805f1dbc0028b97007e00642a98551114e0354298846708e203fc3978c43186e0b9c0438b67037a30bc2f58bf504e239ac6038c47017208d402f40138fb600c401e80131876116c0178b7e80271f7c3a98013018203145b38055a34a2d5a009c13907ce1f6c018804b186e104c0098c4280971f3c3f18005172e00fc00c854f0a9a0fd4730822300be02c405e8b67180e36f402a8c46807b))))) (q (q (q (ReplayFast.packedGroup 6 0x4a92038c4e71e6d01b6083803c807f00fc17140698d260ba202fc32d03fa0d7c146405d8e42261202dc105063500ee10084e4805b00ec19b83dd056e00b202cc67905860bd202bc5b500f201d430e8d49055a0f3410d802680ab01545028059143a041c02b8a1280ab015c5098055141a016450e805b0ab2288202dc059143a016c7528a1e80b74a0c4fd40559426016450e84eb24ee27b432a865b0de2185c50f8a2100aa4b9202cc05b00b22884289842b1425016e02c933f144101664fd8015143e016442f86e880b3182c70e805906ce0dac4ee839b141a258404b868514090166305928b1d3e1a145028059265e283202cc4ff25e2284a02bc42113d9015633589fa807b12e401e4053822e00b601f802d0b85014607d872c809f1a4472f401b803635842908d64809b13ec27b8aee809701c42a4404983ae00c2023c3db25a100c6395803080873a9429c80a70a563f7c254872b020e011c275804316422ba455d8b09087e3b846db8815167a200c85a88df1685010e083872b0952130425f8539014e011c2758043009209ec52f40438952417c342804306260c6c7708815100611fc1e280690b5a2b82021d05f095209ec52f86370b2e16c4402804280932bc41b08ac31b6e2bf2023c0470a72029c08384eb1e29011e29c80a70a563f7c0838b0909d61404590404396322cd46db8ab2806300c42a4403d83ae144401e4031999601c2017c44f074900ae02180411b2900763698ce880331b6402440118bc20042004c6870011005e1bd809e801b0d7c049400986de33e2002c18b09be0652000c00100a600046f3817f016e329a000c0051bc2012c69380091a12033c0068f831bce0004255816902fe34fc65388a10ee23c5c2108f468003012c69380091a12033c08b80ef000a37840258d27002e11c46ed846707da00246848117005a00fc62887691da600046dc80f1045208cc11b8d811b22368c6f6858900ee095c70b83028003012c693803f001234240168117000a37841f687691da61d8c3b7801708e2376c233800d1bce3e0c0008073046a089c6f68d910b3e39aa006c0051bc200646ed83e300123424006804b1a4e033c2d14019800a0024006804d002f012c693800920f63422006c0051bc2012c69380091a12033c08b803f08ce11c46ed800d01de1da400b91910055005e0258d27001234240678117001a03bc3b687ed000a378402e84b6801b00146f0804b1a4e11c46ed846700123f2493940058096349c0048d09019e045c62780050026147c00c8d5f0176005c74081d10f0a1e1c3b787651092461c006843d0ce60a6c19090f91b721ebc35f82bd046237b200bc0130032357c05d851f0096349c0048d09022e00b401f91c7002600646af80bb0a3e012c69380091a12045c1f083ef1bb637b40e887850ede21248c38467002d00660eb80138096349c0098deb0032002468480cf022e00746af80ef20f61d8c3b484790ede376c1fa802f1b72317c6e981a500b5007606780bb0a4a3a02009c019001234240258d27003a01740188d5f008e41f41918db90d7e37b4009822b00a9011e0188d5f003200246848ccd008e34fc0da8d5f00320024684804b1a4e374c64a89790d7e37b41188d8104aa245c65340478fd241fa018c0310032012c69380091a12033c08b81a7199a067469f908f231500c605d80311abd007600e80310032012c69380091a12033c08b803f0e920f847c58dda806302c40d38ccc803b357c05d80190096349c0048d09019e00fc98c83e107de0f9c6ed8ded1bae123472b40198096349c0048d09022e00fc00c807b07ba0fe41fa83fd1bae376c6f6845708ba379c0188849230e11f4173801d008e05a469f817f194e03cc118822b1b0218046c840479abe0b9c6f68ddb1bae012c69380091a12045c016803f189e00140238d910c02360411880e1200d011e08b802d007e08ac3cd90070eca03847f7800c806337b40258d270012342408b802d0ee21dd43b2801d1aae246c6c88d8103ce003415b8206800305fc000401d817602dc02c8d5e8033012c69380091a12033c08b801d209a119c0808775005e0064821402f8096349c0048d09022e00b401f80450d7e01cc6f680bd07de16f200cc2b70096349c0048d09022e00b401f8db91ec6006403980bd04663b4c8ec83ef1bae026c6f6401d9bce00c469f8d5f017600740178979036a374a017c04b1a4e002468480cf022e00b401f813b1ae61afc017804f08ce37b46ed81010eea3b4c20a8223046a33348078da2803b012c69380091a12045c6f5805108321e14666876f036221248c38dd308ce0bbc00e4031801204f40c58d5f0012342405d804b1a4e033c08b802d0062119c08091850eea14946f5848d1bb610544c08ccd044602fc1524031801234240258d271ae600c48418f7d04aa3d8a018c04b1a4e357c6dc838500d900766b98db880130074004402b9f92375a004cd5f0012017c69f8de7030a329c7c1804b23fe349a004c02b001214ac6f340098096349c6af81190012379c0b781851a7e329c059858303a2119c3c38f131e2e230c6eb40099bce357c00481350056012c693811918a205bc0278d3f1bb6015c2618f1307ba0ff46eb8ded006203846c080831b7208dc1c48385008e368c6e982f304de364202bcd5f0096349c0b78d3f08ce) (ReplayFast.packedGroup 6 0x2bcc03983831f8e0344037859724522c548f48b1b24c64ae4221809c80df042484d806f163501de03b80b50c4e48a41428389162a180c78f826904ce1ae40be8d4e80e3015c02584a9016a011458f90a110ca1ec43fd8867103a296c029824f04a217442e5829d0cda25244a680710c4e02f41438a9f086610c458984b915e60c4c7f0807901d20ea2038c057057607bc05a8045163e428442f8e4710ca1ee452d805304a20a742cb8f1f162a166458d861d0d22426c2c88a1100e2082493c8e5b05fa0bec08f808480af012c0228b1f00a6172c02b40778b2e426c78f8d6f1635015e25480b5153e10cc58984b906264c5415a404b816a011458f90a110ce207402985d10b96012c58d8057067a284202bc04b163602d452d829d00a6172c336804500ae3f1c58f90a110d61cfc43287b90f62093c1288949129a0c7c831804d1cb60e2c0f780d1023e0a241438575162a01dc0fb82fd05f60216346907080ef12cc1f38f1b02964c62025c0b514b60a7402985cb0cda011402b8fc7163e4284435873f10ca1ee43d88867106209442e881090096284418f9063009a396c81f868b07160bfc08f82fd051241c423a81f70b01012e05a804500ae2c7c850886b0e7e01dc18e838d039601fc0258b1306f602b203fcd4d020101de34a80b5008a0c4c08786c50d9219dc2cb8b1526aa2a7a02bc0b5008a2c7c850886510ce207452d80530ba2172c14e866d02120d9c0388ee5163601dc0228b1f00e20bac1df404586262a7c02282a080a7296c02987c910ce3e5405a90a1163e01fc1b392f90522186415b8ef30471014e52d829d016a19b4084881d00ae07bc0298b1f0be24284325886510be1ec4723906318460b047ca8a11063a0c9c1c180d106ce1a540428b1b0c1247ac31380890b2e16640a28b150efe19dc3b386c3021e03ba029c0b5010e3a547ca8a1106ce014a043c0b50cda3bac43586e280af296c02b8f951dd621ac05a90a1163e01fe7b48d5c80af20741b3807100ae2c7c0428b1b0a9e01fa042c0b50be21834772407f816a18242018a9e80ef2bcc037d05324c5015e05a8053a5f2328c54f854f0c22100a026c29b1c91011e6a68c611625011605a85970b721382016c62102020002010c04d161e140457b401981e6001e21080aa800b1ac4353806f003200b400386bd000a14641af812b008e15dc0ca818f054e0284031808705290016037835f003200b400386d90d4e01dc26982c501b6001402281010bfe014c1334019800e01bc19686d90d4e1ac400c802100ee0d7c1cc800300ae199426c929b0e1638e403f82d304c6062a03fc35f25da399202bc6a700de0064003802100ee4822010c333066a0d7c03f8021219207f490e8e6500ae06443768ee280af05ac137835b26710066016800700de1a9c35e835f00ae487c00c812a80af01bc01686a702021b6403b833080a718a412e400f8386070413c80a903da003a023c6d905a2037416b8449025501163539346805b01bc35e8007065a0b9428686b10d4e1b6400f92f10006487477482792625008603f90c903fa42647328b8b09c9003e36c8085001d007e286807e800f001c016925d00de001c016807f003e17841af8fda803f01bc3538007005a487c36c807f003e003c10086b1066a0ccc86483c100421af435d804500ae011a016c06f0d4e00b426d820c805b143428c8101034e06a436c802d1ded001e03786a700ee014c00385190352069c77b8014800f1a9c037807700a6001c90440538db23e2400a802d8c5205b2003c6bb0d621a9c03781810db205ec19684490006136435e8333066a0cb415b84c503a607540bf83dd0116014c05b8113000e02346ef8d03046a02f4016400799da34440038c8e811b11bc046904319e1044e6cf8d37011a346a05bc5211b3e022c05e85211bbe348468182350059014e6928ca51bd2341c6d080b7046a014a028c6cd2001005600a8050800b0054002410f802a40d2086c015259d042600a8f74820700544cc4101802a1cb207fc015164903de00a88f681e7005459740f1802a2c42076c015139d03ae00a8a1881cb00544e340e3802a2caa070c0151665037e00a8a6281af005457c40d5802a2a9a066c0151609031600a8a248187005459c40c1802a2d1205fc01514e502d600a8b208167005458e40b1802a2cfa057c01509e102ae00a8ab6814f005454e40a5802a27c204fc0151359026e00a8a38813300545594095802a23ca049c0151559020e00a8ae480df1aec03782a1002a49dc7c4872c80df1a9c03784d7002a1b649a3809480df026404186650d621a9c36c814d02a201fc037818d04be07b411e8243196609e40e1406f802a0264041815109ca179c03f8665026e05f40eb809306fa1cb40ff806e8133005436c85190a1a136c198872c812f1b6468f83a304f90256198805081273b5c8d881ec81234d840b083510812102c159802681073e2400a86b10d4e1b640a6808300a21cb40a881d7031d022e0458d21022e340a045c11d1b35021e1e590c281071aec1504081865a02041af90228103020416c83bb01020b64195808309860a442ff86190591020e196808105b2156c38f86950bfe19e4363812b0c5a05dc1354081865a0d7c78e407b8e42143a03cc32724d101de26b820c80eb04c422a401d887a19bc00e406180c2)) (q (ReplayFast.packedGroup 6 0x1124786401980321c4c003800b0a3e19ac7c481010dc6000442f8e1d004229d49a78edf13c2434c00b8eab149d0086005851f1f120404952815b06ea0ac468f81631a8201fc03084dd0cfe002c28f8181031234cc0af83851956009c69d8f731ae5006600c801b8392002a00cc0071c62002c33580190dc6217c408901109e613e40328ab88033001c005866b0dc6217c40884cb2022293c27c8eb714e9002e00c8e8f0036001c335800b00421b8442f8e1d007213ac0a892cd02a63aac0038a4f06d61b7c77a8b008073001c33586e110be3874755803905d62bba010c01900163a3c00d80070bf217142e5901d246a217c51b836b0dfd002e0828e8f0036075c010837b001500860eb84eb0a1a151200dc1d7003613ac28692cd004204142a24021800e407442f8e1d1d560a4c503401b800e006c92c802100a2041453a8903007a2c1a028c4a7000d00860038509144d006e003866b163e283c7a583a68017001c3358b1f157210fc7f28efb2542002a00cc0070032407442f8f89102200645878eb700423d8200cc01914c2001c59883bd1f02407450b885f1c3a3b1c59491e921362c8c2cb9355154900660038aa51d8a219400c9235142e12541bc8fa5161e271421f801b1fc900660038aa51d8a217c70e8019161e2cc419c8713255a4d3c50b4019820248d400c8a16803701442798fe916510066003800106aa27146418ec31661002e6a89240800f001c1b3808b01e6006405980890182020c79480aa800f021404580f300f6001c046851b1ba2002c6fa81810035021604280bf011603cc03d8019016603041e98086811b021405f800706d63adc0604085800e48d4062808b01e6006405980850a360304343935301050216003808b010a3adc0804085800e48d4062807b18c60214060408b811a02fc003808b0e42030407d807b0a2248d41ba80c506da37d2046c00701161c84060836b00f6006405982eb018a204c4388eb9015638fc041408b807a001a042c36d06ea37e203dc0190166001c28284f7018201ec079401980324bc4003c08b018a48d4003813d0116031406680bf010a02cc28084072216205c39e8877011a030434d837f1cde187c70a8d4b035e0ee4058408d8d0a184c1b58704810b0544003c08b018a021406080071d2e03ca043ced50105021604280cd0d0a022c06286130a0e1c1404d887510e621c43fb88031c56027405f808d06f6024420e80a3014203cc0eb81bf010e03f47d080b2814303343428507010a184c3828873100602347278082813b022c1b880c4810b022c1b5808481370824066808b018a31cc10f80b08123022c06280cd0bae3e5407682a3010610f424280fd03c1023604580c5019a0f141e38e190161021e28680868117496400c80ab011203340608507017e0dbc346808b01da02340598fa3010502361b784eb02a200ec04180c325e60074439408b86de204c346836f10e2344c04140899d1e0062043c151038902160628371017d019e06f836b01c1004e0eb86bd00ce002c0094067810e019c35e8085027242bc04480130302381c6fb40899cfa48d419b40678bfe1afc35e86370192019c30c8f0e810f1af43558711010b1af4009800b1ca21af4009800b034a04e40d490af1cc2382a039c72b1b8a01cc1c48d6d03ba077c107839080ff0564048407da3721a8420640798e064cf475183188077143401d927680e321ac43c8e2680c70a5c29f4057898a02ba00ec54d0039011e33b8e831e86209c2dc8f7707f21b0c12d8fd5058900d64ba887120b63b9c713402980e2011c51d8029006a4bc427f8a30806b00a40238077147500a603c8047147601c40148a37006a275402b86850d060d8427182af1d223d9c00583d1043a000403186af03d501e6029809a80af026c0238a3b00ae1bf4438873b0dc501de283836080e328bc04d8047094e28ea02bc0470c2628ea014c31b0136011c51d805706c219ac0148eaa80af026c335804714764bac42f8811252e28bc21592f1146100d60238a3b013600d42718057146213fc76f88710e7601be80e831a80af0c6c02b803509c6011c51d8edf10ea20c443986870136208451792f106c20f1c07a858480af011c51d85050a0e015a01ac09b006a2674336806f146e0b9c7dc80471476184c34386cd00e20d842838eab1fa621c42e3884f087a0c6a038c09b0cda011c51d868700e228c44a585f5146616ac15040718136011c51d868725e228bc410831a80df011c51d86130d0e026c2f88fd312961414038405780de28ba01ac0471476184c343809b00ae28dc2f8831b0cd6208401a8fd300e328bc518850700df4bc41b04057808e28ec309809b267621c439d8f69264228ca01ac66b09fe00d2029c66b0635011e0298a2f14da28dc02387211fa1014e04d8eb706c2110402b85131462060c39e886900a628dc52b8f691465015e0298fdf146d011e0238a2f00a73a3c518809b0be230d418d40478856142c5184045808e01144df804b86be0002022c04506b2012c03f80008097012c05a8045153e17e433686e110ca21ac3d8873f00a648d45084053863e418c1c581ef050a01f2025c535008b02d40228b1f214221943d88867103a20a452d8053049e09442e885cb053a19b44a4894d0212012c02b807120c6308c508832700ee01fc000800b04a6) (ReplayFast.packedGroup 6 0xe0401e400d897e0122005c4210009002621180058012002c0418009000a03e40138009000a076c07c400b8012001474780f88013002492c802880130024002800d13e6002c00b400d802e119c004800500322aa418d901d0956219440180970856237c006401780320d840108023002e0dcc057402380de217c7238009000a27cc1b4864306c21a4c00c8aa90c8249e4432885f027a1ec40128a9f05d20c6c4d7866b00450096010801900ad001e1af800680430d84004800500322aa49668a9f0d3a0c6a00cc00500b60c6c0368361003217c400480050122152c54f4019801200140488a9f010a0d8418d9021249500360288ab480130c6c33580091d1e0234371885f102200f4006837f13d23b544f5400d8012009c01e805d001a146c1b0400d86ce0c6c39b8ec30051002e481831a80133adc1b08f891d1e17c42158a970a960c6a002d259001201dc00582eb00090026006800b012200a400486fb03f600d476589a710e21cec7b4831b15321ba4034400d894e0022005c02906d6002c014800900e23bac9a6886310e1002e27f800b06c200a4004801915463b1c4388975001a26a200cc01700090036002841f0a0a2a5a005c0090052184c3428e010635001600280290012002c7d9800d13520dbc97e88710e7601bc004400d800a00a4004800b1f66003404889a6801b0014014800900160dbc343808f179a0c6a005c0050052264c004896706c2002c4f5808525e242844f4834310bd002e0208008800b00a400486fb06be002c00689eb0c7e00b400089e90db2001434c810b00bd0036005802900120dac006831b0cd61bac2798075094e27a2006c35f004a0002005c0290012014c7a5400980160d7c004400b8012486c04c8009010e02941b68687005201a4049800b0e0221cc0038361003a0c6a003c021003e099c1018fdb001a018c34982a5003208840328007037a06dc6b140198cf201e401d802f052a013a005c09b01aa13e427e80188013021c052809f0112026404d80d506da03dc04a92590052002c5b58009039e07343e8838b044e109c8534099813610ac06a40878136020c91a808700520dac2cb802f0132214c104837b00c9026e04e83610122029c220809b00521a1435a409b813648d4052409d81360bac052409b8122029c1b686871f3221c41b1831a80330d8400c80a6809f1b1c0278a0a810710ac041409789f60d82007c6790db20cb400182cf001d0246286807583ae4bc40ba84eb00ea1b640a892770386070432a86650cb609e40f68091243a114c2a0409182a213ac0c6825f031d01d636c84eb24ee195432d85450a8201d40028ba4811f00a414e901a811b146402e404d82a202ba020c36b065d008e7238e9504a240543e987b7053e0da4366831f1c82034c02690631cfe0e2c05c80d1045a05143bf87830f021d9c3d680ef0516008c21c90711da6010417d408b83de0042044c0a5063e027a003d2f7000d01ce039800680c7018c0034047808e001a040c081000d021e1508006806300c400340498092001a021c043000d0216083800681071884086407f84f6001a03dc827000d01e61e7800680d34c840034065a5f2001a030cbab000d017e198800680bb3f7c00340519e92001a025cf43000d00f67b2800680773d9c00340399d06001a017c5b1000d009e38f8006804b1cac00340218bfe001a00fc291000d006e31b8006802b1024017400b86da32ba003c01f0036002c000835f06b226dc5228007007a2b02003c0070cda00540058967263a2b9c53389fc803f007c00d872101f6002c5738007002a141475f8007029e075c91a8ef106b2486c4f78367031e26ac03880e70cda1ecc026401f8036002c522805d002a001c309850506d601e200dc01b1d6e00540058007086e2b9a00dc00b1582006c00380151eb2002c18b401b801600ca00ac01f00360ce4389801500161254573934f10e21cec0b1800b000e40347fc89b68037006c00f80150016001c0a88a4500421e642758ae70076032c7a540219f120404025401b8042007c0058007158229144db8967003500860058313002a4bc475b8101000219fc0058ae7000e29147d9808f136d005600a801f0016001c01089fd15ce107c91a89b7148a0dac97883488043002c01089fc802b005400fc00b0625005600589fd002a002c00dcf8915cd00560058ac10df6006c08080150016001c956801f148a259c0a8805f136d006e0058ac1000e00049568a4512ce0d7c4db401982a201a2005c019000e002c3358025004e00e400d8b1e807310fc00580070cd61b8c42f88110305009e013837f0d360b9c012800b000e4074432880300724a9c7378eb709e62bbc25588df162e38641dc83c501fa10f42404039800e10fc013869b0cd6394c279840704fd009e01280070016407442f8811004e3b545074027800e009400c89030d1e394c75b84f30a062bba012cf89001600645a08007001619ac00dc6e310be38741b592fc8033006c7c480188037001c335801b0dc6217c4088ed50015008e21e90f88033001c33586e310be204400c925900163b5452c4019800e002c335851f0dc6217c70e81010002006409e8713004e29d49a78edf13c2434c1bd821f002e18749078023004a025a013c00b0a3e0dc433f834d000e19ac371885f1c3a4d3c7558a068043))) (q (q (ReplayFast.packedGroup 4 0xd4c00f808a8037000c01986730d0e496403380df256203c200ac005002e49640198ec510be387400a829313b5005601980091d8a217c723801b002e19ac1b58f4b132a01547d4801526c6007c09e8e8d0116052200dc017006619ac349800924b219dc00c86e110be3874030828113b63cfc50a40198bf2001200bc003001249640708a65143627246358369002201ec0f790630f5e1ec4723886512d9004600180e118d600240198b27006e17d402281511d1a05240028ec50762219c00f801110523e3200ac0351f661792009caf512ce270a007c29d02663ac2001c009002d000635e80230002004c09d800900321afc00d8023008639446b983dd048e398401086ab000a02bc4ad8003030e005426282470072003c12982e71eb602ec013830700560094646811f01b2103c64c40279eb602ec6778025191a3dc48c380cf0eea00fc64c906f1a6900966a18d0d215632b2007c33700b20b0c269800e800700240218d7300721adc35580130d7e062c1a78465065a134c0018e3a80030624000402380121afc00d8247004200e435b86ab003204ec0098005214a031c12682551cc234541a7832d000638446ff8d6d1b0a34bc0c980bb02f1006601080090032010c02640218d56002409d83f90986011c7da4019800a42940b88000802f) (ReplayFast.packedGroup 3 0x29944cf89db1496400c1b68687087a173200ac00f006619ac00880131e96280c6a389948027000c0198a1b12062bea007c0030d9a0044004803300a2005400989c915f6003c59640138cd60dac00980190dbd005600180330cd649645328a4b000b4b9400240118006002492c8033002a01441b980170036004453284a714a9006e00189c9094e26f2008c0330012496400a805106e6005c3358111003601ac008807d0095006e14e836b1f9a25d43418871265e2c3200bc00301c2037c03380e501c603c414e86730a9e1a0c91c8f98802b002492c8033002e005406f80eb01ca040c343831f0ce6006c0a88e8d0292)) (q (ReplayFast.packedGroup 2 0xcc008866b24b2004c0028a64802700cc008866b000a004a008c00324b2038403380d7002203ac979800924b2037c007803310e6007403480fe8023000c06b800924b2019c070800f06f6014484e80e3041231ca007c00300664964008800f01c2037c0728d4701ad003e001801124b200cc335800f002a) (q (ReplayFast.packedGroup 1 0x24024400580061304004800303ba00c2001c00b0012003c00188c1000d000e00780090102000c01980110cd649640028afb14963d2c50140058006) (ReplayFast.packedGroup 0 0x9000602140018009000a00340038001008601fc03940078006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29805 : (runProg 6 (evenMask 217) (s29805,get4 s29805 0) p29805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h40 h46 h64 h78 h79 h86 h87 h96 h102 h103 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u104 := (R u40 Z2030 40)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s29805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,Z5473,Z899,Z899⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R u117 Z2784 117),(R Z7816 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3971,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 (R Z1179 u85 85) 87),(R (R Z5667 u102 102) u106 106),(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨Z2211,(R Z6706 u64 64),Z2211,Z2211⟩,Z2999⟩,⟨⟨(R Z515 u15 15),(R Z4512 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1370,Z5807,Z1370,Z1370⟩,⟨(R u39 Z2412 39),(R Z7128 u30 30),(R u39 Z2412 39),(R u39 Z2412 39)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z694 78),Z4714,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z6130 u30 30),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2634,(R (R Z7530 u30 30) u64 64),Z2634,Z2634⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,Z5498,Z967,Z967⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6498,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,Z2859⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4314,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u57 Z1250 57),(R Z5687 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,(R Z6838 u64 64),Z2238,Z2238⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z560 4),(R Z4586 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z5837,Z1396,Z1396⟩,⟨(R u40 Z2459 40),(R Z7252 u30 30),(R u40 Z2459 40),(R u40 Z2459 40)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u79 Z737 79),Z5339,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1700 65),(R Z6218 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z7649 u30 30),Z2678,Z2678⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5544 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2095 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z365 68),(R Z4376 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),(R Z5757 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2287 124),(R Z6958 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 Z3099 124)⟩,⟨⟨Z619,Z4632,Z619,Z619⟩,⟨(R Z1470 u30 30),Z5865,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2502 u104 104),(R Z7369 u64 64),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3341⟩,⟨⟨(R u79 Z753 79),Z5397,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6298,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u124 Z2710 124),Z7715,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1120 86),Z5568,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2159 u46 46),Z6622,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z427 65),(R Z4480 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,(R Z5781 u106 106),Z1338,Z1338⟩,⟨Z2342,(R (R Z7033 u46 46) u64 64),Z2342,Z2342⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u79 Z640 79),Z4670,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u86 Z1544 86),(R Z6026 u64 64),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2573,Z7456,Z2573,Z2573⟩,Z3388⟩,⟨⟨(R u1 Z814 1),Z5427,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z6361 u30 30),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2740 117),(R (R Z7762 u30 30) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5480,Z917,Z917⟩,⟨(R u117 Z1914 117),(R Z6454 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z7830,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4275 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1202 32),(R Z5672 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2217,Z6733,Z2217,Z2217⟩,(R u57 Z3013 57)⟩,⟨⟨Z529,(R Z4560 u106 106),Z529,Z529⟩,⟨Z1377,Z5816,Z1377,Z1377⟩,⟨Z2428,(R (R Z7136 u30 30) u64 64),Z2428,Z2428⟩,Z3245⟩,⟨⟨(R u78 Z698 78),Z4719,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1623 32),(R Z6154 u46 46),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,Z7576,Z2649,Z2649⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3780,Z35,Z35⟩,⟨(R u4 Z978 4),Z5508,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R Z6518 u46 46),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z2894⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R Z4332 u106 106),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1271 121),(R Z5692 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,(R Z6859 u46 46),Z2242,Z2242⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z566 4),Z4596,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1418 u60 60),Z5843,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7268 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3304⟩,⟨⟨(R u79 Z741 79),(R Z5356 u102 102),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1717,Z6234,Z1717,Z1717⟩,⟨(R Z2692 u60 60),(R Z7666 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z5551,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2121 121),(R Z6562 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z377 68),Z4392,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z5762 u106 106),Z1319,Z1319⟩,⟨(R Z2316 u46 46),(R Z6991 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4645,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R Z1495 u85 85),(R Z5915 u30 30),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2506 u104 104),(R Z7396 u64 64),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3355⟩,⟨⟨(R u79 Z757 79),Z5402,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R Z6310 u30 30),Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z7731 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 (R Z1125 u85 85) 86),Z5573,(R u86 (R Z1125 u85 85) 86),(R u86 (R Z1125 u85 85) 86)⟩,⟨Z2190,Z6642,Z2190,Z2190⟩,(R u57 Z2951 57)⟩,⟨⟨Z450,(R Z4488 u102 102),Z450,Z450⟩,⟨Z1343,(R Z5788 u106 106),Z1343,Z1343⟩,⟨Z2347,Z7038,Z2347,Z2347⟩,(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,⟨⟨(R u78 Z682 78),Z4678,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1554 32),(R Z6062 u30 30),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2585,(R Z7467 u64 64),Z2585,Z2585⟩,Z3417⟩,⟨⟨(R u65 Z845 65),(R Z5446 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),Z6382,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z7766 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z5487,Z941,Z941⟩,⟨(R Z1949 u46 46),(R Z6478 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R (R Z7851 u46 46) u64 64),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 (R u86 Z1212 86) 87),(R Z5676 u102 102),(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2222,(R Z6763 u64 64),Z2222,Z2222⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u79 Z538 79),(R Z4567 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1388,Z5821,Z1388,Z1388⟩,⟨(R u79 Z2434 79),(R Z7178 u30 30),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3259⟩,⟨⟨(R u78 Z702 78),Z4732,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6178,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2661,(R (R Z7596 u30 30) u64 64),Z2661,Z2661⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5525 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u40 Z2042 40),(R Z6534 u30 30),(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2907⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4346,(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u121 Z1279 121),(R Z5698 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2255,(R Z6883 u64 64),Z2255,Z2255⟩,(R u124 Z3091 124)⟩,⟨⟨(R u68 Z581 68),Z4608,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1430 124),Z5849,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2486,(R Z7292 u64 64),Z2486,Z2486⟩,Z3319⟩,⟨⟨(R u79 Z745 79),(R Z5374 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1729,(R Z6254 u30 30),Z1729,Z1729⟩,⟨(R u124 Z2697 124),(R (R Z7684 u46 46) u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3837,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1043 53),Z5557,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2128 121),(R (R Z6568 u30 30) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z5767 u106 106),Z1326,Z1326⟩,⟨Z2321,Z7009,Z2321,Z2321⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4651,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1499 u85 85),Z5974,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7416,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3373⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5414,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1805,Z6330,Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R Z7738 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1161 87),Z5580,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,(R u57 Z2955 57)⟩,⟨⟨Z464,(R Z4500 u102 102),Z464,Z464⟩,⟨Z1348,Z5794,Z1348,Z1348⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7058 u30 30),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3205⟩,⟨⟨(R u78 Z686 78),Z4691,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u87 Z1590 87),(R Z6098 u64 64),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2607,(R Z7488 u64 64),Z2607,Z2607⟩,Z3424⟩,⟨⟨Z873,(R Z5452 u102 102),Z873,Z873⟩,⟨(R u4 Z1838 4),Z6402,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),Z7788,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z954 87),Z5492,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u40 (R u39 Z1986 39) 40),(R Z6491 u64 64),(R u40 (R u39 Z1986 39) 40),(R u40 (R u39 Z1986 39) 40)⟩,(R u117 (R u87 Z2836 87) 117)⟩,⟨⟨(R Z250 u14 14),Z4306,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,(R Z5681 u102 102),Z1235,Z1235⟩,⟨Z2233,(R Z6805 u64 64),Z2233,Z2233⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z551 4),(R Z4576 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1392,Z5830,Z1392,Z1392⟩,⟨(R u79 Z2443 79),(R Z7211 u46 46),(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u79 Z733 79),Z5325,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),(R Z6194 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z7640,Z2667,Z2667⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5530 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 Z2047 40),(R Z6542 u30 30),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2911 u104 104)⟩,⟨⟨(R u4 Z351 4),Z4362,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,(R Z5704 u102 102),Z1296,Z1296⟩,⟨(R u124 Z2274 124),Z6910,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z590 68),Z4620,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,Z5858,Z1447,Z1447⟩,⟨Z2493,(R Z7342 u64 64),Z2493,Z2493⟩,Z3327⟩,⟨⟨(R u79 Z749 79),(R Z5381 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1741,(R Z6278 u46 46),Z1741,Z1741⟩,⟨(R u124 Z2703 124),(R (R Z7696 u30 30) u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3861,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1116 86),Z5562,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2150,(R Z6598 u64 64),Z2150,Z2150⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z418 65),Z4420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,(R Z5772 u106 106),Z1331,Z1331⟩,⟨Z2328,(R Z7021 u64 64),Z2328,Z2328⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z635 78),Z4660,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5990 u30 30),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7443 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩,⟨⟨(R u79 Z791 79),Z5423,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1816 u103 103),(R Z6346 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2736 53),(R (R Z7750 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1172 87),(R (R Z5663 u102 102) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2207,(R Z6694 u46 46),Z2207,Z2207⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u78 Z478 78),(R Z4508 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1361,Z5800,Z1361,Z1361⟩,⟨Z2404,Z7107,Z2404,Z2404⟩,Z3209⟩,⟨⟨(R u78 Z690 78),Z4702,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1595 79),Z6118,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,Z7514,Z2613,Z2613⟩,Z3430⟩,⟨⟨Z888,(R Z5466 u106 106),Z888,Z888⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z7795 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z901 86),Z5474,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 (R u39 Z1874 39) 53),(R Z6446 u64 64),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7817 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4256,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 (R Z1181 u85 85) 87),(R (R Z5668 u102 102) u106 106),(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨Z2212,(R Z6710 u64 64),Z2212,Z2212⟩,(R u57 Z3010 57)⟩,⟨⟨Z517,(R Z4554 u106 106),Z517,Z517⟩,⟨Z1372,Z5810,Z1372,Z1372⟩,⟨Z2413,(R Z7132 u30 30),Z2413,Z2413⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z695 78),Z4716,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1611 32),Z6134,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,(R Z7562 u46 46),Z2635,Z2635⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5502,Z970,Z970⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6502,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,(R u40 Z2865 40)⟩,⟨⟨Z281,(R Z4322 u102 102),Z281,Z281⟩,⟨(R u121 Z1265 121),(R Z5688 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2239,(R Z6839 u30 30),Z2239,Z2239⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z561 4),(R Z4587 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),Z5839,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2461,(R (R Z7253 u30 30) u46 46),Z2461,Z2461⟩,Z3298⟩,⟨⟨(R u79 Z738 79),(R (R Z5353 u102 102) u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u65 Z1703 65),Z6222,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,(R (R Z7651 u30 30) u64 64),Z2679,Z2679⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3826,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5546 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2097 57),(R Z6557 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z366 68),(R Z4382 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1315,(R Z5759 u106 106),Z1315,Z1315⟩,⟨(R Z2290 u106 106),Z6968,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3100 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4634,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1471 u30 30),Z5868,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2503,(R Z7376 u64 64),Z2503,Z2503⟩,Z3351⟩,⟨⟨(R u79 Z754 79),Z5398,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6302,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2715,(R Z7728 u46 46),Z2715,Z2715⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1121 86),Z5570,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2161 u46 46),(R Z6626 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z428 65),(R Z4484 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z5782 u106 106),Z1339,Z1339⟩,⟨Z2344,Z7034,Z2344,Z2344⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u79 Z641 79),Z4671,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1545 78),Z6042,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,(R Z7457 u46 46),Z2576,Z2576⟩,Z3412⟩,⟨⟨(R u1 Z817 1),Z5429,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),(R Z6362 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R (R Z7763 u30 30) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z5481,Z926,Z926⟩,⟨(R u117 Z1917 117),Z6462,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),(R Z7831 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4288,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z5673 u102 102),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2219,Z6740,Z2219,Z2219⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z531 79),(R Z4562 u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1381,Z5817,Z1381,Z1381⟩,⟨Z2430,(R Z7148 u46 46),Z2430,Z2430⟩,Z3246⟩,⟨⟨(R u78 Z699 78),Z4720,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6162,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2658,(R Z7577 u64 64),Z2658,Z2658⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3782,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5522 u102 102) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6526,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,Z2900⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5694 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2243,Z6861,Z2243,Z2243⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z574 68),Z4600,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1423,Z5845,Z1423,Z1423⟩,⟨Z2481,(R Z7274 u46 46),Z2481,Z2481⟩,(R u124 Z3307 124)⟩,⟨⟨(R u79 Z742 79),(R Z5359 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1718,Z6246,Z1718,Z1718⟩,⟨Z2693,(R Z7672 u64 64),Z2693,Z2693⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z5552,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2123 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z384 u104 104),Z4396,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1320,(R Z5763 u106 106),Z1320,Z1320⟩,⟨(R Z2318 u46 46),(R (R Z6997 u30 30) u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u124 Z3104 124)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4646,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1496,Z5935,Z1496,Z1496⟩,⟨Z2507,(R Z7397 u64 64),Z2507,Z2507⟩,Z3357⟩,⟨⟨Z758,Z5407,Z758,Z758⟩,⟨Z1793,Z6314,Z1793,Z1793⟩,⟨(R u53 Z2725 53),(R Z7733 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 (R Z1126 u85 85) 86),Z5576,(R u86 (R Z1126 u85 85) 86),(R u86 (R Z1126 u85 85) 86)⟩,⟨Z2194,Z6646,Z2194,Z2194⟩,(R u57 Z2952 57)⟩,⟨⟨Z456,(R Z4492 u102 102),Z456,Z456⟩,⟨Z1344,Z5789,Z1344,Z1344⟩,⟨(R u78 Z2378 78),Z7042,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3197⟩,⟨⟨(R u78 Z683 78),Z4680,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1557 32),Z6070,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2601,(R Z7484 u46 46),Z2601,Z2601⟩,Z3418⟩,⟨⟨(R u65 Z851 65),(R Z5447 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z6386 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R Z2752 u85 85) 117),(R (R Z7767 u30 30) u64 64),(R u117 (R Z2752 u85 85) 117),(R u117 (R Z2752 u85 85) 117)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u23 23),Z5488,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u40 (R u39 Z1982 39) 40),Z6486,(R u40 (R u39 Z1982 39) 40),(R u40 (R u39 Z1982 39) 40)⟩,⟨(R u53 (R u39 Z2820 39) 53),(R Z7852 u64 64),(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R Z225 u85 85),Z4296,(R Z225 u85 85),(R Z225 u85 85)⟩,⟨(R u87 Z1215 87),(R Z5678 u102 102),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2224,Z6781,Z2224,Z2224⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z543,(R Z4570 u106 106),Z543,Z543⟩,⟨Z1389,Z5822,Z1389,Z1389⟩,⟨(R u79 Z2437 79),(R Z7187 u64 64),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3260⟩,⟨⟨(R u78 Z703 78),(R Z5315 u102 102),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6182,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2663,Z7615,Z2663,Z2663⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3793,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z5526 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 Z2044 40),(R Z6537 u30 30),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R Z2908 u104 104)⟩,⟨⟨(R u4 Z345 4),Z4352,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5700 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2264,(R Z6897 u46 46),Z2264,Z2264⟩,(R u124 Z3092 124)⟩,⟨⟨(R u68 Z586 68),Z4616,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u124 Z1435 124),Z5852,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2487,(R Z7306 u64 64),Z2487,Z2487⟩,Z3321⟩,⟨⟨(R u79 Z746 79),(R Z5375 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1734,Z6258,Z1734,Z1734⟩,⟨Z2698,(R Z7686 u64 64),Z2698,Z2698⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1113 86),Z5558,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2131 u106 106),Z6570,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z396 1),Z4417,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1328,(R Z5768 u106 106),Z1328,Z1328⟩,⟨Z2322,Z7013,Z2322,Z2322⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z631 78),Z4652,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 Z1531 86),Z5978,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7430 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3375⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5417,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1813 u103 103),(R Z6334 u46 46),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2731 53),(R (R Z7740 u30 30) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1162 87),Z5582,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2202,Z6682,Z2202,Z2202⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z466 u14 14),(R Z4505 u102 102),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1349,Z5795,Z1349,Z1349⟩,⟨Z2401,Z7071,Z2401,Z2401⟩,Z3206⟩,⟨⟨(R u78 Z687 78),Z4692,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u79 Z1591 79),(R Z6100 u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2608,Z7501,Z2608,Z2608⟩,Z3425⟩,⟨⟨Z879,(R Z5453 u102 102),Z879,Z879⟩,⟨(R u68 Z1848 68),Z6406,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),(R Z7790 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z956 87),Z5493,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u39 Z1995 39),(R Z6492 u64 64),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4309,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1239 57),(R Z5683 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z6821,Z2235,Z2235⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z554 4),(R Z4582 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1393,Z5831,Z1393,Z1393⟩,⟨(R u79 Z2446 79),(R Z7228 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3292⟩,⟨⟨(R u79 Z734 79),Z5326,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1692 65),Z6202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z7641,Z2669,Z2669⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨(R u68 Z1002 68),(R Z5531 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2083,(R Z6549 u30 30),Z2083,Z2083⟩,(R u57 Z2914 57)⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4364,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1302,(R Z5707 u102 102),Z1302,Z1302⟩,⟨(R u124 Z2276 124),(R Z6916 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z592 68),Z4622,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1461,Z5859,Z1461,Z1461⟩,⟨Z2496,(R Z7352 u64 64),Z2496,Z2496⟩,Z3331⟩,⟨⟨(R u79 Z750 79),Z5389,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6286,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2706 124),(R Z7701 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3866,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1117 86),Z5565,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4474 u102 102) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,(R Z5773 u106 106),Z1335,Z1335⟩,⟨Z2332,Z7028,Z2332,Z2332⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z637 79),Z4666,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u86 Z1535 86),Z5998,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7444 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3384⟩,⟨⟨(R u79 Z793 79),Z5424,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1817 u103 103),Z6350,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2737 117),(R (R Z7753 u30 30) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3910,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 (R Z1176 u85 85) 87),(R (R Z5664 u102 102) u106 106),(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨Z2208,(R (R Z6698 u46 46) u64 64),Z2208,Z2208⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z490 u106 106),(R Z4509 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1362,Z5801,Z1362,Z1362⟩,⟨(R u39 Z2406 39),(R Z7117 u64 64),(R u39 Z2406 39),(R u39 Z2406 39)⟩,Z3211⟩,⟨⟨(R u78 Z691 78),Z4704,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z6122,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2618,(R Z7518 u46 46),Z2618,Z2618⟩,Z3441⟩,⟨⟨(R Z890 u22 22),(R Z5467 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),Z7800,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z908 86),Z5475,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1879 53),Z6450,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7824,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4268 u102 102),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1182,(R (R Z5670 u102 102) u106 106),Z1182,Z1182⟩,⟨Z2215,Z6716,Z2215,Z2215⟩,(R u57 Z3011 57)⟩,⟨⟨(R u79 Z525 79),(R Z4556 u106 106),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1373,Z5812,Z1373,Z1373⟩,⟨(R u39 Z2415 39),(R (R Z7133 u30 30) u46 46),(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3237⟩,⟨⟨(R u78 Z696 78),Z4717,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1612 32),Z6138,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2639,(R (R Z7563 u46 46) u64 64),Z2639,Z2639⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z5504,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6506,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,(R u40 Z2878 40)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4324 u102 102),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),(R Z5689 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2240,(R Z6845 u30 30),Z2240,Z2240⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z563 4),(R Z4588 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1400 32),Z5841,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u40 Z2463 40),(R Z7254 u30 30),(R u40 Z2463 40),(R u40 Z2463 40)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u79 Z739 79),(R Z5354 u102 102),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1706,Z6226,Z1706,Z1706⟩,⟨(R Z2690 u60 60),(R Z7656 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3827,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5547 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2100 57),(R Z6558 u30 30),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z371 68),(R Z4384 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,(R Z5760 u106 106),Z1316,Z1316⟩,⟨Z2295,(R Z6970 u64 64),Z2295,Z2295⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4636,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1472 u30 30),Z5871,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2504 u104 104),(R Z7391 u64 64),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3352⟩,⟨⟨(R u79 Z755 79),Z5399,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z7729 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 (R Z1123 u85 85) 86),Z5571,(R u86 (R Z1123 u85 85) 86),(R u86 (R Z1123 u85 85) 86)⟩,⟨(R Z2162 u46 46),Z6634,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2944 121)⟩,⟨⟨Z436,(R Z4485 u102 102),Z436,Z436⟩,⟨Z1340,(R Z5784 u106 106),Z1340,Z1340⟩,⟨Z2345,(R Z7035 u64 64),Z2345,Z2345⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u78 Z679 78),Z4672,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6050,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2581,Z7458,Z2581,Z2581⟩,Z3413⟩,⟨⟨Z833,(R (R Z5444 u102 102) u106 106),Z833,Z833⟩,⟨(R u4 Z1828 4),Z6370,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R (R Z7764 u30 30) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z938 u23 23),Z5482,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6466,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z7832 u64 64),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4290,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 (R u86 Z1209 86) 87),(R Z5674 u102 102),(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨Z2220,(R Z6747 u64 64),Z2220,Z2220⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 Z532 79),(R Z4564 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1384,Z5818,Z1384,Z1384⟩,⟨(R u79 Z2431 79),(R Z7151 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3247⟩,⟨⟨(R u78 Z700 78),Z4730,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6166 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2659,Z7586,Z2659,Z2659⟩,Z3477⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5523 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u40 (R u39 Z2039 39) 40),(R Z6530 u64 64),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,Z2903⟩,⟨⟨(R u4 Z335 4),Z4340,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R Z5696 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2247,(R Z6862 u64 64),Z2247,Z2247⟩,(R u124 Z3089 124)⟩,⟨⟨(R u68 Z577 68),Z4604,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1424 124),Z5846,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2483,(R Z7288 u46 46),Z2483,Z2483⟩,(R Z3314 u96 96)⟩,⟨⟨(R u79 Z743 79),(R Z5361 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1720,Z6250,Z1720,Z1720⟩,⟨(R u124 Z2694 124),(R Z7681 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1018,Z5554,Z1018,Z1018⟩,⟨(R u121 Z2125 121),(R (R Z6566 u30 30) u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2928 57)⟩,⟨⟨Z387,Z4406,Z387,Z387⟩,⟨Z1322,(R Z5764 u106 106),Z1322,Z1322⟩,⟨(R Z2319 u46 46),(R (R Z7000 u30 30) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4647,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1497 u85 85),Z5954,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7399,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨(R u32 Z777 32),Z5411,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1794,Z6318,Z1794,Z1794⟩,⟨(R u53 Z2726 53),(R Z7736 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 (R Z1127 u85 85) 86),Z5577,(R u86 (R Z1127 u85 85) 86),(R u86 (R Z1127 u85 85) 86)⟩,⟨Z2195,(R Z6650 u64 64),Z2195,Z2195⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z461 u14 14),(R Z4496 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1346,Z5791,Z1346,Z1346⟩,⟨(R u78 Z2384 78),(R Z7043 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3199⟩,⟨⟨(R u78 Z684 78),Z4686,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1560 32),Z6074,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,(R (R Z7485 u46 46) u64 64),Z2602,Z2602⟩,Z3420⟩,⟨⟨(R Z859 u85 85),(R Z5448 u102 102),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6394,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2753,(R (R Z7768 u30 30) u64 64),Z2753,Z2753⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u23 23),Z5489,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u40 (R u39 Z1984 39) 40),(R Z6489 u64 64),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,(R u117 Z2833 117)⟩,⟨⟨Z228,Z4298,Z228,Z228⟩,⟨(R u86 Z1221 86),(R Z5679 u102 102),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2225,(R Z6792 u64 64),Z2225,Z2225⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z546,(R Z4572 u106 106),Z546,Z546⟩,⟨Z1390,Z5827,Z1390,Z1390⟩,⟨Z2439,Z7191,Z2439,Z2439⟩,Z3261⟩,⟨⟨(R u78 Z704 78),Z5320,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u1 Z1663 1),Z6190,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z7617 u64 64),Z2665,Z2665⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3794,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z5527 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u40 Z2045 40),(R Z6538 u30 30),(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R Z2909 u104 104)⟩,⟨⟨(R u4 Z346 4),Z4354,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1282,(R Z5701 u102 102),Z1282,Z1282⟩,⟨(R Z2267 u60 60),Z6898,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u68 Z587 68),Z4618,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1436 124),Z5855,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2490,(R Z7319 u64 64),Z2490,Z2490⟩,Z3323⟩,⟨⟨(R u79 Z747 79),(R Z5376 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z6262,Z1735,Z1735⟩,⟨(R u124 Z2700 124),(R Z7687 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1114 86),Z5559,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2138,Z6582,Z2138,Z2138⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,(R Z5769 u106 106),Z1329,Z1329⟩,⟨Z2325,(R Z7015 u64 64),Z2325,Z2325⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z633 78),Z4656,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),Z5986,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3376⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5419 u102 102),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1814 u103 103),Z6338,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2732 53),(R (R Z7744 u30 30) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1163 87),Z5583,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2204,(R Z6686 u64 64),Z2204,Z2204⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨Z469,(R Z4506 u102 102),Z469,Z469⟩,⟨Z1355,Z5797,Z1355,Z1355⟩,⟨Z2402,(R Z7078 u46 46),Z2402,Z2402⟩,Z3207⟩,⟨⟨(R u78 Z688 78),Z4694,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6110,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2610,Z7510,Z2610,Z2610⟩,Z3427⟩,⟨⟨(R Z885 u22 22),(R Z5464 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1853 68),(R Z6409 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z7791 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,Z5495,Z958,Z958⟩,⟨(R u39 Z2003 39),(R Z6493 u30 30),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u117 (R u87 Z2845 87) 117)⟩,⟨⟨(R u86 Z257 86),Z4310,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u57 Z1242 57),(R Z5685 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,(R Z6828 u64 64),Z2236,Z2236⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z555 4),(R Z4584 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨(R Z2448 u103 103),(R Z7237 u64 64),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3293⟩,⟨⟨(R u79 Z735 79),(R Z5328 u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z7642 u64 64),Z2670,Z2670⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5542 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2086 57),(R Z6550 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4366,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨(R Z1310 u30 30),(R Z5753 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2278 124),(R Z6931 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨Z1464,Z5862,Z1464,Z1464⟩,⟨Z2499,(R (R Z7358 u30 30) u46 46),Z2499,Z2499⟩,Z3337⟩,⟨⟨(R u79 Z751 79),Z5390,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1761 u102 102),(R Z6290 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2707 124),Z7703,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3868,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1118 86),Z5566,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2156,Z6610,Z2156,Z2156⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4476 u102 102) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,(R Z5775 u106 106),Z1336,Z1336⟩,⟨Z2334,(R Z7030 u64 64),Z2334,Z2334⟩,Z3158⟩,⟨⟨(R u79 Z638 79),Z4668,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1536 78),Z6010,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,(R (R Z7449 u30 30) u46 46),Z2560,Z2560⟩,Z3385⟩,⟨⟨(R u78 Z797 78),Z5425,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R (R Z7759 u30 30) u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3914,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),(R (R Z5665 u102 102) u106 106),(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨Z2209,(R (R Z6700 u46 46) u64 64),Z2209,Z2209⟩,(R u121 Z2979 121)⟩,⟨⟨Z493,(R Z4510 u102 102),Z493,Z493⟩,⟨Z1363,Z5805,Z1363,Z1363⟩,⟨Z2407,(R Z7124 u46 46),Z2407,Z2407⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z692 78),Z4706,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u87 Z1597 87),Z6126,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2620,Z7520,Z2620,Z2620⟩,Z3443⟩,⟨⟨(R u86 Z895 86),(R Z5469 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1864 68),Z6430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),Z7801,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3725,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z914,Z5477,Z914,Z914⟩,⟨(R u53 (R u39 Z1885 39) 53),(R Z6453 u30 30),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2806,(R Z7827 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R Z4274 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1200 32),(R (R Z5671 u102 102) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2216,(R Z6730 u64 64),Z2216,Z2216⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z526 79),(R Z4558 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1375,Z5813,Z1375,Z1375⟩,⟨(R u39 Z2418 39),(R Z7134 u30 30),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3243⟩,⟨⟨(R u78 Z697 78),Z4718,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1614 32),Z6150,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2645,Z7567,Z2645,Z2645⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z5505,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6514,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4330 u106 106),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 Z1270 121),(R Z5691 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2241,(R (R Z6847 u30 30) u64 64),Z2241,Z2241⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z564 4),Z4592,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),Z5842,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u40 Z2472 40),(R (R Z7256 u30 30) u64 64),(R u40 Z2472 40),(R u40 Z2472 40)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u79 Z740 79),(R Z5355 u102 102),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1712,(R Z6230 u64 64),Z1712,Z1712⟩,⟨(R Z2691 u60 60),(R Z7659 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3828,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5550 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2102 57),(R Z6561 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z372 68),Z4388,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,(R Z5761 u106 106),Z1317,Z1317⟩,⟨Z2308,(R Z6981 u64 64),Z2308,Z2308⟩,(R u124 Z3102 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4644,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1476,(R Z5914 u30 30),Z1476,Z1476⟩,⟨(R Z2505 u104 104),(R (R Z7394 u46 46) u64 64),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3353⟩,⟨⟨(R u79 Z756 79),Z5401,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u39 Z1782 39),(R Z6309 u30 30),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u53 Z2722 53),Z7730,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 (R Z1124 u85 85) 86),Z5572,(R u86 (R Z1124 u85 85) 86),(R u86 (R Z1124 u85 85) 86)⟩,⟨Z2189,(R Z6638 u46 46),Z2189,Z2189⟩,(R u121 Z2945 121)⟩,⟨⟨Z440,(R Z4487 u102 102),Z440,Z440⟩,⟨Z1341,(R Z5785 u106 106),Z1341,Z1341⟩,⟨Z2346,(R Z7036 u64 64),Z2346,Z2346⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u78 Z681 78),Z4674,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1553,(R Z6061 u30 30),Z1553,Z1553⟩,⟨Z2582,(R Z7460 u64 64),Z2582,Z2582⟩,Z3415⟩,⟨⟨(R u65 Z840 65),(R Z5445 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6374,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2744 117),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z940 u23 23),Z5484,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u40 Z1937 40),Z6474,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u53 Z2817 53),(R (R Z7850 u46 46) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4291,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5675 u102 102),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2221,(R Z6754 u30 30),Z2221,Z2221⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z535,(R Z4566 u106 106),Z535,Z535⟩,⟨Z1387,Z5819,Z1387,Z1387⟩,⟨Z2433,Z7155,Z2433,Z2433⟩,Z3258⟩,⟨⟨(R u78 Z701 78),Z4731,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6174,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2660,(R Z7595 u30 30),Z2660,Z2660⟩,Z3483⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5524 u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u40 (R u39 Z2040 39) 40),(R Z6533 u30 30),(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u4 Z339 4),Z4344,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z5697 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2249,(R (R Z6880 u46 46) u64 64),Z2249,Z2249⟩,(R u124 Z3090 124)⟩,⟨⟨(R u68 Z580 68),Z4606,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1429 124),Z5848,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2484,(R (R Z7289 u46 46) u64 64),Z2484,Z2484⟩,Z3317⟩,⟨⟨(R u79 Z744 79),(R Z5362 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1726,(R Z6253 u30 30),Z1726,Z1726⟩,⟨Z2696,(R Z7682 u46 46),Z2696,Z2696⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1041 53),Z5555,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2126 121),(R (R Z6567 u30 30) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z389 1),Z4408,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R Z5766 u106 106),Z1325,Z1325⟩,⟨(R Z2320 u46 46),(R Z7008 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4648,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1498 u85 85),Z5970,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3372⟩,⟨⟨(R u32 Z778 32),Z5413,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1799,Z6322,Z1799,Z1799⟩,⟨(R u53 Z2728 53),(R (R Z7737 u30 30) u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1160 87),Z5579,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2196,(R Z6674 u46 46),Z2196,Z2196⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z462 u14 14),(R Z4498 u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1347,Z5792,Z1347,Z1347⟩,⟨(R u78 Z2390 78),(R Z7052 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3200⟩,⟨⟨(R u78 Z685 78),Z4690,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,(R Z6086 u46 46),Z1566,Z1566⟩,⟨Z2606,(R Z7487 u64 64),Z2606,Z2606⟩,Z3422⟩,⟨⟨Z864,(R Z5450 u102 102),Z864,Z864⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z6398 u64 64),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 Z2754 53),(R Z7781 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z948 87),Z5490,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u40 (R u39 Z1985 39) 40),(R Z6490 u64 64),(R u40 (R u39 Z1985 39) 40),(R u40 (R u39 Z1985 39) 40)⟩,(R u117 Z2834 117)⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4300,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1224 86),(R Z5680 u102 102),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2230,Z6798,Z2230,Z2230⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z548 4),(R Z4574 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1391,Z5828,Z1391,Z1391⟩,⟨(R u79 Z2440 79),(R Z7201 u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3263⟩,⟨⟨(R u79 Z732 79),Z5323,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1680,(R Z6193 u30 30),Z1680,Z1680⟩,⟨Z2666,(R Z7639 u46 46),Z2666,Z2666⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z5528 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 Z2046 40),(R Z6541 u30 30),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R Z2910 u104 104)⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4356,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1288,(R Z5703 u102 102),Z1288,Z1288⟩,⟨(R Z2268 u60 60),(R Z6900 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u68 Z589 68),Z4619,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z5856,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2492,(R Z7333 u30 30),Z2492,Z2492⟩,Z3325⟩,⟨⟨(R u79 Z748 79),(R Z5378 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z6274,Z1736,Z1736⟩,⟨(R u124 Z2701 124),(R (R Z7693 u30 30) u46 46),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1115 86),Z5561,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2145,Z6594,Z2145,Z2145⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z415 65),Z4419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1330,(R Z5770 u106 106),Z1330,Z1330⟩,⟨Z2326,(R Z7018 u46 46),Z2326,Z2326⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z634 78),Z4658,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1533,(R Z5989 u30 30),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7440 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3380⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5421 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1815,Z6342,Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R (R Z7747 u30 30) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1165 87),Z5586,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2206,(R Z6690 u46 46),Z2206,Z2206⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u78 Z472 78),(R Z4507 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1358,Z5798,Z1358,Z1358⟩,⟨(R u39 Z2403 39),(R Z7081 u64 64),(R u39 Z2403 39),(R u39 Z2403 39)⟩,Z3208⟩,⟨⟨(R u78 Z689 78),Z4696,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1594 87),Z6114,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2611,(R Z7511 u64 64),Z2611,Z2611⟩,Z3428⟩,⟨⟨(R Z887 u22 22),(R Z5465 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1854 68),(R Z6410 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z961 87),Z5497,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u40 (R u39 Z2031 39) 40),(R Z6494 u30 30),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,(R u117 (R u87 Z2847 87) 117)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4311,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u57 Z1248 57),(R Z5686 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6831,Z2237,Z2237⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z557 4),(R Z4585 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1395 32),Z5834,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2454,(R Z7244 u46 46),Z2454,Z2454⟩,(R u124 Z3295 124)⟩,⟨⟨(R u79 Z736 79),Z5333,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z6214,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z7647 u30 30),Z2672,Z2672⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5543 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2089 57),(R (R Z6553 u30 30) u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z361 68),Z4368,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),(R Z5754 u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2285 124),(R Z6945 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3098 124)⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨(R Z1469 u30 30),Z5864,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u104 104),(R (R Z7361 u30 30) u64 64),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3339⟩,⟨⟨(R u79 Z752 79),Z5396,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u106 106),Z6294,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2709 124),(R Z7704 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1119 86),Z5567,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2157 u46 46),(R Z6614 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),(R Z4478 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,(R Z5778 u106 106),Z1337,Z1337⟩,⟨Z2336,(R Z7031 u46 46),Z2336,Z2336⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u79 Z639 79),Z4669,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6014 u46 46),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2572,(R (R Z7452 u30 30) u64 64),Z2572,Z2572⟩,Z3386⟩,⟨⟨(R u78 Z799 78),Z5426,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7761 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3635⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,⟨(R u87 (R Z1178 u85 85) 87),(R (R Z5666 u102 102) u106 106),(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨Z2210,Z6702,Z2210,Z2210⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z514 u15 15),(R Z4511 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1364,Z5806,Z1364,Z1364⟩,⟨(R u39 Z2409 39),(R Z7127 u64 64),(R u39 Z2409 39),(R u39 Z2409 39)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z693 78),Z4708,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u79 Z1598 79),(R Z6129 u30 30),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2623,(R (R Z7527 u30 30) u46 46),Z2623,Z2623⟩,Z3445⟩,⟨⟨(R u86 Z897 86),(R Z5472 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1865 u104 104),(R Z6434 u46 46),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7814 u46 46) u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29805 ok29805)
